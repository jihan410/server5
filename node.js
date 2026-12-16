#!/usr/bin/env node
/*
 * BOTNEXAHOST.XYZ — Node Daemon (Node.js, no npm packages needed)
 * Runs on an extra VPS so the panel can host servers there. Needs Node.js 18+.
 *
 *   1. Panel > Nodes > "Create Node"
 *   2. Press "Configure" on the node. The panel shows a command like:
 *        node node.js configure --panel https://your-panel --key <one-time-key>
 *   3. Run that command once on the VPS (it saves config.json), then start the daemon:
 *        node node.js
 *
 * The panel talks to this daemon over HTTP (basic auth, user "Nexa", password = node API key).
 *
 * Connection mode (add  --mode <inbound|outbound|both>  to the configure command, default "both"):
 *   inbound  - the panel connects TO the node (node port must be reachable from the panel).
 *   outbound - the node connects OUT to the panel; no open port needed (the local port is bound to 127.0.0.1 only).
 *   both     - both links are active; the panel uses the outbound link when it is up, otherwise connects directly.
 * You can also change it later: edit "mode" in config.json, or start with  NODE_MODE=outbound node node.js
 */
'use strict';
const http = require('http');
const fs = require('fs');
const os = require('os');
const path = require('path');
const crypto = require('crypto');
const { spawn, execFile, exec } = require('child_process');

const BASE_DIR = __dirname;
const SERVERS_DIR = path.join(BASE_DIR, 'servers');
const CONFIG_PATH = path.join(BASE_DIR, 'config.json');
const CFG_NAME = '.nexa-config.json';
const MAX_LOG_LINES = 2000;
const MAX_UPLOAD = 512 * 1024 * 1024;
const VERSION_FAMILY = '1', VERSION_RELEASE = '1.2.0';
const AUTH_USER = 'Nexa';
const SID_RE = /^[a-z0-9][a-z0-9_-]{0,63}$/;
fs.mkdirSync(SERVERS_DIR, { recursive: true });

function loadConfig() { try { return JSON.parse(fs.readFileSync(CONFIG_PATH, 'utf8')); } catch { return {}; } }
const CFG = loadConfig();
const NODE_ID = CFG.nodeId || '';
const NODE_API_KEY = CFG.apiKey || '';
const NODE_PORT = parseInt(process.env.NODE_PORT || CFG.port || '9899', 10);
const MODES = ['inbound', 'outbound', 'both'];
const MODE = MODES.includes(String(process.env.NODE_MODE || CFG.mode || 'both').toLowerCase()) ? String(process.env.NODE_MODE || CFG.mode || 'both').toLowerCase() : 'both';
const bootTime = Date.now();
// Panel link health (outbound poll). Used by the public health check at "/" (Uptime Kuma etc.).
const panelLink = { connected: false, lastPoll: 0, error: '' };
const LINK_STALE_MS = 60000; // poll long-polls up to ~45s, so >60s without a success = link down
const linkUp = () => panelLink.connected && (Date.now() - panelLink.lastPoll) < LINK_STALE_MS;

// ------------------------------------------------------------------ eggs
const MC_JAR = {
  paper: 'paper-{v}.jar', purpur: 'purpur-{v}.jar', spigot: 'spigot-{v}.jar',
  fabric: 'fabric-server-mc.{v}-loader.0.16.9-launcher.1.0.1.jar', forge: 'forge-{v}.jar',
  vanilla: 'server-{v}.jar', bedrock: 'bedrock_server',
};
const RUNTIME_CMD = {
  node: ['node {entry}', 'server.js'],
  python: ['python3 -u {entry}', 'app.py'],
  mcbot: ['npm install --no-audit --no-fund --loglevel=error && node {entry}', 'bot.js'],
  custom: ['{entry}', './start.sh'],
};
const DISCORD_PY = "import os\nimport discord\nfrom discord.ext import commands\n\ndef load_env():\n    try:\n        with open(\".env\") as f:\n            for line in f.read().splitlines():\n                if \"=\" in line and not line.strip().startswith(\"#\"):\n                    k, v = line.split(\"=\", 1)\n                    os.environ.setdefault(k.strip(), v.strip())\n    except FileNotFoundError:\n        pass\n\nload_env()\nintents = discord.Intents.default()\nintents.message_content = True\nbot = commands.Bot(command_prefix=\"!\", intents=intents)\n\n@bot.event\nasync def on_ready():\n    print(f\"Logged in as {bot.user}\")\n\n@bot.command()\nasync def ping(ctx):\n    await ctx.send(\"Pong!\")\n\ntoken = os.environ.get(\"DISCORD_TOKEN\", \"\")\nif not token or token.startswith(\"PUT_\"):\n    print(\"No token yet. Put your bot token in the .env file (DISCORD_TOKEN=...) and restart.\")\n    raise SystemExit(1)\nbot.run(token)\n";
const DISCORD_JS = "const fs = require('fs');\nconst { Client, GatewayIntentBits } = require('discord.js');\ntry {\n  for (const line of fs.readFileSync('.env', 'utf8').split(/\\r?\\n/)) {\n    const i = line.indexOf('=');\n    if (i > 0 && !line.trim().startsWith('#')) process.env[line.slice(0, i).trim()] ??= line.slice(i + 1).trim();\n  }\n} catch (e) {}\nconst client = new Client({ intents: [GatewayIntentBits.Guilds, GatewayIntentBits.GuildMessages, GatewayIntentBits.MessageContent] });\nclient.once('ready', () => console.log(`Logged in as ${client.user.tag}`));\nclient.on('messageCreate', (m) => { if (!m.author.bot && m.content === '!ping') m.reply('Pong!'); });\nconst token = process.env.DISCORD_TOKEN || '';\nif (!token || token.startsWith('PUT_')) {\n  console.log('No token yet. Put your bot token in the .env file (DISCORD_TOKEN=...) and restart.');\n  process.exit(1);\n}\nclient.login(token);\n";

// ------------------------------------------------------------------ helpers
const rootOf = sid => path.join(SERVERS_DIR, sid);
const validSid = sid => SID_RE.test(sid || '');
function safePath(root, rel) {
  fs.mkdirSync(root, { recursive: true });
  const base = fs.realpathSync(root);
  const full = path.resolve(base, rel || '.');
  const inside = p => p === base || p.startsWith(base + path.sep);
  if (!inside(full)) return null;
  try { if (!inside(fs.realpathSync(full))) return null; }
  catch { try { if (!inside(path.join(fs.realpathSync(path.dirname(full)), path.basename(full)))) return null; } catch { /* parent missing: fine, will be created */ } }
  return full;
}
function loadCfg(sid) { try { return JSON.parse(fs.readFileSync(path.join(rootOf(sid), CFG_NAME), 'utf8')); } catch { return null; } }
function saveCfg(sid, cfg) { fs.mkdirSync(rootOf(sid), { recursive: true }); fs.writeFileSync(path.join(rootOf(sid), CFG_NAME), JSON.stringify(cfg, null, 2)); }
const fmtUptime = ms => { const s = Math.floor(ms / 1000); return `${Math.floor(s / 86400)}d ${Math.floor(s % 86400 / 3600)}h ${Math.floor(s % 3600 / 60)}m`; };

// ------------------------------------------------------------------ processes
const procs = new Map(); // sid -> {child, logs[], startedAt, userStop}
const XFER_DIR = path.join(BASE_DIR, 'tmp');
const xfers = new Map(); // transfer id -> temp .tgz path (server move between nodes)
function runTar(args) {
  return new Promise((resolve, reject) => {
    const t = spawn('tar', args, { stdio: ['ignore', 'ignore', 'pipe'] });
    let err = ''; t.stderr.on('data', d => { err += d; });
    t.on('error', reject);
    t.on('close', code => code === 0 ? resolve() : reject(new Error(err.trim() || `tar exited with ${code}`)));
  });
}
const removed = new Set(); // deleted servers: late log lines must not recreate their folder
function logTo(sid, line) {
  if (removed.has(sid)) return;
  const entry = `[${new Date().toTimeString().slice(0, 8)}] ${line}`;
  let p = procs.get(sid);
  if (!p) { p = { child: null, logs: [], startedAt: 0, userStop: false }; procs.set(sid, p); }
  p.logs.push(entry); if (p.logs.length > MAX_LOG_LINES) p.logs.splice(0, p.logs.length - MAX_LOG_LINES);
  try { fs.mkdirSync(rootOf(sid), { recursive: true }); fs.appendFileSync(path.join(rootOf(sid), 'logs.txt'), entry + '\n'); } catch { /* ignore */ }
}
const hasExited = c => c.exitCode !== null || c.signalCode !== null;   // killed by a signal leaves exitCode null
const isRunning = sid => { const p = procs.get(sid); return !!(p && p.child && !hasExited(p.child)); };

function buildCommand(cfg) {
  if (cfg.startup_command) return cfg.startup_command;
  if ((cfg.type || 'mc') === 'mc') {
    const mem = parseInt(cfg.memory || 1024, 10);
    const jar = (MC_JAR[cfg.egg || 'paper'] || MC_JAR.paper).replace('{v}', cfg.version || '1.21.4');
    return `java -Xms${Math.floor(mem / 2)}M -Xmx${mem}M -jar ${jar} nogui`;
  }
  const [tpl, def] = RUNTIME_CMD[cfg.runtime || 'node'] || RUNTIME_CMD.node;
  return tpl.replace('{entry}', cfg.entry || def);
}

function startLocal(sid) {
  const cfg = loadCfg(sid);
  if (!cfg) return [false, 'Server not found on this node'];
  if (isRunning(sid)) return [false, 'Already running'];
  const command = buildCommand(cfg);
  if (!command) return [false, 'No command'];
  const env = { ...process.env, PYTHONUNBUFFERED: '1' };
  if (cfg.port) { env.PORT = String(cfg.port); env.SERVER_PORT = String(cfg.port); }
  let child;
  try { child = spawn('/bin/sh', ['-c', command], { cwd: rootOf(sid), env, detached: true, stdio: ['pipe', 'pipe', 'pipe'] }); }
  catch (e) { return [false, String(e.message || e)]; }
  const prev = procs.get(sid);
  const info = { child, logs: prev ? prev.logs : [], startedAt: Date.now(), userStop: false };
  procs.set(sid, info);
  logTo(sid, `▶ Started: ${command} (pid=${child.pid})`);
  const pump = (stream, prefix) => {
    let buf = '';
    stream.on('data', d => { buf += d.toString('utf8'); const lines = buf.split(/\r?\n/); buf = lines.pop(); lines.forEach(l => logTo(sid, prefix + l)); });
    stream.on('end', () => { if (buf) logTo(sid, prefix + buf); });
  };
  pump(child.stdout, ''); pump(child.stderr, '[err] ');
  child.stdin.on('error', () => { /* process gone */ });
  child.on('error', e => logTo(sid, `[err] ${e.message}`));
  child.on('exit', () => {
    const cur = procs.get(sid);
    if (!cur || cur.child !== child) return;
    if (cur.userStop) { logTo(sid, '✅ Stopped by user'); return; }
    const c = loadCfg(sid) || {};
    if (c.autoRestart === false) return;
    logTo(sid, '🔄 Auto-restart in 2s...');
    setTimeout(() => { const n = procs.get(sid); if (n && !n.userStop) startLocal(sid); }, 2000);
  });
  return [true, 'Started'];
}

function stopLocal(sid) {
  return new Promise(resolve => {
    const p = procs.get(sid);
    if (!p || !p.child || hasExited(p.child)) return resolve([false, 'Not running']);
    p.userStop = true;
    const child = p.child;
    const kill = sig => { try { process.kill(-child.pid, sig); } catch { try { child.kill(sig); } catch { /* gone */ } } };
    const timer = setTimeout(() => { logTo(sid, '⚠ Force killing...'); kill('SIGKILL'); }, 10000);
    child.once('exit', () => { clearTimeout(timer); resolve([true, 'Stopped']); });
    kill('SIGTERM');
  });
}

// ------------------------------------------------------------------ stats
let cpuUsage = 0, lastCpu = null;
function cpuTimes() { return os.cpus().reduce((a, c) => { const t = Object.values(c.times).reduce((x, y) => x + y, 0); return { idle: a.idle + c.times.idle, total: a.total + t }; }, { idle: 0, total: 0 }); }
function sampleCpu() {
  const now = cpuTimes();
  if (lastCpu) { const dt = now.total - lastCpu.total, di = now.idle - lastCpu.idle; cpuUsage = dt > 0 ? Math.round((1 - di / dt) * 1000) / 10 : 0; }
  lastCpu = now;
}
sampleCpu(); setInterval(sampleCpu, 2000).unref();

function memInfo() {
  const total = os.totalmem(); let free = os.freemem();
  try { const m = /MemAvailable:\s+(\d+) kB/.exec(fs.readFileSync('/proc/meminfo', 'utf8')); if (m) free = parseInt(m[1], 10) * 1024; } catch { /* non-linux */ }
  const used = total - free;
  return { total, used, free, percent: Math.round(used / total * 1000) / 10 };
}
function diskInfo() {
  return new Promise(resolve => {
    execFile('df', ['-Pk', BASE_DIR], (err, out) => {
      const empty = { total: 0, used: 0, free: 0, percent: 0 };
      if (err) return resolve(empty);
      const f = (out.trim().split('\n')[1] || '').trim().split(/\s+/);
      const total = parseInt(f[1], 10) * 1024, used = parseInt(f[2], 10) * 1024, free = parseInt(f[3], 10) * 1024;
      if (!(total > 0)) return resolve(empty);
      resolve({ total, used, free, percent: Math.round(used / total * 1000) / 10 });
    });
  });
}
async function nodeStats() {
  return {
    ok: true, status: 'Online', memory: memInfo(), disk: await diskInfo(),
    cpu: { usage: cpuUsage, cores: os.cpus().length }, uptime: fmtUptime(Date.now() - bootTime),
    servers: [...procs.keys()].filter(isRunning).length,
  };
}
function procStats(pid) {
  return new Promise(resolve => {
    execFile('ps', ['-o', '%cpu=,rss=', '-p', String(pid)], (err, out) => {
      if (err) return resolve(null);
      const [cpu, rss] = out.trim().split(/\s+/).map(Number);
      resolve({ cpu: cpu || 0, mem_mb: Math.round((rss || 0) / 1024 * 100) / 100 });
    });
  });
}

// ------------------------------------------------------------------ http plumbing
const send = (res, code, obj) => { const b = JSON.stringify(obj); res.writeHead(code, { 'Content-Type': 'application/json', 'Content-Length': Buffer.byteLength(b) }); res.end(b); };
function readBody(req, limit) {
  return new Promise((resolve, reject) => {
    const chunks = []; let size = 0;
    req.on('data', c => { size += c.length; if (size > limit) { reject(new Error('Body too large')); req.destroy(); } else chunks.push(c); });
    req.on('end', () => resolve(Buffer.concat(chunks)));
    req.on('error', reject);
  });
}
async function readJson(req) { try { const b = await readBody(req, 8 * 1024 * 1024); return b.length ? JSON.parse(b.toString('utf8')) : {}; } catch { return {}; } }
function authorized(req) {
  if (!NODE_API_KEY) return false;
  const h = req.headers.authorization || '';
  if (!h.startsWith('Basic ')) return false;
  const [user, ...rest] = Buffer.from(h.slice(6), 'base64').toString('utf8').split(':');
  const pass = rest.join(':');
  const a = crypto.createHash('sha256').update(pass).digest(), b = crypto.createHash('sha256').update(NODE_API_KEY).digest();
  return user === AUTH_USER && crypto.timingSafeEqual(a, b);
}
function parseMultipart(buf, boundary) {
  const fields = {}, files = [];
  const delim = Buffer.from('--' + boundary);
  let pos = buf.indexOf(delim);
  while (pos !== -1) {
    const next = buf.indexOf(delim, pos + delim.length);
    if (next === -1) break;
    let part = buf.slice(pos + delim.length + 2, next - 2); // skip CRLF after boundary, CRLF before next
    const he = part.indexOf('\r\n\r\n');
    if (he !== -1) {
      const head = part.slice(0, he).toString('utf8'), body = part.slice(he + 4);
      const name = /name="([^"]*)"/.exec(head), fn = /filename="([^"]*)"/.exec(head);
      if (fn) files.push({ field: name ? name[1] : '', filename: fn[1], data: body });
      else if (name) fields[name[1]] = body.toString('utf8');
    }
    pos = next;
  }
  return { fields, files };
}
const runFile = (file, args, opts = {}) => new Promise(resolve => execFile(file, args, { maxBuffer: 16 * 1024 * 1024, ...opts }, (err, stdout, stderr) => resolve({ err, stdout: String(stdout || ''), stderr: String(stderr || ''), code: err ? (typeof err.code === 'number' ? err.code : 1) : 0 })));
const readJsonFile = p => { try { return JSON.parse(fs.readFileSync(p, 'utf8')); } catch { return []; } };

// ------------------------------------------------------------------ routes
async function handle(req, res) {
  const url = new URL(req.url, 'http://x');
  const p = url.pathname, q = url.searchParams, method = req.method;

  // Public health check (no auth) for Uptime Kuma: 200 = node up AND connected to the panel, 503 = panel link down.
  // inbound mode has no outbound link, so it is simply "up" while the daemon answers.
  if ((method === 'GET' || method === 'HEAD') && p === '/') {
    const needsLink = MODE !== 'inbound';
    const connected = needsLink ? linkUp() : true;
    if (authorized(req)) // the panel itself: keep the full legacy response (plus link info)
      return send(res, 200, { ok: true, online: true, versionFamily: VERSION_FAMILY, versionRelease: VERSION_RELEASE, remote: NODE_ID, service: 'BOTNEXAHOST node daemon (node.js)', mode: MODE, panelConnected: connected });
    return send(res, connected ? 200 : 503, { ok: connected, online: true, panelConnected: connected, mode: MODE, uptime: fmtUptime(Date.now() - bootTime), version: VERSION_RELEASE, ...(connected ? {} : { msg: 'Node is running but not connected to the panel' }) });
  }

  if (!authorized(req)) return send(res, 401, { ok: false, msg: 'Unauthorized' });
  if (method === 'GET' && (p === '/stats' || p === '/node/stats')) return send(res, 200, await nodeStats());

  if (method === 'POST' && p === '/node/server/create') {
    const data = await readJson(req);
    const sid = String(data.id || '').trim().toLowerCase();
    const cfg = data.config || {};
    if (!validSid(sid)) return send(res, 400, { ok: false, msg: 'Invalid server id' });
    removed.delete(sid);
    const root = rootOf(sid); fs.mkdirSync(root, { recursive: true });
    cfg.id = sid; saveCfg(sid, cfg);
    if ((cfg.type || 'mc') === 'mc') {
      fs.writeFileSync(path.join(root, 'eula.txt'), 'eula=true\n');
      const prop = path.join(root, 'server.properties');
      if (!fs.existsSync(prop)) fs.writeFileSync(prop, `server-port=${cfg.port || '25565'}\nmotd=A BOTNEXAHOST.XYZ Server\nmax-players=20\nonline-mode=true\n`);
    }
    for (const [rel, content] of Object.entries(data.files || {})) {
      const dest = safePath(root, rel);
      if (dest && path.basename(dest) !== CFG_NAME) { fs.mkdirSync(path.dirname(dest), { recursive: true }); fs.writeFileSync(dest, String(content)); }
    }
    if (data.discord && ['python', 'node'].includes(cfg.runtime)) {
      const token = String(data.discord_token || '').trim();
      fs.writeFileSync(path.join(root, '.env'), 'DISCORD_TOKEN=' + (token || 'PUT_YOUR_TOKEN_HERE') + '\n');
      if (cfg.runtime === 'python') { fs.writeFileSync(path.join(root, 'bot.py'), DISCORD_PY); fs.writeFileSync(path.join(root, 'requirements.txt'), 'discord.py\n'); }
      else { fs.writeFileSync(path.join(root, 'bot.js'), DISCORD_JS); fs.writeFileSync(path.join(root, 'package.json'), JSON.stringify({ name: 'discord-bot', version: '1.0.0', private: true, dependencies: { 'discord.js': '^14.16.0' } }, null, 2)); }
    }
    return send(res, 200, { ok: true, msg: 'Created' });
  }

  const m = /^\/node\/server\/([^/]+)\/(.+)$/.exec(p);
  if (!m) return send(res, 404, { ok: false, msg: 'Not found' });
  const sid = m[1], action = m[2];
  if (!validSid(sid)) return send(res, 400, { ok: false, msg: 'Bad server id' });
  const root = rootOf(sid);
  const route = `${method} ${action}`;

  switch (route) {
    case 'POST start': { const [ok, msg] = startLocal(sid); return send(res, 200, { ok, msg }); }
    case 'POST stop': { const [ok, msg] = await stopLocal(sid); return send(res, 200, { ok, msg }); }
    case 'POST delete': {
      removed.add(sid); await stopLocal(sid); procs.delete(sid); fs.rmSync(root, { recursive: true, force: true });
      return send(res, 200, { ok: true });
    }
    // ---- move between nodes (panel pulls an export from the old node, pushes an import to the new one)
    case 'POST export/start': {
      fs.mkdirSync(root, { recursive: true }); fs.mkdirSync(XFER_DIR, { recursive: true });
      const id = crypto.randomBytes(8).toString('hex'), file = path.join(XFER_DIR, `export-${sid}-${id}.tgz`);
      const names = fs.readdirSync(root).filter(x => x !== CFG_NAME && x !== 'logs.txt');
      try {
        if (names.length) await runTar(['-czf', file, '-C', root, '--', ...names]); else fs.writeFileSync(file, '');
      } catch (e) { fs.rmSync(file, { force: true }); return send(res, 500, { ok: false, msg: 'Pack failed: ' + e.message }); }
      xfers.set(id, file);
      return send(res, 200, { ok: true, id, size: fs.statSync(file).size });
    }
    case 'GET export/chunk': {
      const file = xfers.get(q.get('id') || '');
      if (!file || !fs.existsSync(file)) return send(res, 404, { ok: false, msg: 'Export expired' });
      const off = Math.max(0, parseInt(q.get('offset') || '0', 10) || 0);
      const len = Math.min(Math.max(0, parseInt(q.get('len') || '0', 10) || 0), 8 * 1024 * 1024);
      const fd = fs.openSync(file, 'r');
      try { const buf = Buffer.alloc(len); const got = fs.readSync(fd, buf, 0, len, off); return send(res, 200, { ok: true, b64: buf.subarray(0, got).toString('base64') }); }
      finally { fs.closeSync(fd); }
    }
    case 'POST export/done': {
      const id = String((await readJson(req)).id || ''), file = xfers.get(id);
      if (file) { fs.rmSync(file, { force: true }); xfers.delete(id); }
      return send(res, 200, { ok: true });
    }
    case 'POST import/start': {
      fs.mkdirSync(XFER_DIR, { recursive: true });
      const id = crypto.randomBytes(8).toString('hex'), file = path.join(XFER_DIR, `import-${sid}-${id}.tgz`);
      fs.writeFileSync(file, ''); xfers.set(id, file);
      return send(res, 200, { ok: true, id });
    }
    case 'POST import/chunk': {
      const d = await readJson(req), file = xfers.get(String(d.id || ''));
      if (!file || !fs.existsSync(file) || typeof d.b64 !== 'string') return send(res, 400, { ok: false, msg: 'Import expired or bad chunk' });
      const buf = Buffer.from(d.b64, 'base64'), fd = fs.openSync(file, 'r+');
      try { fs.writeSync(fd, buf, 0, buf.length, Math.max(0, parseInt(d.offset, 10) || 0)); } finally { fs.closeSync(fd); }
      return send(res, 200, { ok: true });
    }
    case 'POST import/finish': {
      const id = String((await readJson(req)).id || ''), file = xfers.get(id);
      if (!file || !fs.existsSync(file)) return send(res, 404, { ok: false, msg: 'Import expired' });
      try {
        fs.mkdirSync(root, { recursive: true });
        for (const x of fs.readdirSync(root)) if (x !== CFG_NAME) fs.rmSync(path.join(root, x), { recursive: true, force: true });
        if (fs.statSync(file).size > 0) await runTar(['-xzf', file, '-C', root]);
      } catch (e) { return send(res, 500, { ok: false, msg: 'Unpack failed: ' + e.message }); }
      finally { fs.rmSync(file, { force: true }); xfers.delete(id); }
      return send(res, 200, { ok: true });
    }
    case 'GET status': {
      if (!isRunning(sid)) return send(res, 200, { ok: true, status: 'stopped', cpu: 0, mem_mb: 0, uptime: 0, pid: null });
      const info = procs.get(sid), ps = await procStats(info.child.pid);
      if (!ps) return send(res, 200, { ok: true, status: 'stopped', cpu: 0, mem_mb: 0, uptime: 0, pid: null });
      return send(res, 200, { ok: true, status: 'running', cpu: ps.cpu, mem_mb: ps.mem_mb, uptime: Math.floor((Date.now() - info.startedAt) / 1000), pid: info.child.pid });
    }
    case 'GET logs': {
      const info = procs.get(sid);
      if (info && info.logs.length) return send(res, 200, { ok: true, logs: info.logs });
      try { return send(res, 200, { ok: true, logs: fs.readFileSync(path.join(root, 'logs.txt'), 'utf8').split('\n').filter(Boolean).slice(-MAX_LOG_LINES) }); }
      catch { return send(res, 200, { ok: true, logs: [] }); }
    }
    case 'POST send': {
      const cmd = (await readJson(req)).input || '';
      if (!isRunning(sid)) return send(res, 400, { ok: false, msg: 'Not running' });
      try { procs.get(sid).child.stdin.write(cmd + '\n'); } catch (e) { return send(res, 500, { ok: false, msg: String(e.message) }); }
      logTo(sid, `>>> ${cmd}`); return send(res, 200, { ok: true });
    }

    // ---- files
    case 'GET files': {
      const full = safePath(root, q.get('path') || '.');
      if (!full || !fs.existsSync(full) || !fs.statSync(full).isDirectory()) return send(res, 400, { ok: false, msg: 'Not a folder' });
      const items = [];
      for (const name of fs.readdirSync(full)) {
        if (name === CFG_NAME) continue;
        try { const st = fs.statSync(path.join(full, name)); items.push({ name, is_dir: st.isDirectory(), size: st.isFile() ? st.size : 0 }); } catch { /* broken link */ }
      }
      items.sort((a, b) => (a.is_dir === b.is_dir ? a.name.toLowerCase().localeCompare(b.name.toLowerCase()) : a.is_dir ? -1 : 1));
      return send(res, 200, { ok: true, server: sid, path: path.relative(fs.realpathSync(root), full) || '.', items });
    }
    case 'GET file/read': {
      const full = safePath(root, q.get('path') || '');
      if (!full || !fs.existsSync(full) || !fs.statSync(full).isFile()) return send(res, 400, { ok: false, msg: 'File not found' });
      return send(res, 200, { ok: true, content: fs.readFileSync(full, 'utf8') });
    }
    case 'POST file/write': {
      const d = await readJson(req), full = safePath(root, d.path || '');
      if (!full || path.basename(full) === CFG_NAME) return send(res, 403, { ok: false, msg: 'Forbidden path' });
      try { fs.mkdirSync(path.dirname(full), { recursive: true }); fs.writeFileSync(full, d.content || ''); return send(res, 200, { ok: true }); }
      catch (e) { return send(res, 500, { ok: false, msg: String(e.message) }); }
    }
    case 'POST file/delete': {
      const d = await readJson(req), full = safePath(root, d.path || ''), base = fs.realpathSync(root);
      if (!full || full === base || path.basename(full) === CFG_NAME) return send(res, 403, { ok: false, msg: 'Forbidden path' });
      try { fs.rmSync(full, { recursive: true, force: true }); return send(res, 200, { ok: true }); }
      catch (e) { return send(res, 500, { ok: false, msg: String(e.message) }); }
    }
    case 'POST file/rename': {
      const d = await readJson(req), src = safePath(root, d.from || ''), dst = safePath(root, d.to || '');
      if (!src || !dst || !fs.existsSync(src)) return send(res, 400, { ok: false, msg: 'Invalid path' });
      try { fs.renameSync(src, dst); return send(res, 200, { ok: true }); } catch (e) { return send(res, 500, { ok: false, msg: String(e.message) }); }
    }
    case 'POST file/unzip': {
      const d = await readJson(req), full = safePath(root, d.path || '');
      if (!full || !fs.existsSync(full) || !fs.statSync(full).isFile()) return send(res, 404, { ok: false, msg: 'File not found' });
      const dest = path.dirname(full), isZip = full.endsWith('.zip');
      const list = isZip ? await runFile('unzip', ['-Z1', full]) : await runFile('tar', ['-tf', full]);
      if (list.err) return send(res, 500, { ok: false, msg: 'Could not read archive' });
      if (list.stdout.split('\n').some(n => n.startsWith('/') || n.split('/').includes('..'))) return send(res, 400, { ok: false, msg: 'Unsafe path in archive' });
      const r = isZip ? await runFile('unzip', ['-qq', '-o', full, '-d', dest]) : await runFile('tar', ['-xf', full, '-C', dest]);
      return r.err ? send(res, 500, { ok: false, msg: r.stderr.slice(-300) || 'Extract failed' }) : send(res, 200, { ok: true });
    }
    case 'POST upload': {
      const ct = req.headers['content-type'] || '', bm = /boundary=(?:"([^"]+)"|([^;]+))/.exec(ct);
      if (!bm) return send(res, 400, { ok: false, msg: 'Expected multipart upload' });
      let body; try { body = await readBody(req, MAX_UPLOAD); } catch { return send(res, 413, { ok: false, msg: 'Upload too large' }); }
      const { fields, files } = parseMultipart(body, bm[1] || bm[2]);
      const saved = [];
      for (const f of files) {
        if (!f.filename) continue;
        const dest = safePath(root, path.join(fields.path || '.', path.basename(f.filename)));
        if (!dest || path.basename(dest) === CFG_NAME) continue;
        fs.mkdirSync(path.dirname(dest), { recursive: true }); fs.writeFileSync(dest, f.data); saved.push(f.filename);
      }
      return send(res, 200, { ok: true, saved });
    }
    case 'GET download': {
      const full = safePath(root, q.get('path') || '');
      if (!full || !fs.existsSync(full) || !fs.statSync(full).isFile()) return send(res, 404, { ok: false, msg: 'File not found' });
      res.writeHead(200, { 'Content-Type': 'application/octet-stream', 'Content-Length': fs.statSync(full).size, 'Content-Disposition': `attachment; filename="${path.basename(full).replace(/"/g, '')}"` });
      return fs.createReadStream(full).pipe(res);
    }

    // ---- minecraft helpers
    case 'GET players': {
      const players = [];
      for (const x of readJsonFile(path.join(root, 'whitelist.json'))) players.push({ uuid: x.uuid || '', name: x.name || '', whitelisted: true, op: false, online: false });
      for (const x of readJsonFile(path.join(root, 'ops.json'))) {
        const ex = players.find(y => y.name === x.name);
        if (ex) ex.op = true; else players.push({ uuid: x.uuid || '', name: x.name || '', whitelisted: false, op: true, online: false });
      }
      const banned = new Set(readJsonFile(path.join(root, 'banned-players.json')).map(b => b.name));
      players.forEach(x => { x.banned = banned.has(x.name); });
      return send(res, 200, { ok: true, players });
    }
    case 'GET properties': {
      const props = {};
      try { for (const line of fs.readFileSync(path.join(root, 'server.properties'), 'utf8').split(/\r?\n/)) { const t = line.trim(); const i = t.indexOf('='); if (t && !t.startsWith('#') && i > 0) props[t.slice(0, i)] = t.slice(i + 1); } } catch { /* none yet */ }
      return send(res, 200, { ok: true, props });
    }
    case 'POST properties': {
      const props = (await readJson(req)).props || {};
      try { fs.writeFileSync(path.join(root, 'server.properties'), Object.entries(props).map(([k, v]) => `${k}=${v}`).join('\n') + '\n'); return send(res, 200, { ok: true }); }
      catch (e) { return send(res, 500, { ok: false, msg: String(e.message) }); }
    }

    // ---- packages / shell
    case 'GET packages': {
      const rt = (loadCfg(sid) || {}).runtime || 'node'; let packages = [];
      if (rt === 'node' || rt === 'mcbot') {
        const pj = readJsonFile(path.join(root, 'package.json'));
        if (pj && !Array.isArray(pj)) { const deps = pj.dependencies || {}, dev = pj.devDependencies || {}; packages = Object.entries({ ...deps, ...dev }).map(([name, version]) => ({ name, version, dev: name in dev && !(name in deps) })); }
      } else if (rt === 'python') {
        const r = await runFile('python3', ['-m', 'pip', 'list', '--format=json'], { cwd: root, timeout: 15000 });
        if (!r.err) { try { packages = JSON.parse(r.stdout).map(x => ({ name: x.name, version: x.version, dev: false })); } catch { /* ignore */ } }
      }
      return send(res, 200, { ok: true, packages, runtime: rt });
    }
    case 'POST packages/install':
    case 'POST packages/remove': {
      const act = action_(action);
      const pkg = String((await readJson(req)).package || '').trim();
      if (!pkg) return send(res, 400, { ok: false, msg: 'Package required' });
      const names = pkg.split(/\s+/);
      if (names.some(n => !/^[A-Za-z0-9@/._=<>~^:+-]+$/.test(n))) return send(res, 400, { ok: false, msg: 'Unsupported runtime or invalid package name' });
      const rt = (loadCfg(sid) || {}).runtime || 'node'; let cmd;
      if (rt === 'node' || rt === 'mcbot') cmd = ['npm', [act === 'install' ? 'install' : 'uninstall', ...names]];
      else if (rt === 'python') cmd = ['python3', act === 'install' ? ['-m', 'pip', 'install', '--user', ...names] : ['-m', 'pip', 'uninstall', '-y', ...names]];
      else return send(res, 400, { ok: false, msg: 'Unsupported runtime or invalid package name' });
      const r = await runFile(cmd[0], cmd[1], { cwd: root, timeout: 300000 });
      logTo(sid, `[${act} ${pkg}] exit=${r.code}`);
      return send(res, 200, { ok: r.code === 0, stdout: r.stdout.slice(-4000), stderr: r.stderr.slice(-4000), code: r.code });
    }
    case 'POST cmd': {
      const cmd = String((await readJson(req)).cmd || '').trim();
      if (!cmd) return send(res, 400, { ok: false, msg: 'Command required' });
      logTo(sid, `💻 $ ${cmd}`);
      return exec(cmd, { cwd: root, timeout: 120000, maxBuffer: 16 * 1024 * 1024 }, (err, stdout, stderr) => {
        if (err && err.killed) return send(res, 500, { ok: false, msg: 'Timeout (120s)' });
        const code = err ? (typeof err.code === 'number' ? err.code : 1) : 0;
        logTo(sid, `[cmd exit=${code}]\n${String(stdout).slice(-4000)}\n${String(stderr).slice(-4000)}`);
        send(res, 200, { ok: true, stdout: String(stdout).slice(-4000), stderr: String(stderr).slice(-4000), code });
      });
    }
    default: return send(res, 404, { ok: false, msg: 'Not found' });
  }
}
function action_(a) { return a.endsWith('install') ? 'install' : 'remove'; }

// ------------------------------------------------------------------ configure (one-time handshake with the panel)
async function configure(panel, key, mode) {
  const url = panel.replace(/\/+$/, '') + '/api/node/configure';
  let j;
  try {
    const r = await fetch(url, { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ key }), signal: AbortSignal.timeout(15000) });
    j = await r.json();
  } catch (e) { console.log(`Could not reach the panel at ${url}: ${e.message}`); return 1; }
  if (!j.ok) { console.log('Panel refused:', j.msg || 'unknown error'); return 1; }
  fs.writeFileSync(CONFIG_PATH, JSON.stringify({ panel: panel.replace(/\/+$/, ''), nodeId: j.nodeId, name: j.name || '', port: j.port, apiKey: j.apiKey, mode }, null, 2), { mode: 0o600 });
  console.log(`✅ Node "${j.name}" configured. Connection mode: ${mode}. Now start it with:  node node.js`);
  return 0;
}

// ------------------------------------------------------------------ reverse channel
// The node connects OUT to the panel (long-poll) and runs the jobs the panel queues for it.
// This works even when the panel cannot reach this machine (same host, NAT, firewall, hosting containers).
const sleep = ms => new Promise(r => setTimeout(r, ms));
async function runJob(job, base, auth) {
  let status = 0, ctype = 'application/json', disp = '', body = Buffer.from('{"ok":false,"msg":"node error"}');
  try {
    const headers = { Authorization: 'Basic ' + Buffer.from(`${AUTH_USER}:${NODE_API_KEY}`).toString('base64') };
    let payload;
    if (job.multipart) {
      const boundary = '----nexa' + crypto.randomBytes(12).toString('hex'), parts = [];
      for (const [k, v] of Object.entries(job.multipart.fields || {})) parts.push(Buffer.from(`--${boundary}\r\nContent-Disposition: form-data; name="${k}"\r\n\r\n${v}\r\n`));
      for (const f of job.multipart.files || []) {
        parts.push(Buffer.from(`--${boundary}\r\nContent-Disposition: form-data; name="file"; filename="${String(f.filename).replace(/"/g, '')}"\r\nContent-Type: application/octet-stream\r\n\r\n`));
        parts.push(Buffer.from(f.b64, 'base64')); parts.push(Buffer.from('\r\n'));
      }
      parts.push(Buffer.from(`--${boundary}--\r\n`));
      payload = Buffer.concat(parts); headers['Content-Type'] = 'multipart/form-data; boundary=' + boundary;
    } else if (job.method !== 'GET' && job.json !== null && job.json !== undefined) {
      payload = JSON.stringify(job.json); headers['Content-Type'] = 'application/json';
    }
    const r = await fetch(`http://127.0.0.1:${NODE_PORT}${job.path}`, { method: job.method, headers, body: payload, signal: AbortSignal.timeout(600000) });
    status = r.status; ctype = r.headers.get('content-type') || ctype; disp = r.headers.get('content-disposition') || '';
    body = Buffer.from(await r.arrayBuffer());
  } catch (e) { body = Buffer.from(JSON.stringify({ ok: false, msg: String(e.message || e) })); }
  try {
    await fetch(base + '/api/node/result', { method: 'POST', headers: { 'Content-Type': 'application/json', Authorization: auth },
      body: JSON.stringify({ nodeId: NODE_ID, jobId: job.id, status, contentType: ctype, disposition: disp, bodyB64: body.toString('base64') }), signal: AbortSignal.timeout(300000) });
  } catch (e) { console.log('[reverse] could not deliver a result:', e.message); }
}

async function reverseLoop() {
  if (!CFG.panel) return;
  const base = CFG.panel.replace(/\/+$/, '');
  const auth = 'Basic ' + Buffer.from(`${AUTH_USER}:${NODE_API_KEY}`).toString('base64');
  let state = '';
  const say = (s, msg) => { if (state !== s) { state = s; console.log('[panel link] ' + msg); } };
  for (;;) {
    try {
      const r = await fetch(base + '/api/node/poll', { method: 'POST', headers: { 'Content-Type': 'application/json', Authorization: auth },
        body: JSON.stringify({ nodeId: NODE_ID, version: VERSION_RELEASE, stats: await nodeStats() }), signal: AbortSignal.timeout(45000) });
      if (r.status === 401) { panelLink.connected = false; panelLink.error = 'key rejected'; say('401', 'panel rejected this node\'s key. Press Configure in the panel and run the new command.'); await sleep(15000); continue; }
      if (!r.ok) { panelLink.connected = false; panelLink.error = 'HTTP ' + r.status; say('http' + r.status, `panel answered HTTP ${r.status}, retrying...`); await sleep(5000); continue; }
      const j = await r.json();
      panelLink.connected = true; panelLink.lastPoll = Date.now(); panelLink.error = '';
      say('ok', 'connected to the panel (outbound). The panel can now manage this node even without an open port.');
      for (const job of j.jobs || []) runJob(job, base, auth);
    } catch (e) { panelLink.connected = false; panelLink.error = String(e.message || e); say('err', `cannot reach the panel (${e.message}), retrying...`); await sleep(5000); }
  }
}

// Node start => every server on this node starts by itself (one by one, so the VPS is not hit all at once)
function autoStartAll() {
  let list = []; try { list = fs.readdirSync(SERVERS_DIR); } catch { /* none yet */ }
  list.filter(sid => validSid(sid) && loadCfg(sid) && !isRunning(sid)).forEach((sid, i) => setTimeout(() => {
    if (isRunning(sid) || removed.has(sid)) return;
    const [ok, msg] = startLocal(sid); console.log(`[autostart] ${sid}: ${ok ? 'started' : msg}`);
  }, 2000 + i * 1500));
}

async function shutdown() {
  console.log('\nStopping servers...');
  await Promise.all([...procs.keys()].filter(isRunning).map(stopLocal));
  process.exit(0);
}

// ------------------------------------------------------------------ main
(async () => {
  const [, , cmd, ...rest] = process.argv;
  if (cmd === 'configure') {
    const arg = n => { const i = rest.indexOf('--' + n); return i !== -1 ? rest[i + 1] : ''; };
    const panel = arg('panel'), key = arg('key'), mode = (arg('mode') || CFG.mode || 'both').toLowerCase();
    if (!panel || !key) { console.log('Usage: node node.js configure --panel <PANEL_URL> --key <KEY> [--mode inbound|outbound|both]'); process.exit(1); }
    if (!MODES.includes(mode)) { console.log('Bad --mode. Use one of: inbound, outbound, both'); process.exit(1); }
    process.exit(await configure(panel, key, mode));
  }
  if (!NODE_API_KEY) {
    console.log('This node is not configured yet.');
    console.log('In the panel open Nodes > Configure, then run the command it shows:');
    console.log('   node node.js configure --panel <PANEL_URL> --key <KEY>');
    process.exit(1);
  }
  process.on('SIGINT', shutdown); process.on('SIGTERM', shutdown);
  const server = http.createServer((req, res) => { handle(req, res).catch(e => { try { send(res, 500, { ok: false, msg: String(e.message || e) }); } catch { /* socket closed */ } }); });
  server.requestTimeout = 0;
  // outbound-only: nothing is exposed; the node's own link back to itself (127.0.0.1) is all it needs
  server.listen(NODE_PORT, MODE === 'outbound' ? '127.0.0.1' : '0.0.0.0', () => {
    console.log('='.repeat(56));
    console.log(`  BOTNEXAHOST node daemon (Node.js ${process.version})  |  node=${CFG.name || NODE_ID}  port=${NODE_PORT}`);
    console.log(`  mode: ${MODE}  ` + ({ inbound: `(panel connects to this node on port ${NODE_PORT} - open that port)`, outbound: '(this node connects out to the panel - no open port needed)', both: `(outbound link + direct on port ${NODE_PORT})` })[MODE]);
    console.log(`  panel: ${CFG.panel || '?'}`);
    console.log('='.repeat(56));
  });
  if (MODE !== 'inbound') reverseLoop();
  autoStartAll();
})();
