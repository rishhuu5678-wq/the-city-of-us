'use strict';
/**
 * Sunset City — game server
 * -----------------------------------------------------------------------------
 * Zero npm dependencies. Run with:   node server.js
 *
 * Responsibilities
 *   1. Serve the static client from /public (with gzip + caching)
 *   2. Accept WebSocket connections on /ws (hand-rolled RFC-6455 — no `ws` pkg)
 *   3. Manage private rooms with 6-character codes (max 2 players by default)
 *   4. Relay player positions/animations at 20 Hz so both clients see each other
 *   5. Relay chat + emotes, rate-limited
 *   6. Reserve a disconnected player's seat for 45 s so reconnect is seamless
 *
 * Design note on trust: this is a two-person social world, not a competitive
 * shooter, so each client is authoritative over its OWN position and the server
 * relays. The server still validates types, clamps positions to the world bounds
 * and rate-limits chat. (If this ever becomes competitive, add server-side
 * movement simulation — the message format already carries what's needed.)
 */

const http = require('http');
const fs = require('fs');
const path = require('path');
const zlib = require('zlib');
const crypto = require('crypto');

// ---------------------------------------------------------------------------
// Configuration
// ---------------------------------------------------------------------------
const PORT = Number(process.env.PORT || 3000);
const HOST = process.env.HOST || '0.0.0.0';
const MAX_PLAYERS = Number(process.env.MAX_PLAYERS || 2);
const TICK_HZ = 20;                       // snapshot broadcast rate
const SEAT_RESERVE_MS = 45000;            // how long a disconnected seat is held
const EMPTY_ROOM_TTL_MS = 60000;          // delete rooms with no seats after this
const HEARTBEAT_INTERVAL_MS = 15000;      // server -> client ping
const HEARTBEAT_TIMEOUT_MS = 45000;       // drop silent sockets
const MAX_MESSAGE_BYTES = 64 * 1024;
const WORLD_BOUND = 60;                   // matches client world extent
const CHAT_MAX_LEN = 200;
const CHAT_RATE = { windowMs: 6000, max: 6 };

// Unambiguous alphabet: no O/0 or I/1, so codes are easy to read aloud.
const CODE_ALPHABET = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
const CODE_LENGTH = 6;

// ---------------------------------------------------------------------------
// Minimal WebSocket (RFC 6455) — server side
// ---------------------------------------------------------------------------
const WS_MAGIC = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';

function wsAccept(key) {
  return crypto.createHash('sha1').update(key + WS_MAGIC).digest('base64');
}

class WebSocketConnection {
  constructor(socket, { maxPayload = MAX_MESSAGE_BYTES } = {}) {
    this.socket = socket;
    this.open = true;
    this.maxPayload = maxPayload;
    this.buf = Buffer.alloc(0);
    this.fragments = [];
    this.fragmentOpcode = 0;
    this.closeSent = false;
    this.onmessage = null;   // (text) => void
    this.onclose = null;     // () => void
    this.onpong = null;      // () => void

    socket.setNoDelay(true);
    socket.on('data', (chunk) => this._onData(chunk));
    socket.on('close', () => this._finalize());
    socket.on('error', () => this._finalize());
  }

  // -- inbound -------------------------------------------------------------
  _onData(chunk) {
    if (!this.open) return;
    this.buf = this.buf.length ? Buffer.concat([this.buf, chunk]) : chunk;
    let guard = 0;
    while (this.open && guard++ < 1000) {
      const frame = this._readFrame();
      if (!frame) return;
      this._handleFrame(frame);
    }
  }

  _readFrame() {
    const b = this.buf;
    if (b.length < 2) return null;
    const fin = (b[0] & 0x80) !== 0;
    const opcode = b[0] & 0x0f;
    const masked = (b[1] & 0x80) !== 0;
    let len = b[1] & 0x7f;
    let offset = 2;

    if (len === 126) {
      if (b.length < 4) return null;
      len = b.readUInt16BE(2);
      offset = 4;
    } else if (len === 127) {
      if (b.length < 10) return null;
      const hi = b.readUInt32BE(2);
      const lo = b.readUInt32BE(6);
      len = hi * 2 ** 32 + lo;
      offset = 10;
    }

    if (len > this.maxPayload) {
      this.close(1009, 'Message too large');
      return null;
    }

    const maskStart = offset;
    if (masked) offset += 4;
    if (b.length < offset + len) return null; // wait for more bytes

    let payload = b.subarray(offset, offset + len);
    if (masked) {
      const key = b.subarray(maskStart, maskStart + 4);
      const out = Buffer.allocUnsafe(len);
      for (let i = 0; i < len; i++) out[i] = payload[i] ^ key[i & 3];
      payload = out;
    } else {
      payload = Buffer.from(payload); // copy out of the ring of pending data
    }
    this.buf = b.subarray(offset + len);
    return { fin, opcode, payload };
  }

  _handleFrame({ fin, opcode, payload }) {
    // Control frames (0x8..0xA) must never be fragmented and are <= 125 bytes.
    if (opcode >= 0x8) {
      if (opcode === 0x8) {                 // close
        // Echo the peer's status code (RFC 6455 §5.5.1) instead of always 1000,
        // otherwise a client-initiated abnormal close is reported as normal.
        let code = 1000;
        if (payload.length >= 2) {
          const received = payload.readUInt16BE(0);
          if (received >= 1000 && received < 5000) code = received;
        }
        this.close(code, '');
      } else if (opcode === 0x9) {          // ping -> pong

        this._write(0x9, payload);
      } else if (opcode === 0xA) {          // pong
        if (this.onpong) this.onpong();
      }
      return;
    }

    if (opcode === 0x0) {                   // continuation
      this.fragments.push(payload);
      if (!fin) return;
      const full = Buffer.concat(this.fragments);
      const op = this.fragmentOpcode;
      this.fragments = [];
      this.fragmentOpcode = 0;
      this._deliver(op, full);
      return;
    }

    if (!fin) {                             // start of a fragmented message
      this.fragmentOpcode = opcode;
      this.fragments = [payload];
      return;
    }
    this._deliver(opcode, payload);
  }

  _deliver(opcode, payload) {
    const total = this.fragments.length ? Buffer.concat([...this.fragments, payload]) : payload;
    if (total.length > this.maxPayload) { this.close(1009, 'Message too large'); return; }
    if (opcode === 0x1) {
      if (this.onmessage) this.onmessage(total.toString('utf8'));
    }
    // Binary frames are unused by this protocol and intentionally ignored.
  }

  // -- outbound ------------------------------------------------------------
  _frame(opcode, payload) {
    const len = payload.length;
    let header;
    if (len < 126) {
      header = Buffer.allocUnsafe(2);
      header[1] = len;
    } else if (len < 65536) {
      header = Buffer.allocUnsafe(4);
      header[1] = 126;
      header.writeUInt16BE(len, 2);
    } else {
      header = Buffer.allocUnsafe(10);
      header[1] = 127;
      header.writeUInt32BE(0, 2);
      header.writeUInt32BE(len, 6);
    }
    header[0] = 0x80 | opcode; // FIN + opcode
    return Buffer.concat([header, payload]);
  }

  _write(opcode, payload) {
    if (!this.open || !this.socket.writable) return;
    try { this.socket.write(this._frame(opcode, payload)); } catch (_) { this._finalize(); }
  }

  send(text) { this._write(0x1, Buffer.from(text, 'utf8')); }
  ping() { this._write(0x9, Buffer.alloc(0)); }

  close(code = 1000, reason = '') {
    if (this.closeSent) return;
    this.closeSent = true;
    const reasonBuf = Buffer.from(String(reason).slice(0, 120), 'utf8');
    const payload = Buffer.allocUnsafe(2 + reasonBuf.length);
    payload.writeUInt16BE(code, 0);
    reasonBuf.copy(payload, 2);
    this._write(0x8, payload);
    this.open = false;
    try { this.socket.end(); } catch (_) { /* already gone */ }
    this._finalize();
  }

  terminate() {
    this.open = false;
    try { this.socket.destroy(); } catch (_) { /* already gone */ }
    this._finalize();
  }

  _finalize() {
    if (this._done) return;
    this._done = true;
    this.open = false;
    if (this.onclose) { const cb = this.onclose; this.onclose = null; cb(); }
  }
}

// ---------------------------------------------------------------------------
// Room / player model
// ---------------------------------------------------------------------------
let nextPlayerId = 1;

/** @type {Map<string, Room>} */
const rooms = new Map();

class Room {
  constructor(code) {
    this.code = code;
    this.seats = new Map();  // playerId -> Player (seat survives disconnect)
    this.emptySince = null;
    this.createdAt = Date.now();
    this.lastScore = 0;
  }

  get connectedPlayers() {
    return [...this.seats.values()].filter((p) => p.connected);
  }

  get occupiedSeats() {
    return this.seats.size;
  }
}

const PALETTES = 6;

function makeToken() {
  return crypto.randomBytes(18).toString('base64url');
}

function sanitizeName(raw) {
  const cleaned = String(raw == null ? '' : raw)
    .replace(/[\u0000-\u001f\u007f]/g, '')
    .replace(/[<>]/g, '')
    .trim()
    .slice(0, 16);
  return cleaned || 'Explorer';
}

function makeCode() {
  for (let attempt = 0; attempt < 200; attempt++) {
    let code = '';
    const bytes = crypto.randomBytes(CODE_LENGTH);
    for (let i = 0; i < CODE_LENGTH; i++) code += CODE_ALPHABET[bytes[i] % CODE_ALPHABET.length];
    if (!rooms.has(code)) return code;
  }
  throw new Error('Could not allocate room code');
}

function pickColor(room) {
  const used = new Set([...room.seats.values()].map((p) => p.color));
  for (let i = 0; i < PALETTES; i++) if (!used.has(i)) return i;
  return 0;
}

function publicPlayer(p) {
  return { id: p.id, name: p.name, color: p.color, connected: p.connected };
}

// ---------------------------------------------------------------------------
// Message helpers
// ---------------------------------------------------------------------------
function send(conn, obj) {
  if (!conn || !conn.open) return;
  conn.send(JSON.stringify(obj));
}

function sendError(conn, code, message) {
  send(conn, { t: 'error', code, message });
}

function broadcast(room, obj, { except = null } = {}) {
  const text = JSON.stringify(obj);
  for (const p of room.seats.values()) {
    if (!p.connected || !p.conn) continue;
    if (except && p.id === except) continue;
    if (p.conn.open) p.conn.send(text);
  }
}

// ---------------------------------------------------------------------------
// Client session handling
// ---------------------------------------------------------------------------
function handleConnection(conn, req) {
  /** @type {{player: Player|null}} */
  const session = { player: null, alive: true };

  conn.onpong = () => { session.alive = true; };

  conn.onmessage = (text) => {
    let msg;
    try {
      msg = JSON.parse(text);
    } catch (_) {
      return sendError(conn, 'bad_json', 'That message could not be read.');
    }
    if (!msg || typeof msg !== 'object' || typeof msg.t !== 'string') {
      return sendError(conn, 'bad_message', 'Malformed message.');
    }
    try {
      routeMessage(session, msg, conn);
    } catch (err) {
      console.error('[msg] handler error:', err && err.message);
      sendError(conn, 'server_error', 'Something went wrong on the server.');
    }
  };

  conn.onclose = () => {
    const p = session.player;
    if (!p) return;
    p.connected = false;
    p.conn = null;
    p.disconnectedAt = Date.now();
    const room = rooms.get(p.room);
    if (!room) return;
    broadcast(room, { t: 'peer_offline', id: p.id, name: p.name, reserveMs: SEAT_RESERVE_MS });
    console.log(`[room ${room.code}] ${p.name} disconnected (seat held ${SEAT_RESERVE_MS / 1000}s)`);
  };

  // Greet so the client can measure latency immediately.
  send(conn, { t: 'hello', serverTime: Date.now(), maxPlayers: MAX_PLAYERS });
}

function routeMessage(session, msg, conn) {
  switch (msg.t) {
    case 'ping': {
      send(conn, { t: 'pong', echo: msg.t0, serverTime: Date.now() });
      return;
    }
    case 'join': return handleJoin(session, msg, conn);
    case 'resume': return handleResume(session, msg, conn);
    case 'input': return handleInput(session, msg);
    case 'chat': return handleChat(session, msg);
    case 'emote': return handleEmote(session, msg);
    case 'leave': return handleLeave(session);
    default:
      return sendError(conn, 'unknown_type', `Unknown message type "${msg.t}".`);
  }
}

function attachPlayer(conn, session, room, player) {
  player.connected = true;
  player.conn = conn;
  player.disconnectedAt = null;
  session.player = player;
  room.emptySince = null;

  const peers = [...room.seats.values()]
    .filter((p) => p.id !== player.id)
    .map((p) => ({ ...publicPlayer(p), x: p.pos.x, y: p.pos.y, z: p.pos.z, yaw: p.yaw }));

  send(conn, {
    t: 'joined',
    room: room.code,
    selfId: player.id,
    token: player.token,
    name: player.name,
    color: player.color,
    pos: { ...player.pos },
    yaw: player.yaw,
    maxPlayers: MAX_PLAYERS,
    peers,
    serverTime: Date.now(),
  });

  broadcast(room, {
    t: 'peer_join',
    player: { ...publicPlayer(player), x: player.pos.x, y: player.pos.y, z: player.pos.z, yaw: player.yaw },
  }, { except: player.id });

  console.log(`[room ${room.code}] ${player.name} joined (${room.connectedPlayers.length}/${MAX_PLAYERS})`);
}

function handleJoin(session, msg, conn) {
  if (session.player) return sendError(conn, 'already_joined', 'You are already in a room.');

  const name = sanitizeName(msg.name);
  const mode = msg.mode === 'create' ? 'create' : 'join';
  let room;

  if (mode === 'create') {
    room = new Room(makeCode());
    rooms.set(room.code, room);
  } else {
    const code = String(msg.code || '').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, CODE_LENGTH);
    if (code.length !== CODE_LENGTH) {
      return sendError(conn, 'bad_code', 'A room code is 6 characters.');
    }
    room = rooms.get(code);
    if (!room) return sendError(conn, 'room_not_found', 'No room with that code. Check the code and try again.');
  }

  if (room.occupiedSeats >= MAX_PLAYERS) {
    if (mode === 'create') rooms.delete(room.code); // don't leak an unused room
    return sendError(conn, 'room_full', `That room is full (${MAX_PLAYERS} players max).`);
  }

  const player = {
    id: `p${nextPlayerId++}`,
    token: makeToken(),
    name,
    color: pickColor(room),
    room: room.code,
    conn,
    connected: true,
    pos: spawnPoint(room),
    yaw: 0,
    moving: false,
    state: 'idle',
    lastInputAt: 0,
    chatWindow: [],
    disconnectedAt: null,
  };
  room.seats.set(player.id, player);
  attachPlayer(conn, session, room, player);
}

function handleResume(session, msg, conn) {
  if (session.player) return sendError(conn, 'already_joined', 'Already connected.');
  const code = String(msg.room || '').toUpperCase().slice(0, CODE_LENGTH);
  const room = rooms.get(code);
  if (!room) return sendError(conn, 'room_not_found', 'That room no longer exists.');

  const token = String(msg.token || '');
  const player = [...room.seats.values()].find((p) => p.token === token);
  if (!player) return sendError(conn, 'seat_expired', 'Your seat expired. Please rejoin.');
  if (player.connected) player.conn && player.conn.terminate(); // drop the stale socket

  if (typeof msg.name === 'string') player.name = sanitizeName(msg.name);
  attachPlayer(conn, session, room, player);
  send(conn, { t: 'resumed', id: player.id });
}

function spawnPoint(room) {
  // Two spawn pads so the players don't overlap on arrival.
  const index = room.seats.size;
  return { x: index === 0 ? -2 : 2, y: 0, z: 4 };
}

function clamp(n, min, max) { return Math.min(max, Math.max(min, n)); }
function num(v) { return typeof v === 'number' && Number.isFinite(v) ? v : null; }

function handleInput(session, msg) {
  const p = session.player;
  if (!p) return;
  const x = num(msg.x), y = num(msg.y), z = num(msg.z);
  if (x === null || y === null || z === null) return;

  p.pos.x = clamp(x, -WORLD_BOUND, WORLD_BOUND);
  p.pos.y = clamp(y, 0, 20);
  p.pos.z = clamp(z, -WORLD_BOUND, WORLD_BOUND);
  const yaw = num(msg.yaw);
  if (yaw !== null) p.yaw = yaw;
  p.moving = Boolean(msg.moving);
  const state = String(msg.state || 'idle');
  p.state = ['idle', 'walk', 'run', 'dance'].includes(state) ? state : 'idle';
  p.lastInputAt = Date.now();
}

function handleChat(session, msg) {
  const p = session.player;
  if (!p) return;
  const room = rooms.get(p.room);
  if (!room) return;

  const now = Date.now();
  p.chatWindow = p.chatWindow.filter((ts) => now - ts < CHAT_RATE.windowMs);
  if (p.chatWindow.length >= CHAT_RATE.max) {
    return sendError(p.conn, 'rate_limited', 'Slow down — too many messages.');
  }

  const text = String(msg.text == null ? '' : msg.text)
    .replace(/[\u0000-\u001f\u007f]/g, ' ')
    .replace(/[<>]/g, '')
    .trim()
    .slice(0, CHAT_MAX_LEN);
  if (!text) return;
  p.chatWindow.push(now);

  broadcast(room, {
    t: 'chat',
    id: p.id,
    name: p.name,
    color: p.color,
    text,
    ts: now,
  });
}

const EMOTES = new Set(['wave', 'dance', 'sit', 'stop']);

function handleEmote(session, msg) {
  const p = session.player;
  if (!p) return;
  const room = rooms.get(p.room);
  if (!room) return;
  const name = String(msg.name || '');
  if (!EMOTES.has(name)) return;
  p.state = name === 'wave' ? 'wave' : name === 'dance' ? 'dance' : 'idle';
  // serverTime drives synchronized animation on both clients
  broadcast(room, { t: 'emote', id: p.id, name, serverTime: Date.now() });
}

function handleLeave(session) {
  const p = session.player;
  if (!p) return;
  const room = rooms.get(p.room);
  if (room) removeSeat(room, p.id, 'left');
  session.player = null;
  if (p.conn) p.conn.close(1000, 'left');
}

function removeSeat(room, playerId, reason) {
  const p = room.seats.get(playerId);
  if (!p) return;
  room.seats.delete(playerId);
  if (room.seats.size === 0) room.emptySince = Date.now();
  broadcast(room, { t: 'peer_leave', id: playerId, name: p.name, reason });
  console.log(`[room ${room.code}] ${p.name} removed (${reason}) — ${room.seats.size} seat(s)`);
}

// ---------------------------------------------------------------------------
// Game loop: broadcast snapshots at TICK_HZ
// ---------------------------------------------------------------------------
let lastTick = Date.now();

function tick() {
  const now = Date.now();
  lastTick = now;

  for (const room of rooms.values()) {
    const players = [...room.seats.values()];
    if (players.length === 0) continue;

    const snapshot = {
      t: 'snapshot',
      now,
      players: players.map((p) => ({
        id: p.id,
        x: Math.round(p.pos.x * 100) / 100,
        y: Math.round(p.pos.y * 100) / 100,
        z: Math.round(p.pos.z * 100) / 100,
        yaw: Math.round(p.yaw * 100) / 100,
        mv: p.moving ? 1 : 0,
        st: p.state,
        on: p.connected ? 1 : 0,
      })),
    };
    const text = JSON.stringify(snapshot);
    for (const p of players) {
      if (p.connected && p.conn && p.conn.open) p.conn.send(text);
    }
  }
}

setInterval(tick, Math.round(1000 / TICK_HZ));

// Housekeeping: expire reserved seats, reap empty rooms, heartbeat.
setInterval(() => {
  const now = Date.now();

  for (const room of [...rooms.values()]) {
    for (const p of [...room.seats.values()]) {
      if (!p.connected && p.disconnectedAt && now - p.disconnectedAt > SEAT_RESERVE_MS) {
        if (p.conn) p.conn.terminate();
        removeSeat(room, p.id, 'expired');
      }
    }
    if (room.seats.size === 0) {
      if (!room.emptySince) room.emptySince = now;
      if (now - room.emptySince > EMPTY_ROOM_TTL_MS) {
        rooms.delete(room.code);
        console.log(`[room ${room.code}] closed (empty)`);
      }
    }
  }
}, 5000);

setInterval(() => {
  for (const room of rooms.values()) {
    for (const p of room.seats.values()) {
      if (!p.connected || !p.conn) continue;
      p.conn.ping();
    }
  }
}, HEARTBEAT_INTERVAL_MS);

// ---------------------------------------------------------------------------
// Static file server (with in-memory gzip cache for text assets)
// ---------------------------------------------------------------------------
// Static root is ./public in the development layout. The deployment bundle is
// just two flat files (server.js + index.html), so fall back to the app folder.
const PUBLIC_DIR = fs.existsSync(path.join(__dirname, 'public'))
  ? path.join(__dirname, 'public')
  : __dirname;
const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.mjs': 'text/javascript; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.png': 'image/png',
  '.jpg': 'image/jpeg',
  '.webp': 'image/webp',
  '.mp3': 'audio/mpeg',
  '.ogg': 'audio/ogg',
  '.woff2': 'font/woff2',
  '.ico': 'image/x-icon',
};
const COMPRESSIBLE = new Set(['.html', '.js', '.mjs', '.css', '.json', '.svg']);
const gzipCache = new Map(); // filepath -> {mtime, buf}

function gzipFor(filePath, raw, mtimeMs) {
  const cached = gzipCache.get(filePath);
  if (cached && cached.mtime === mtimeMs) return cached.buf;
  const buf = zlib.gzipSync(raw, { level: 6 });
  gzipCache.set(filePath, { mtime: mtimeMs, buf });
  return buf;
}

function handleHttp(req, res) {
  const url = new URL(req.url, `http://${req.headers.host || 'localhost'}`);

  if (url.pathname === '/api/health') {
    const body = JSON.stringify({
      ok: true,
      rooms: rooms.size,
      players: [...rooms.values()].reduce((n, r) => n + r.connectedPlayers.length, 0),
      uptime: Math.round(process.uptime()),
    });
    res.writeHead(200, { 'content-type': MIME['.json'], 'cache-control': 'no-store' });
    return res.end(body);
  }

  if (url.pathname.startsWith('/api/room/')) {
    // Lightweight pre-flight check so the UI can say "room full" before connecting.
    const code = url.pathname.split('/').pop().toUpperCase();
    const room = rooms.get(code);
    res.writeHead(200, { 'content-type': MIME['.json'], 'cache-control': 'no-store' });
    return res.end(JSON.stringify({
      exists: Boolean(room),
      players: room ? room.connectedPlayers.length : 0,
      capacity: MAX_PLAYERS,
    }));
  }

  let pathname = decodeURIComponent(url.pathname);
  if (pathname === '/' || pathname === '') pathname = '/index.html';

  const resolved = path.resolve(PUBLIC_DIR, '.' + pathname);
  if (!resolved.startsWith(PUBLIC_DIR)) {         // path traversal guard
    res.writeHead(403, { 'content-type': 'text/plain' });
    return res.end('Forbidden');
  }

  fs.stat(resolved, (err, stat) => {
    if (err || !stat.isFile()) {
      res.writeHead(404, { 'content-type': 'text/plain; charset=utf-8' });
      return res.end('Not found');
    }
    const ext = path.extname(resolved).toLowerCase();
    const type = MIME[ext] || 'application/octet-stream';
    const headers = { 'content-type': type };
    // vendor/ is immutable; app files must revalidate so edits show up instantly
    headers['cache-control'] = pathname.startsWith('/vendor/')
      ? 'public, max-age=604800, immutable'
      : 'no-cache';

    fs.readFile(resolved, (readErr, raw) => {
      if (readErr) {
        res.writeHead(500, { 'content-type': 'text/plain' });
        return res.end('Read error');
      }
      const acceptsGzip = String(req.headers['accept-encoding'] || '').includes('gzip');
      if (acceptsGzip && COMPRESSIBLE.has(ext) && raw.length > 1024) {
        const buf = gzipFor(resolved, raw, stat.mtimeMs);
        headers['content-encoding'] = 'gzip';
        headers['content-length'] = buf.length;
        res.writeHead(200, headers);
        return res.end(req.method === 'HEAD' ? undefined : buf);
      }
      headers['content-length'] = raw.length;
      res.writeHead(200, headers);
      res.end(req.method === 'HEAD' ? undefined : raw);
    });
  });
}

const server = http.createServer(handleHttp);

server.on('upgrade', (req, socket, head) => {
  let pathname = '/';
  try { pathname = new URL(req.url, 'http://localhost').pathname; } catch (_) { /* ignore */ }
  const key = req.headers['sec-websocket-key'];
  const upgrade = String(req.headers.upgrade || '').toLowerCase();

  if (pathname !== '/ws' || !key || upgrade !== 'websocket') {
    socket.write('HTTP/1.1 400 Bad Request\r\nConnection: close\r\n\r\n');
    socket.destroy();
    return;
  }

  socket.write(
    'HTTP/1.1 101 Switching Protocols\r\n' +
    'Upgrade: websocket\r\n' +
    'Connection: Upgrade\r\n' +
    `Sec-WebSocket-Accept: ${wsAccept(key)}\r\n\r\n`
  );

  const conn = new WebSocketConnection(socket);
  if (head && head.length) conn._onData(head);
  handleConnection(conn, req);
});

server.listen(PORT, HOST, () => {
  console.log(`\n  THE CITY OF US — game server`);
  console.log(`  ───────────────────────────────────────────`);
  console.log(`  http://localhost:${PORT}   (WebSocket: /ws)`);
  console.log(`  Rooms: private, ${MAX_PLAYERS} players max, 6-char codes`);
  console.log(`  Tick: ${TICK_HZ} Hz · seat reserve: ${SEAT_RESERVE_MS / 1000}s\n`);
});

// Clean shutdown so file edits / tests don't leave a port bound.
for (const sig of ['SIGINT', 'SIGTERM']) {
  process.on(sig, () => {
    console.log(`\n[server] ${sig} — shutting down`);
    for (const room of rooms.values()) {
      for (const p of room.seats.values()) {
        if (p.conn) { try { p.conn.close(1001, 'Server shutting down'); } catch (_) {} }
      }
    }
    server.close(() => process.exit(0));
    setTimeout(() => process.exit(0), 800);
  });
}

module.exports = { server, rooms, Room, MAX_PLAYERS };
