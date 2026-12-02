// api/trade.js
// Vercel Serverless Function (Singapore `sin1`) — Jembatan Cloud Trading
// Binance USDT-M Futures (DEMO & LIVE) saat dibuka dari HP / Vercel tanpa Gateway PC.
//
// Keamanan berlapis:
//   1. Isolasi Stateless Murni per-request: kredensial & saldo TIDAK PERNAH disimpan
//      di memori global container — pengguna lain yang membuka URL Vercel tidak pernah
//      melihat akun/kunci milikmu.
//   2. Validasi Origin ketat (hanya mengizinkan request dari domain Vercel milikmu sendiri / localhost)
//      + header anti-CSRF `X-Analyzer-Trade: 1` pada semua request POST.
//   3. Dukungan ganda kredensial:
//      a) Simpan lokal di HP (localStorage perangkatmu sendiri, dikirim terenkripsi via HTTPS per request), ATAU
//      b) Vault Server Vercel (`BINANCE_DEMO_API_KEY`, `BINANCE_LIVE_API_KEY`, dll. di Vercel Env Vars)
//         yang WAJIB dikunci dengan `ANALYZER_ACCESS_PIN` (timing-safe comparison).

const crypto = require('node:crypto');

const { createTradeEngine } = (function() {
const module = { exports: {} };
const exports = module.exports;
/**
 * ANALYZER Companion — Trade Engine (USDT-M Futures: DEMO & LIVE)
 * ----------------------------------------------------------------
 * Modul eksekusi & sinkronisasi akun pribadi Binance USDⓈ-M Futures yang berjalan
 * 100% lokal di mesin pengguna (127.0.0.1:8125).
 *
 * Fitur utama:
 *   1. Dua lingkungan terisolasi:
 *      - DEMO : https://demo-fapi.binance.com + wss://demo-fstream.binance.com
 *      - LIVE : https://fapi.binance.com      + wss://fstream.binance.com
 *   2. Kredensial disimpan lokal di gateway/.trade-secrets.json (masuk .gitignore),
 *      Secret Key TIDAK PERNAH dikirim keluar ke browser.
 *   3. DoH anti-blokir ISP (memakai resolveHost dari gateway.js) + kalibrasi jam
 *      otomatis (anti -1021 Timestamp outside recvWindow).
 *   4. Hedge Mode (LONG/SHORT) + auto-CROSSED margin + presisi tickSize/stepSize ketat.
 *   5. Algo Order API (/fapi/v1/algoOrder) untuk STOP_MARKET / TAKE_PROFIT_MARKET
 *      (menghindari error -4120 Binance) dengan workingType=MARK_PRICE & closePosition=true.
 *   6. Watcher "SL Siaga" (gateway/.pending-sl.json): memasang SL otomatis begitu
 *      Limit Entry kejemput (via User Data Stream WS real-time + rekonsiliasi berkala),
 *      serta otomatis dibatalkan bila Limit Entry di-cancel dari HP maupun PC.
 */

const https = require('https');
const tls = require('tls');
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');
let WebSocket = null;
try {
  ({ WebSocket } = require('ws'));
} catch (e) {
  WebSocket = typeof globalThis !== 'undefined' && globalThis.WebSocket ? globalThis.WebSocket : null;
}

const HOSTS = {
  demo: {
    rest: 'demo-fapi.binance.com',
    ws: 'demo-fstream.binance.com',
    label: 'DEMO',
  },
  live: {
    rest: 'fapi.binance.com',
    ws: 'fstream.binance.com',
    label: 'LIVE',
  },
};

const SECRETS_FILE = path.join(__dirname, '.trade-secrets.json');
const PENDING_SL_FILE = path.join(__dirname, '.pending-sl.json');

const EXCHANGE_INFO_TTL_MS = 30 * 60 * 1000;
const BRACKETS_TTL_MS = 30 * 60 * 1000;
const CLOCK_SYNC_TTL_MS = 5 * 60 * 1000;
const LISTEN_KEY_KEEPALIVE_MS = 25 * 60 * 1000;

// ---------- Utilitas presisi desimal ketat (bebas float drift & eksponen) ----------

function parseStepSpec(stepStr, fallbackDecimals = 4) {
  if (!stepStr && stepStr !== 0) {
    return { decimals: fallbackDecimals, stepInt: 1n, scale: 10n ** BigInt(fallbackDecimals) };
  }
  let s = String(stepStr).trim();
  if (/e/i.test(s)) {
    const n = Number(s);
    s = Number.isFinite(n) && n > 0 ? n.toFixed(12) : '0.0001';
  }
  if (s.includes('.')) s = s.replace(/0+$/, '').replace(/\.$/, '');
  const dot = s.indexOf('.');
  const decimals = dot === -1 ? 0 : (s.length - dot - 1);
  const digits = s.replace('.', '') || '1';
  let stepInt = 1n;
  try {
    stepInt = BigInt(digits);
    if (stepInt <= 0n) stepInt = 1n;
  } catch (e) {
    stepInt = 1n;
  }
  return { decimals, stepInt, scale: 10n ** BigInt(decimals) };
}

function formatUnitsToDecimal(unitsBig, decimals) {
  const neg = unitsBig < 0n;
  const abs = neg ? -unitsBig : unitsBig;
  const raw = abs.toString().padStart(decimals + 1, '0');
  if (decimals === 0) return (neg ? '-' : '') + raw;
  const head = raw.slice(0, raw.length - decimals) || '0';
  const tail = raw.slice(raw.length - decimals).replace(/0+$/, '');
  const joined = tail ? `${head}.${tail}` : head;
  return (neg && joined !== '0') ? `-${joined}` : joined;
}

/** Bulatkan KE BAWAH sesuai stepSize LOT_SIZE Binance (wajib untuk quantity). */
function floorToStep(value, stepStr) {
  const num = Number(value);
  if (!Number.isFinite(num) || num <= 0) return '0';
  const { decimals, stepInt, scale } = parseStepSpec(stepStr, 4);
  const scaled = BigInt(Math.floor(num * Number(scale) + 1e-7));
  const snapped = (scaled / stepInt) * stepInt;
  if (snapped <= 0n) return '0';
  return formatUnitsToDecimal(snapped, decimals);
}

/** Bulatkan KE TERDEKAT sesuai tickSize PRICE_FILTER Binance (wajib untuk price/triggerPrice). */
function roundToTick(value, tickStr) {
  const num = Number(value);
  if (!Number.isFinite(num) || num <= 0) return '0';
  const { decimals, stepInt, scale } = parseStepSpec(tickStr, 4);
  const scaled = BigInt(Math.round(num * Number(scale)));
  const half = stepInt / 2n;
  const snapped = ((scaled + half) / stepInt) * stepInt;
  if (snapped <= 0n) return '0';
  return formatUnitsToDecimal(snapped, decimals);
}

function maskKey(key) {
  if (!key || typeof key !== 'string') return '';
  const k = key.trim();
  if (k.length <= 8) return '••••';
  return `${k.slice(0, 4)}…${k.slice(-4)}`;
}

function normalizeMode(m) {
  return m === 'live' ? 'live' : 'demo';
}

function friendlyBinanceError(code, msg) {
  const c = Number(code);
  if (c === -2019) return `Saldo margin tidak cukup (${msg})`;
  if (c === -2021) return `Harga pemicu SL/TP sudah terlewati oleh harga sekarang (${msg})`;
  if (c === -2022) return `Order ReduceOnly/Close ditolak karena posisi belum terbuka (${msg})`;
  if (c === -4164) return `Ukuran order di bawah batas minimum Notional Binance (${msg})`;
  if (c === -1111) return `Presisi angka desimal melebihi batas koin ini (${msg})`;
  if (c === -4061) return `Mode posisi (Hedge/One-Way) tidak cocok (${msg})`;
  if (c === -2015) return `API Key / Secret salah, IP belum diizinkan, atau izin 'Enable Futures' belum dicentang (${msg})`;
  if (c === -1021) return `Jam PC selisih dengan server Binance (${msg})`;
  return msg || 'Request ke Binance ditolak';
}

// ---------- Factory TradeEngine ----------

function createTradeEngine(opts = {}) {
  const resolveHost = opts.resolveHost || ((host) => Promise.resolve(host));
  const invalidateCache = opts.invalidateCache || (() => {});
  const secretsPath = opts.secretsPath || SECRETS_FILE;
  const pendingSlPath = opts.pendingSlPath || PENDING_SL_FILE;
  const httpRequestImpl = opts.httpRequestImpl || null; // untuk unit test mock
  const enableBackgroundLoops = opts.enableBackgroundLoops !== false;
  const persistToDisk = opts.persistToDisk !== false;

  // Kredensial: { mode: 'demo'|'live', demo: { apiKey, apiSecret }, live: { apiKey, apiSecret } }
  function sanitizeSecretsObj(raw) {
    const base = {
      mode: 'demo',
      demo: { apiKey: '', apiSecret: '' },
      live: { apiKey: '', apiSecret: '' },
    };
    if (!raw || typeof raw !== 'object') return base;
    base.mode = normalizeMode(raw.mode);
    for (const m of ['demo', 'live']) {
      if (raw[m] && typeof raw[m] === 'object') {
        base[m].apiKey = typeof raw[m].apiKey === 'string' ? raw[m].apiKey.trim() : '';
        base[m].apiSecret = typeof raw[m].apiSecret === 'string' ? raw[m].apiSecret.trim() : '';
      }
    }
    return base;
  }

  function loadSecrets() {
    if (opts.initialSecrets) return sanitizeSecretsObj(opts.initialSecrets);
    if (!persistToDisk) return sanitizeSecretsObj(null);
    try {
      if (!fs.existsSync(secretsPath)) return sanitizeSecretsObj(null);
      const raw = JSON.parse(fs.readFileSync(secretsPath, 'utf8'));
      return sanitizeSecretsObj(raw);
    } catch (e) {
      console.warn('[TradeEngine] Gagal membaca .trade-secrets.json:', e.message);
      return sanitizeSecretsObj(null);
    }
  }

  function saveSecrets(next) {
    if (!persistToDisk) return;
    try {
      fs.writeFileSync(secretsPath, JSON.stringify(next, null, 2), { mode: 0o600 });
    } catch (e) {
      console.error('[TradeEngine] Gagal menyimpan .trade-secrets.json:', e.message);
      throw new Error('Gagal menyimpan kredensial ke disk lokal');
    }
  }

  function sanitizePendingSlsObj(raw) {
    const base = { demo: [], live: [] };
    if (!raw || typeof raw !== 'object') return base;
    for (const m of ['demo', 'live']) {
      if (Array.isArray(raw[m])) {
        base[m] = raw[m]
          .filter((p) => p && p.symbol && Number.isFinite(Number(p.slPrice)) && Number(p.slPrice) > 0)
          .map((p) => ({ ...p, firing: false }));
      }
    }
    return base;
  }

  function loadPendingSls() {
    if (opts.initialPendingSls) return sanitizePendingSlsObj(opts.initialPendingSls);
    if (!persistToDisk) return sanitizePendingSlsObj(null);
    try {
      if (!fs.existsSync(pendingSlPath)) return sanitizePendingSlsObj(null);
      const raw = JSON.parse(fs.readFileSync(pendingSlPath, 'utf8'));
      return sanitizePendingSlsObj(raw);
    } catch (e) {
      console.warn('[TradeEngine] Gagal membaca .pending-sl.json:', e.message);
      return sanitizePendingSlsObj(null);
    }
  }

  function exportPendingSls() {
    return {
      demo: pendingSls.demo.map(({ firing, ...rest }) => rest),
      live: pendingSls.live.map(({ firing, ...rest }) => rest),
    };
  }

  function savePendingSls() {
    if (!persistToDisk) return;
    try {
      fs.writeFileSync(pendingSlPath, JSON.stringify(exportPendingSls(), null, 2), { mode: 0o600 });
    } catch (e) {
      console.warn('[TradeEngine] Gagal menyimpan .pending-sl.json:', e.message);
    }
  }

  let secrets = loadSecrets();
  const pendingSls = loadPendingSls();
  const emittedEvents = [];

  // State per mode (mendukung sharedCaches untuk container serverless hangat — hanya data publik non-kredensial)
  const shared = opts.sharedCaches || null;
  const clockOffset = (shared && shared.clockOffset) || { demo: 0, live: 0 };
  const clockSyncedAt = (shared && shared.clockSyncedAt) || { demo: 0, live: 0 };
  const exchangeCache = (shared && shared.exchangeCache) || {
    demo: { at: 0, symbols: new Map(), inFlight: null },
    live: { at: 0, symbols: new Map(), inFlight: null },
  };
  const bracketCache = {
    demo: { at: 0, maxLev: new Map(), inFlight: null },
    live: { at: 0, maxLev: new Map(), inFlight: null },
  };
  const crossedConfirmed = { demo: new Set(), live: new Set() };

  function makeEmptyAccountState(mode) {
    return {
      mode,
      configured: false,
      connected: false,
      wsConnected: false,
      lastSyncAt: 0,
      lastError: null,
      dualSidePosition: true, // Hedge mode
      availableBalance: 0,
      walletBalance: 0,
      positions: [],
      openOrders: [],
      algoOrders: [],
      symbolLeverage: {},
    };
  }

  const accountStates = {
    demo: makeEmptyAccountState('demo'),
    live: makeEmptyAccountState('live'),
  };

  // Klien browser yang terhubung ke /trade-stream
  const wsClients = new Set();

  // State User Data Stream upstream ke Binance
  let userStream = {
    mode: null,
    listenKey: null,
    ws: null,
    keepaliveTimer: null,
    reconnectTimer: null,
    gen: 0,
  };

  let syncInFlight = null;
  let debouncedSyncTimer = null;
  let pollTimer = null;

  function activeMode() {
    return normalizeMode(secrets.mode);
  }

  function credsFor(mode) {
    const m = normalizeMode(mode);
    const c = secrets[m] || { apiKey: '', apiSecret: '' };
    return {
      apiKey: c.apiKey || '',
      apiSecret: c.apiSecret || '',
      configured: !!(c.apiKey && c.apiSecret),
    };
  }

  function getPublicConfig() {
    const demoC = credsFor('demo');
    const liveC = credsFor('live');
    return {
      mode: activeMode(),
      demoConfigured: demoC.configured,
      demoKeyHint: maskKey(demoC.apiKey),
      liveConfigured: liveC.configured,
      liveKeyHint: maskKey(liveC.apiKey),
    };
  }

  // ---------- Low-level HTTPS ke Binance (via DoH IP + SNI) ----------

  async function rawHttpsJson({ mode, method, reqPath, headers = {}, timeoutMs = 12000 }) {
    const m = normalizeMode(mode);
    const host = HOSTS[m].rest;
    if (httpRequestImpl) {
      return httpRequestImpl({ mode: m, host, method, path: reqPath, headers });
    }
    const ip = await resolveHost(host);
    return new Promise((resolve, reject) => {
      const req = https.request({
        host: ip,
        port: 443,
        path: reqPath,
        method,
        servername: host,
        timeout: timeoutMs,
        headers: {
          Host: host,
          'User-Agent': 'Mozilla/5.0 AnalyzerLocalGateway/1.0',
          Accept: 'application/json',
          ...headers,
        },
      }, (res) => {
        const chunks = [];
        res.on('data', (c) => chunks.push(c));
        res.on('end', () => {
          const text = Buffer.concat(chunks).toString('utf8');
          let json = null;
          try { json = text ? JSON.parse(text) : {}; } catch (e) { json = null; }
          resolve({ status: res.statusCode || 500, json, text });
        });
        res.on('error', reject);
      });
      req.on('timeout', () => {
        req.destroy(new Error('Timeout menghubungi server Binance'));
      });
      req.on('error', (err) => {
        invalidateCache(host);
        reject(err);
      });
      req.end();
    });
  }

  async function syncServerTime(mode, force = false) {
    const m = normalizeMode(mode);
    if (!force && clockSyncedAt[m] && (Date.now() - clockSyncedAt[m] < CLOCK_SYNC_TTL_MS)) {
      return clockOffset[m];
    }
    const t0 = Date.now();
    const res = await rawHttpsJson({ mode: m, method: 'GET', reqPath: '/fapi/v1/time', timeoutMs: 6000 });
    const t1 = Date.now();
    if (res.status === 200 && res.json && typeof res.json.serverTime === 'number') {
      const rttHalf = Math.round((t1 - t0) / 2);
      clockOffset[m] = res.json.serverTime - (t0 + rttHalf);
      clockSyncedAt[m] = t1;
    }
    return clockOffset[m];
  }

  async function binanceRequest({
    mode = activeMode(),
    method = 'GET',
    endpoint,
    params = {},
    signed = false,
    overrideCreds = null,
    _retriedClock = false,
  }) {
    const m = normalizeMode(mode);
    const creds = overrideCreds || credsFor(m);
    if (signed && (!creds.apiKey || !creds.apiSecret)) {
      const err = new Error(`API Key ${HOSTS[m].label} belum diatur di Pengaturan`);
      err.code = 'NO_CREDENTIALS';
      throw err;
    }

    const q = new URLSearchParams();
    for (const [k, v] of Object.entries(params)) {
      if (v !== undefined && v !== null && v !== '') q.append(k, String(v));
    }

    const headers = {};
    if (signed) {
      await syncServerTime(m, false).catch(() => {});
      q.set('recvWindow', '10000');
      q.set('timestamp', String(Date.now() + (clockOffset[m] || 0)));
      const qs = q.toString();
      const sig = crypto.createHmac('sha256', creds.apiSecret).update(qs).digest('hex');
      q.set('signature', sig);
      headers['X-MBX-APIKEY'] = creds.apiKey;
    } else if (creds.apiKey && endpoint.includes('listenKey')) {
      headers['X-MBX-APIKEY'] = creds.apiKey;
    }

    const qsFinal = q.toString();
    const reqPath = qsFinal ? `${endpoint}?${qsFinal}` : endpoint;
    const res = await rawHttpsJson({ mode: m, method, reqPath, headers });

    if (res.status >= 200 && res.status < 300) {
      return res.json ?? {};
    }

    const bCode = res.json && res.json.code !== undefined ? res.json.code : null;
    const bMsg = (res.json && res.json.msg) ? res.json.msg : (res.text || `HTTP ${res.status}`);

    // Auto-heal selisih jam PC (-1021) sekali secara transparan
    if (signed && bCode === -1021 && !_retriedClock) {
      await syncServerTime(m, true).catch(() => {});
      return binanceRequest({
        mode: m, method, endpoint, params, signed, overrideCreds, _retriedClock: true,
      });
    }

    const err = new Error(friendlyBinanceError(bCode, bMsg));
    err.httpStatus = res.status;
    err.binanceCode = bCode;
    err.binanceMsg = bMsg;
    throw err;
  }

  // ---------- Metadata Simbol & Leverage Maksimum ----------

  async function ensureExchangeInfo(mode = activeMode()) {
    const m = normalizeMode(mode);
    const cache = exchangeCache[m];
    if (cache.symbols.size > 0 && Date.now() - cache.at < EXCHANGE_INFO_TTL_MS) {
      return cache.symbols;
    }
    if (cache.inFlight) return cache.inFlight;
    cache.inFlight = (async () => {
      try {
        const data = await binanceRequest({ mode: m, method: 'GET', endpoint: '/fapi/v1/exchangeInfo' });
        if (data && Array.isArray(data.symbols)) {
          const map = new Map();
          for (const s of data.symbols) {
            if (!s || !s.symbol) continue;
            const pf = (s.filters || []).find((f) => f.filterType === 'PRICE_FILTER') || {};
            const lf = (s.filters || []).find((f) => f.filterType === 'LOT_SIZE') || {};
            const mf = (s.filters || []).find((f) => f.filterType === 'MARKET_LOT_SIZE') || {};
            const nf = (s.filters || []).find((f) => f.filterType === 'MIN_NOTIONAL') || {};
            map.set(s.symbol, {
              symbol: s.symbol,
              tickSize: pf.tickSize || '0.01',
              stepSize: lf.stepSize || '0.001',
              minQty: parseFloat(lf.minQty || '0.001') || 0.001,
              maxQty: parseFloat(lf.maxQty || '1000000') || 1000000,
              marketStepSize: mf.stepSize || lf.stepSize || '0.001',
              marketMinQty: parseFloat(mf.minQty || lf.minQty || '0.001') || 0.001,
              minNotional: parseFloat(nf.notional || '5') || 5,
              pricePrecision: Number.isFinite(s.pricePrecision) ? s.pricePrecision : 4,
              quantityPrecision: Number.isFinite(s.quantityPrecision) ? s.quantityPrecision : 3,
            });
          }
          cache.symbols = map;
          cache.at = Date.now();
        }
      } catch (e) {
        console.warn(`[TradeEngine] Gagal memuat exchangeInfo (${m}):`, e.message);
      } finally {
        cache.inFlight = null;
      }
      return cache.symbols;
    })();
    return cache.inFlight;
  }

  async function ensureLeverageBrackets(mode = activeMode()) {
    const m = normalizeMode(mode);
    const creds = credsFor(m);
    const cache = bracketCache[m];
    if (!creds.configured) return cache.maxLev;
    if (cache.maxLev.size > 0 && Date.now() - cache.at < BRACKETS_TTL_MS) {
      return cache.maxLev;
    }
    if (cache.inFlight) return cache.inFlight;
    cache.inFlight = (async () => {
      try {
        const data = await binanceRequest({
          mode: m, method: 'GET', endpoint: '/fapi/v1/leverageBracket', signed: true,
        });
        const list = Array.isArray(data) ? data : [];
        const map = new Map();
        for (const item of list) {
          if (!item || !item.symbol || !Array.isArray(item.brackets) || !item.brackets[0]) continue;
          const maxL = parseInt(item.brackets[0].initialLeverage, 10);
          if (Number.isFinite(maxL) && maxL > 0) map.set(item.symbol, maxL);
        }
        if (map.size > 0) {
          cache.maxLev = map;
          cache.at = Date.now();
        }
      } catch (e) {
        // Non-fatal: fallback default maxLeverage 50–125
      } finally {
        cache.inFlight = null;
      }
      return cache.maxLev;
    })();
    return cache.inFlight;
  }

  async function getSymbolMeta(symbol, mode = activeMode()) {
    const m = normalizeMode(mode);
    const [symMap, maxMap] = await Promise.all([
      ensureExchangeInfo(m),
      ensureLeverageBrackets(m),
    ]);
    const base = symMap.get(symbol) || {
      symbol,
      tickSize: '0.0001',
      stepSize: '0.001',
      minQty: 0.001,
      maxQty: 1000000,
      marketStepSize: '0.001',
      marketMinQty: 0.001,
      minNotional: 5,
      pricePrecision: 4,
      quantityPrecision: 3,
    };
    const maxLeverage = maxMap.get(symbol) || (symbol === 'BTCUSDT' || symbol === 'ETHUSDT' ? 125 : 50);
    const curLev = accountStates[m].symbolLeverage[symbol] || 20;
    return { ...base, maxLeverage, leverage: Math.min(maxLeverage, curLev) };
  }

  // ---------- Normalisasi Posisi & Order ----------

  function inferDirectionFromOrder(o) {
    const ps = String(o.positionSide || '').toUpperCase();
    if (ps === 'LONG' || ps === 'SHORT') return ps;
    const type = String(o.orderType || o.type || '').toUpperCase();
    const side = String(o.side || '').toUpperCase();
    const isCloseType = type.includes('STOP') || type.includes('TAKE_PROFIT') || o.closePosition === true || o.closePosition === 'true' || o.reduceOnly === true;
    if (isCloseType) return side === 'SELL' ? 'LONG' : 'SHORT';
    return side === 'BUY' ? 'LONG' : 'SHORT';
  }

  function buildSnapshot(mode = activeMode()) {
    const m = normalizeMode(mode);
    const st = accountStates[m];
    const cfg = getPublicConfig();
    return {
      ...cfg,
      configured: credsFor(m).configured,
      connected: st.connected,
      wsConnected: st.wsConnected,
      lastSyncAt: st.lastSyncAt,
      lastError: st.lastError,
      dualSidePosition: st.dualSidePosition,
      availableBalance: st.availableBalance,
      walletBalance: st.walletBalance,
      positions: st.positions,
      openOrders: st.openOrders,
      algoOrders: st.algoOrders,
      pendingSls: pendingSls[m].map((p) => ({
        id: p.id,
        kind: 'pending_sl',
        symbol: p.symbol,
        orderId: p.orderId,
        direction: p.direction,
        positionSide: p.direction,
        entryPrice: Number(p.entryPrice),
        triggerPrice: Number(p.slPrice),
        workingType: 'MARK_PRICE',
        createdAt: p.createdAt,
      })),
      symbolLeverage: st.symbolLeverage,
    };
  }

  function broadcast(payload) {
    const openConst = WebSocket && WebSocket.OPEN ? WebSocket.OPEN : 1;
    const msg = JSON.stringify(payload);
    for (const client of wsClients) {
      if (client.readyState === openConst) {
        try { client.send(msg); } catch (e) { /* abaikan socket mati */ }
      }
    }
  }

  function broadcastState() {
    broadcast({ type: 'TRADE_STATE', state: buildSnapshot(activeMode()) });
  }

  function broadcastEvent(level, title, message) {
    const ev = { type: 'TRADE_EVENT', level, title, message, at: Date.now() };
    emittedEvents.push(ev);
    broadcast(ev);
  }

  // ---------- Sinkronisasi Penuh Akun & Rekonsiliasi SL Siaga ----------

  async function syncAccountState(mode = activeMode()) {
    const m = normalizeMode(mode);
    const creds = credsFor(m);
    const st = accountStates[m];
    st.configured = creds.configured;
    if (!creds.configured) {
      st.connected = false;
      st.positions = [];
      st.openOrders = [];
      st.algoOrders = [];
      st.availableBalance = 0;
      st.walletBalance = 0;
      if (m === activeMode()) broadcastState();
      return buildSnapshot(m);
    }

    if (syncInFlight && syncInFlight.mode === m) return syncInFlight.promise;

    const p = (async () => {
      try {
        const [balances, posRisks, openOrdersRaw, openAlgoRaw, dualRes] = await Promise.all([
          binanceRequest({ mode: m, method: 'GET', endpoint: '/fapi/v2/balance', signed: true }),
          binanceRequest({ mode: m, method: 'GET', endpoint: '/fapi/v2/positionRisk', signed: true }),
          binanceRequest({ mode: m, method: 'GET', endpoint: '/fapi/v1/openOrders', signed: true }),
          binanceRequest({ mode: m, method: 'GET', endpoint: '/fapi/v1/openAlgoOrders', signed: true }).catch(() => []),
          binanceRequest({ mode: m, method: 'GET', endpoint: '/fapi/v1/positionSide/dual', signed: true }).catch(() => null),
        ]);

        if (dualRes && typeof dualRes.dualSidePosition === 'boolean') {
          st.dualSidePosition = dualRes.dualSidePosition;
        }

        // 1. Saldo USDT
        if (Array.isArray(balances)) {
          const usdt = balances.find((b) => b && b.asset === 'USDT');
          if (usdt) {
            st.availableBalance = parseFloat(usdt.availableBalance || '0') || 0;
            st.walletBalance = parseFloat(usdt.balance || '0') || 0;
          }
        }

        // 2. Posisi aktif & peta leverage per simbol
        const positions = [];
        if (Array.isArray(posRisks)) {
          for (const pr of posRisks) {
            if (!pr || !pr.symbol) continue;
            const lev = parseInt(pr.leverage, 10);
            if (Number.isFinite(lev) && lev > 0) {
              st.symbolLeverage[pr.symbol] = lev;
            }
            if (String(pr.marginType || '').toLowerCase() === 'cross') {
              crossedConfirmed[m].add(pr.symbol);
            } else if (String(pr.marginType || '').toLowerCase() === 'isolated') {
              crossedConfirmed[m].delete(pr.symbol);
            }
            const rawAmt = parseFloat(pr.positionAmt || '0') || 0;
            if (Math.abs(rawAmt) > 0) {
              const ps = String(pr.positionSide || 'BOTH').toUpperCase();
              const direction = ps === 'LONG' ? 'LONG' : (ps === 'SHORT' ? 'SHORT' : (rawAmt > 0 ? 'LONG' : 'SHORT'));
              positions.push({
                symbol: pr.symbol,
                positionSide: ps,
                direction,
                amt: Math.abs(rawAmt),
                rawAmt,
                entryPrice: parseFloat(pr.entryPrice || '0') || 0,
                markPrice: parseFloat(pr.markPrice || '0') || 0,
                unRealizedProfit: parseFloat(pr.unRealizedProfit || '0') || 0,
                liquidationPrice: parseFloat(pr.liquidationPrice || '0') || 0,
                leverage: lev || 20,
                marginType: String(pr.marginType || 'cross').toLowerCase(),
              });
            }
          }
        }
        st.positions = positions;

        // 3. Open Orders reguler (LIMIT & legacy conditional bila ada)
        const openOrders = [];
        if (Array.isArray(openOrdersRaw)) {
          for (const o of openOrdersRaw) {
            if (!o || !o.symbol) continue;
            const type = String(o.type || '').toUpperCase();
            const isCond = type.includes('STOP') || type.includes('TAKE_PROFIT');
            const direction = inferDirectionFromOrder(o);
            openOrders.push({
              id: String(o.orderId),
              orderId: o.orderId,
              clientOrderId: o.clientOrderId || '',
              kind: isCond ? 'legacy_stop' : 'limit',
              symbol: o.symbol,
              side: o.side,
              positionSide: o.positionSide || 'BOTH',
              direction,
              type,
              price: parseFloat(o.price || '0') || 0,
              stopPrice: parseFloat(o.stopPrice || '0') || 0,
              triggerPrice: parseFloat(o.stopPrice || '0') || 0,
              qty: parseFloat(o.origQty || '0') || 0,
              executedQty: parseFloat(o.executedQty || '0') || 0,
              closePosition: o.closePosition === true || o.closePosition === 'true',
              workingType: o.workingType || 'MARK_PRICE',
            });
          }
        }
        st.openOrders = openOrders;

        // 4. Open Algo Orders (STOP_MARKET / TAKE_PROFIT_MARKET pasca migrasi Binance)
        const algoList = Array.isArray(openAlgoRaw)
          ? openAlgoRaw
          : (Array.isArray(openAlgoRaw && openAlgoRaw.orders) ? openAlgoRaw.orders : []);
        const algoOrders = [];
        for (const a of algoList) {
          if (!a || !a.symbol) continue;
          const status = String(a.algoStatus || a.status || 'NEW').toUpperCase();
          if (status !== 'NEW' && status !== 'WORKING') continue;
          const type = String(a.orderType || a.type || 'STOP_MARKET').toUpperCase();
          const direction = inferDirectionFromOrder(a);
          const trig = parseFloat(a.triggerPrice || a.stopPrice || '0') || 0;
          if (!(trig > 0)) continue;
          algoOrders.push({
            id: String(a.algoId),
            algoId: a.algoId,
            clientAlgoId: a.clientAlgoId || '',
            kind: 'algo',
            symbol: a.symbol,
            side: a.side,
            positionSide: a.positionSide || 'BOTH',
            direction,
            type,
            triggerPrice: trig,
            limitPrice: parseFloat(a.price || '0') || 0,
            qty: parseFloat(a.quantity || a.origQty || '0') || 0,
            closePosition: a.closePosition === true || a.closePosition === 'true',
            workingType: a.workingType || 'MARK_PRICE',
          });
        }
        st.algoOrders = algoOrders;

        st.connected = true;
        st.lastSyncAt = Date.now();
        st.lastError = null;

        // Rekonsiliasi antrean "SL Siaga" (jika Limit sudah kejemput atau di-cancel)
        await reconcilePendingSls(m);
      } catch (err) {
        st.lastError = err.message;
        st.connected = false;
      }

      if (m === activeMode()) broadcastState();
      return buildSnapshot(m);
    })();

    syncInFlight = { mode: m, promise: p };
    try {
      return await p;
    } finally {
      if (syncInFlight && syncInFlight.promise === p) syncInFlight = null;
    }
  }

  function scheduleSync(delayMs = 250) {
    if (debouncedSyncTimer) clearTimeout(debouncedSyncTimer);
    debouncedSyncTimer = setTimeout(() => {
      debouncedSyncTimer = null;
      syncAccountState(activeMode()).catch(() => {});
    }, delayMs);
  }

  // ---------- Eksekusi Stop-Loss & Rekonsiliasi "SL Siaga" ----------

  async function placeConditionalCloseOrder({
    mode = activeMode(),
    symbol,
    direction, // 'LONG' | 'SHORT'
    orderType = 'STOP_MARKET', // 'STOP_MARKET' | 'TAKE_PROFIT_MARKET'
    triggerPrice,
    workingType = 'MARK_PRICE',
  }) {
    const m = normalizeMode(mode);
    const meta = await getSymbolMeta(symbol, m);
    const trigStr = roundToTick(triggerPrice, meta.tickSize);
    if (!trigStr || trigStr === '0') {
      throw new Error('Harga trigger SL/TP tidak valid');
    }

    const st = accountStates[m];
    const side = direction === 'LONG' ? 'SELL' : 'BUY';
    const positionSide = st.dualSidePosition ? direction : 'BOTH';

    try {
      return await binanceRequest({
        mode: m,
        method: 'POST',
        endpoint: '/fapi/v1/algoOrder',
        signed: true,
        params: {
          algoType: 'CONDITIONAL',
          symbol,
          side,
          positionSide,
          type: orderType,
          triggerPrice: trigStr,
          closePosition: 'true',
          workingType,
        },
      });
    } catch (err) {
      // Fallback ke endpoint klasik HANYA bila server tidak mengenal /fapi/v1/algoOrder (404)
      if (err.httpStatus === 404) {
        return binanceRequest({
          mode: m,
          method: 'POST',
          endpoint: '/fapi/v1/order',
          signed: true,
          params: {
            symbol,
            side,
            positionSide,
            type: orderType,
            stopPrice: trigStr,
            closePosition: 'true',
            workingType,
          },
        });
      }
      throw err;
    }
  }

  async function firePendingSlItem(mode, item) {
    if (!item || item.firing) return;
    item.firing = true;
    const m = normalizeMode(mode);
    try {
      await placeConditionalCloseOrder({
        mode: m,
        symbol: item.symbol,
        direction: item.direction,
        orderType: 'STOP_MARKET',
        triggerPrice: item.slPrice,
        workingType: 'MARK_PRICE',
      });
      pendingSls[m] = pendingSls[m].filter((x) => x.id !== item.id);
      savePendingSls();
      broadcastEvent('success', '🛡️ SL Otomatis Aktif!', `${item.symbol} ${item.direction}: Limit kejemput → SL Mark @ ${item.slPrice} terpasang di Binance.`);
    } catch (err) {
      item.firing = false;
      // Bila posisi ternyata sudah ditutup manual (-2022), hapus saja SL siaganya
      if (err.binanceCode === -2022) {
        pendingSls[m] = pendingSls[m].filter((x) => x.id !== item.id);
        savePendingSls();
      } else if (err.binanceCode === -2021) {
        // Harga sudah jebol melewati SL! Hapus agar tidak loop spam, beri peringatan keras!
        pendingSls[m] = pendingSls[m].filter((x) => x.id !== item.id);
        savePendingSls();
        broadcastEvent('error', '⚠️ SL Terlewati Harga!', `${item.symbol} ${item.direction}: Harga Mark sudah melewati SL (${item.slPrice}). Segera cek posisi!`);
      } else {
        console.warn('[TradeEngine] Gagal menembak SL siaga, akan dicoba ulang:', err.message);
      }
    }
  }

  async function reconcilePendingSls(mode = activeMode()) {
    const m = normalizeMode(mode);
    const list = pendingSls[m];
    if (!list || list.length === 0) return;
    const st = accountStates[m];

    for (const item of list.slice()) {
      if (item.firing) continue;
      const stillOpen = st.openOrders.find((o) => String(o.orderId) === String(item.orderId));
      const hasPos = st.positions.find((p) => p.symbol === item.symbol && p.direction === item.direction && p.amt > 0);
      const hasSlAlready = st.algoOrders.some(
        (a) => a.symbol === item.symbol && a.direction === item.direction && a.type.includes('STOP')
      ) || st.openOrders.some(
        (o) => o.symbol === item.symbol && o.direction === item.direction && o.type.includes('STOP')
      );

      // Jika sudah ada posisi (termasuk partial fill!) & belum ada SL → langsung pasang SL!
      if (hasPos) {
        if (hasSlAlready) {
          pendingSls[m] = pendingSls[m].filter((x) => x.id !== item.id);
          savePendingSls();
        } else {
          await firePendingSlItem(m, item);
        }
        continue;
      }

      // Jika masih antre di openOrders dan posisi masih 0 → tetap siaga
      if (stillOpen) continue;

      // Tidak ada di openOrders & posisi 0 → cek status order ke Binance (apakah CANCELED / EXPIRED)
      try {
        const ord = await binanceRequest({
          mode: m,
          method: 'GET',
          endpoint: '/fapi/v1/order',
          signed: true,
          params: { symbol: item.symbol, orderId: item.orderId },
        });
        const status = String(ord.status || '').toUpperCase();
        const execQty = parseFloat(ord.executedQty || '0') || 0;
        if (status === 'CANCELED' || status === 'EXPIRED' || status === 'REJECTED') {
          if (execQty <= 0) {
            pendingSls[m] = pendingSls[m].filter((x) => x.id !== item.id);
            savePendingSls();
          }
        } else if (status === 'FILLED' && execQty <= 0) {
          pendingSls[m] = pendingSls[m].filter((x) => x.id !== item.id);
          savePendingSls();
        }
      } catch (e) {
        // Jaringan sementara gagal — biarkan untuk siklus berikutnya
      }
    }
  }

  // ---------- User Data Stream WebSocket (Real-time 2 Arah PC ↔ HP) ----------

  function stopUserStream() {
    userStream.gen += 1;
    if (userStream.keepaliveTimer) { clearInterval(userStream.keepaliveTimer); userStream.keepaliveTimer = null; }
    if (userStream.reconnectTimer) { clearTimeout(userStream.reconnectTimer); userStream.reconnectTimer = null; }
    if (userStream.ws) {
      try { userStream.ws.close(); } catch (e) {}
      userStream.ws = null;
    }
    if (userStream.mode && accountStates[userStream.mode]) {
      accountStates[userStream.mode].wsConnected = false;
    }
    userStream.listenKey = null;
    userStream.mode = null;
  }

  function handleUserStreamMessage(mode, raw) {
    let ev = null;
    try { ev = JSON.parse(String(raw)); } catch (e) { return; }
    if (!ev || !ev.e) return;

    if (ev.e === 'ORDER_TRADE_UPDATE' && ev.o) {
      const o = ev.o;
      const orderId = String(o.i);
      const status = String(o.X || '').toUpperCase();
      const execQty = parseFloat(o.z || '0') || 0;

      // Cek apakah ini Limit Entry yang punya SL Siaga!
      const armed = pendingSls[mode].find(
        (p) => String(p.orderId) === orderId || (p.clientOrderId && p.clientOrderId === o.c)
      );
      if (armed && !armed.firing) {
        if (execQty > 0 && (status === 'FILLED' || status === 'PARTIALLY_FILLED')) {
          firePendingSlItem(mode, armed).then(() => scheduleSync(150));
          return;
        }
        if ((status === 'CANCELED' || status === 'EXPIRED' || status === 'REJECTED') && execQty <= 0) {
          pendingSls[mode] = pendingSls[mode].filter((x) => x.id !== armed.id);
          savePendingSls();
          broadcastState();
        }
      }
      scheduleSync(180);
      return;
    }

    if (ev.e === 'ACCOUNT_UPDATE' || ev.e === 'ALGO_UPDATE' || ev.e === 'STRATEGY_UPDATE' || ev.e === 'CONDITIONAL_ORDER_TRIGGER_REJECT') {
      if (ev.e === 'CONDITIONAL_ORDER_TRIGGER_REJECT') {
        broadcastEvent('error', '⚠️ Trigger SL/TP Ditolak Binance', 'Order kondisional gagal terpicu di server Binance — cek posisi segera.');
      }
      scheduleSync(180);
      return;
    }

    if (ev.e === 'listenKeyExpired') {
      startUserStream(mode);
    }
  }

  async function startUserStream(mode = activeMode()) {
    const m = normalizeMode(mode);
    stopUserStream();
    if (!enableBackgroundLoops) return;
    const creds = credsFor(m);
    if (!creds.configured) return;

    const myGen = ++userStream.gen;
    userStream.mode = m;

    try {
      const res = await binanceRequest({ mode: m, method: 'POST', endpoint: '/fapi/v1/listenKey' });
      if (myGen !== userStream.gen) return;
      const listenKey = res && res.listenKey;
      if (!listenKey) throw new Error('listenKey kosong');
      userStream.listenKey = listenKey;

      const wsHost = HOSTS[m].ws;
      const ip = await resolveHost(wsHost);
      if (myGen !== userStream.gen) return;

      const wsUrl = `wss://${wsHost}/ws/${listenKey}`;
      const ws = new WebSocket(wsUrl, {
        handshakeTimeout: 10000,
        createConnection: () => tls.connect({ host: ip, port: 443, servername: wsHost }),
      });
      userStream.ws = ws;

      ws.on('open', () => {
        if (myGen !== userStream.gen) { try { ws.close(); } catch (e) {} return; }
        accountStates[m].wsConnected = true;
        broadcastState();
      });

      ws.on('message', (data) => {
        if (myGen !== userStream.gen) return;
        handleUserStreamMessage(m, data);
      });

      const scheduleReconnect = () => {
        if (myGen !== userStream.gen) return;
        accountStates[m].wsConnected = false;
        broadcastState();
        userStream.reconnectTimer = setTimeout(() => {
          if (myGen === userStream.gen && activeMode() === m) startUserStream(m);
        }, 4000);
      };

      ws.on('error', (err) => {
        invalidateCache(wsHost);
        console.warn(`[TradeEngine WS ${HOSTS[m].label}]`, err.message);
      });
      ws.on('close', scheduleReconnect);

      userStream.keepaliveTimer = setInterval(() => {
        if (myGen !== userStream.gen) return;
        binanceRequest({ mode: m, method: 'PUT', endpoint: '/fapi/v1/listenKey' }).catch(() => {});
      }, LISTEN_KEY_KEEPALIVE_MS);
    } catch (err) {
      if (myGen !== userStream.gen) return;
      console.warn(`[TradeEngine] Gagal membuka User Data Stream (${HOSTS[m].label}):`, err.message);
      userStream.reconnectTimer = setTimeout(() => {
        if (myGen === userStream.gen && activeMode() === m) startUserStream(m);
      }, 6000);
    }
  }

  function ensurePollLoop() {
    if (!enableBackgroundLoops || pollTimer) return;
    pollTimer = setInterval(() => {
      const m = activeMode();
      if (!credsFor(m).configured) return;
      // Sync ringan saat ada tab browser aktif ATAU ada SL Siaga yang sedang menjaga Limit Order
      if (wsClients.size > 0 || pendingSls[m].length > 0) {
        syncAccountState(m).catch(() => {});
      }
    }, 8000);
    if (pollTimer.unref) pollTimer.unref();
  }

  // ---------- Persiapan Hedge Mode & Cross Margin ----------

  async function prepareSymbolAccount(mode, symbol) {
    const m = normalizeMode(mode);
    const st = accountStates[m];

    // 1. Jika akun (mis. akun Demo baru) masih One-Way Mode, coba aktifkan Hedge Mode otomatis
    if (!st.dualSidePosition) {
      try {
        await binanceRequest({
          mode: m,
          method: 'POST',
          endpoint: '/fapi/v1/positionSide/dual',
          signed: true,
          params: { dualSidePosition: 'true' },
        });
        st.dualSidePosition = true;
      } catch (err) {
        // -4059 = "No need to change position side" (sudah Hedge Mode!)
        if (err.binanceCode === -4059) {
          st.dualSidePosition = true;
        }
        // Jika gagal karena ada posisi terbuka (-4068), st.dualSidePosition tetap false dan order fallback ke BOTH
      }
    }

    // 2. Pastikan selalu CROSSED margin sesuai preferensi user
    if (!crossedConfirmed[m].has(symbol)) {
      try {
        await binanceRequest({
          mode: m,
          method: 'POST',
          endpoint: '/fapi/v1/marginType',
          signed: true,
          params: { symbol, marginType: 'CROSSED' },
        });
        crossedConfirmed[m].add(symbol);
      } catch (err) {
        // -4046 = "No need to change margin type" (memang sudah Cross!)
        if (err.binanceCode === -4046) {
          crossedConfirmed[m].add(symbol);
        }
      }
    }
  }

  // ---------- High-level Actions (dipanggil HTTP Endpoint) ----------

  async function updateConfig(body = {}) {
    let modeChanged = false;
    let credsChanged = false;

    if (body.targetMode === 'demo' || body.targetMode === 'live') {
      const tm = body.targetMode;
      if (body.clear === true) {
        secrets[tm] = { apiKey: '', apiSecret: '' };
        accountStates[tm] = makeEmptyAccountState(tm);
        credsChanged = true;
      } else {
        if (typeof body.apiKey === 'string' && body.apiKey.trim()) {
          secrets[tm].apiKey = body.apiKey.trim();
          credsChanged = true;
        }
        if (typeof body.apiSecret === 'string' && body.apiSecret.trim()) {
          secrets[tm].apiSecret = body.apiSecret.trim();
          credsChanged = true;
        }
      }
    }

    if (body.mode === 'demo' || body.mode === 'live') {
      if (secrets.mode !== body.mode) {
        secrets.mode = body.mode;
        modeChanged = true;
      }
    }

    saveSecrets(secrets);

    const curMode = activeMode();
    if (modeChanged || credsChanged) {
      bracketCache[curMode].at = 0;
      await syncAccountState(curMode);
      if (enableBackgroundLoops) startUserStream(curMode);
    }
    return buildSnapshot(curMode);
  }

  async function testConnection(body = {}) {
    const m = normalizeMode(body.mode || activeMode());
    const saved = credsFor(m);
    const apiKey = (typeof body.apiKey === 'string' && body.apiKey.trim()) ? body.apiKey.trim() : saved.apiKey;
    const apiSecret = (typeof body.apiSecret === 'string' && body.apiSecret.trim()) ? body.apiSecret.trim() : saved.apiSecret;
    if (!apiKey || !apiSecret) {
      throw new Error(`Masukkan API Key & Secret Key untuk mode ${HOSTS[m].label} terlebih dahulu`);
    }

    const overrideCreds = { apiKey, apiSecret, configured: true };
    const [balances, dualRes] = await Promise.all([
      binanceRequest({ mode: m, method: 'GET', endpoint: '/fapi/v2/balance', signed: true, overrideCreds }),
      binanceRequest({ mode: m, method: 'GET', endpoint: '/fapi/v1/positionSide/dual', signed: true, overrideCreds }).catch(() => ({ dualSidePosition: true })),
    ]);

    const usdt = Array.isArray(balances) ? balances.find((b) => b && b.asset === 'USDT') : null;
    return {
      ok: true,
      mode: m,
      label: HOSTS[m].label,
      availableBalance: usdt ? (parseFloat(usdt.availableBalance || '0') || 0) : 0,
      walletBalance: usdt ? (parseFloat(usdt.balance || '0') || 0) : 0,
      dualSidePosition: !!(dualRes && dualRes.dualSidePosition),
    };
  }

  async function setSymbolLeverage({ symbol, leverage }) {
    if (!symbol || !/^[A-Z0-9]{2,20}$/.test(symbol)) throw new Error('Simbol tidak valid');
    const lev = Math.max(1, Math.min(150, parseInt(leverage, 10) || 20));
    const m = activeMode();
    await prepareSymbolAccount(m, symbol);
    const res = await binanceRequest({
      mode: m,
      method: 'POST',
      endpoint: '/fapi/v1/leverage',
      signed: true,
      params: { symbol, leverage: lev },
    });
    const applied = parseInt(res.leverage, 10) || lev;
    accountStates[m].symbolLeverage[symbol] = applied;
    broadcastState();
    return { ok: true, symbol, leverage: applied, maxNotionalValue: res.maxNotionalValue || null };
  }

  async function placeSetupOrder(body = {}) {
    const m = activeMode();
    const symbol = String(body.symbol || '').trim().toUpperCase();
    if (!/^[A-Z0-9]{2,20}$/.test(symbol)) throw new Error('Simbol tidak valid');

    const direction = String(body.direction || '').toUpperCase();
    if (direction !== 'LONG' && direction !== 'SHORT') {
      throw new Error('Arah order harus LONG atau SHORT');
    }

    const orderType = String(body.orderType || '').toUpperCase();
    if (orderType !== 'LIMIT' && orderType !== 'MARKET') {
      throw new Error('Tipe order harus LIMIT atau MARKET');
    }

    const rawEntry = Number(body.entryPrice);
    const rawSl = Number(body.slPrice);
    const hasSl = Number.isFinite(rawSl) && rawSl > 0;
    const rawQty = Number(body.quantity);
    if (body.slPrice !== undefined && body.slPrice !== null && body.slPrice !== '' && Number(body.slPrice) !== 0 && !hasSl) {
      throw new Error('Harga Stop Loss (SL) tidak valid');
    }
    if (orderType === 'LIMIT' && (!Number.isFinite(rawEntry) || rawEntry <= 0)) {
      throw new Error('Harga Entry Limit tidak valid');
    }
    if (!Number.isFinite(rawQty) || rawQty <= 0) {
      throw new Error('Ukuran order (quantity) tidak mencukupi batas minimal koin ini');
    }

    // Validasi logika arah Entry vs SL (hanya bila SL disertakan)
    if (hasSl && orderType === 'LIMIT') {
      if (direction === 'LONG' && !(rawSl < rawEntry)) {
        throw new Error('Untuk OPEN LONG, garis SL wajib berada di BAWAH garis Entry');
      }
      if (direction === 'SHORT' && !(rawSl > rawEntry)) {
        throw new Error('Untuk OPEN SHORT, garis SL wajib berada di ATAS garis Entry');
      }
    }

    await prepareSymbolAccount(m, symbol);
    if (Number.isFinite(Number(body.leverage)) && Number(body.leverage) >= 1) {
      const wantLev = Math.round(Number(body.leverage));
      if (accountStates[m].symbolLeverage[symbol] !== wantLev) {
        await binanceRequest({
          mode: m,
          method: 'POST',
          endpoint: '/fapi/v1/leverage',
          signed: true,
          params: { symbol, leverage: wantLev },
        }).then((r) => {
          accountStates[m].symbolLeverage[symbol] = parseInt(r.leverage, 10) || wantLev;
        }).catch(() => {});
      }
    }

    const meta = await getSymbolMeta(symbol, m);
    const step = orderType === 'MARKET' ? (meta.marketStepSize || meta.stepSize) : meta.stepSize;
    const qtyStr = floorToStep(rawQty, step);
    const qtyNum = parseFloat(qtyStr);
    const minQ = orderType === 'MARKET' ? meta.marketMinQty : meta.minQty;
    if (!(qtyNum >= minQ)) {
      throw new Error(`Ukuran koin (${qtyStr}) di bawah minimum Binance (${minQ} ${symbol.replace('USDT', '')})`);
    }

    const slStr = hasSl ? roundToTick(rawSl, meta.tickSize) : null;
    const entryStr = orderType === 'LIMIT' ? roundToTick(rawEntry, meta.tickSize) : null;
    const st = accountStates[m];
    const side = direction === 'LONG' ? 'BUY' : 'SELL';
    const positionSide = st.dualSidePosition ? direction : 'BOTH';

    if (orderType === 'MARKET') {
      const entryOrder = await binanceRequest({
        mode: m,
        method: 'POST',
        endpoint: '/fapi/v1/order',
        signed: true,
        params: {
          symbol,
          side,
          positionSide,
          type: 'MARKET',
          quantity: qtyStr,
        },
      });

      let slWarning = null;
      if (hasSl) {
        try {
          await placeConditionalCloseOrder({
            mode: m,
            symbol,
            direction,
            orderType: 'STOP_MARKET',
            triggerPrice: slStr,
            workingType: 'MARK_PRICE',
          });
        } catch (slErr) {
          slWarning = `Posisi ${direction} terbuka, namun SL gagal dipasang otomatis: ${slErr.message}`;
        }
      }

      await syncAccountState(m);
      return {
        ok: true,
        mode: m,
        orderType: 'MARKET',
        direction,
        symbol,
        orderId: entryOrder.orderId,
        quantity: qtyStr,
        slPrice: slStr,
        warning: slWarning,
      };
    }

    // Jalur LIMIT: pasang Limit Entry (tanpa SL, atau dgn SL bila disertakan)
    const clientOrderId = `atl_${Date.now().toString(36)}`;
    const limitOrder = await binanceRequest({
      mode: m,
      method: 'POST',
      endpoint: '/fapi/v1/order',
      signed: true,
      params: {
        symbol,
        side,
        positionSide,
        type: 'LIMIT',
        timeInForce: 'GTC',
        price: entryStr,
        quantity: qtyStr,
        newClientOrderId: clientOrderId,
      },
    });

    const status = String(limitOrder.status || 'NEW').toUpperCase();
    const execQty = parseFloat(limitOrder.executedQty || '0') || 0;
    let slAttachedImmediately = false;
    let slWarning = null;

    if (hasSl) {
      if (status === 'FILLED' || execQty > 0) {
        try {
          await placeConditionalCloseOrder({
            mode: m,
            symbol,
            direction,
            orderType: 'STOP_MARKET',
            triggerPrice: slStr,
            workingType: 'MARK_PRICE',
          });
          slAttachedImmediately = true;
        } catch (slErr) {
          slWarning = `Limit langsung kejemput, tapi SL gagal dipasang: ${slErr.message}`;
        }
      } else {
        // Simpan ke antrean SL Siaga
        const pendingItem = {
          id: `psl_${Date.now().toString(36)}_${Math.random().toString(36).slice(2, 6)}`,
          symbol,
          orderId: limitOrder.orderId,
          clientOrderId: limitOrder.clientOrderId || clientOrderId,
          direction,
          entryPrice: parseFloat(entryStr),
          slPrice: parseFloat(slStr),
          quantity: qtyNum,
          createdAt: Date.now(),
          firing: false,
        };
        pendingSls[m].push(pendingItem);
        savePendingSls();
      }
    }

    await syncAccountState(m);
    return {
      ok: true,
      mode: m,
      orderType: 'LIMIT',
      direction,
      symbol,
      orderId: limitOrder.orderId,
      entryPrice: entryStr,
      quantity: qtyStr,
      slPrice: slStr,
      slArmed: hasSl ? (!slAttachedImmediately && !slWarning) : false,
      slAttachedImmediately,
      warning: slWarning,
    };
  }

  async function modifyLiveItem(body = {}) {
    const m = activeMode();
    const kind = String(body.kind || '');
    const symbol = String(body.symbol || '').trim().toUpperCase();
    const id = String(body.id || '');
    const rawNewPrice = Number(body.newPrice);
    if (!symbol || !id || !Number.isFinite(rawNewPrice) || rawNewPrice <= 0) {
      throw new Error('Parameter ubah harga tidak lengkap');
    }

    const meta = await getSymbolMeta(symbol, m);
    const priceStr = roundToTick(rawNewPrice, meta.tickSize);
    const priceNum = parseFloat(priceStr);

    if (kind === 'pending_sl') {
      const target = pendingSls[m].find((p) => p.id === id);
      if (!target) throw new Error('SL Siaga sudah tidak aktif');
      if (target.direction === 'LONG' && !(priceNum < target.entryPrice)) {
        throw new Error('SL Siaga LONG harus tetap di bawah harga Entry Limit');
      }
      if (target.direction === 'SHORT' && !(priceNum > target.entryPrice)) {
        throw new Error('SL Siaga SHORT harus tetap di atas harga Entry Limit');
      }
      target.slPrice = priceNum;
      savePendingSls();
      broadcastState();
      return { ok: true, kind, id, newPrice: priceStr };
    }

    const st = accountStates[m];

    if (kind === 'limit') {
      const ord = st.openOrders.find((o) => String(o.orderId) === id && o.symbol === symbol);
      if (!ord) throw new Error('Limit Order sudah tidak ditemukan (mungkin sudah kejemput/batal)');
      const linkedSl = pendingSls[m].find((p) => String(p.orderId) === id);
      if (linkedSl) {
        if (linkedSl.direction === 'LONG' && !(linkedSl.slPrice < priceNum)) {
          throw new Error('Harga Limit LONG baru tidak boleh melewati garis SL Siaga di bawahnya');
        }
        if (linkedSl.direction === 'SHORT' && !(linkedSl.slPrice > priceNum)) {
          throw new Error('Harga Limit SHORT baru tidak boleh melewati garis SL Siaga di atasnya');
        }
      }
      const qtyStr = floorToStep(ord.qty, meta.stepSize);
      try {
        await binanceRequest({
          mode: m,
          method: 'PUT',
          endpoint: '/fapi/v1/order',
          signed: true,
          params: {
            symbol,
            orderId: ord.orderId,
            side: ord.side,
            quantity: qtyStr,
            price: priceStr,
          },
        });
        if (linkedSl) {
          linkedSl.entryPrice = priceNum;
          savePendingSls();
        }
      } catch (putErr) {
        // Fallback cancel + re-create jika PUT tidak didukung untuk order tsb
        await binanceRequest({
          mode: m,
          method: 'DELETE',
          endpoint: '/fapi/v1/order',
          signed: true,
          params: { symbol, orderId: ord.orderId },
        });
        const recreated = await binanceRequest({
          mode: m,
          method: 'POST',
          endpoint: '/fapi/v1/order',
          signed: true,
          params: {
            symbol,
            side: ord.side,
            positionSide: ord.positionSide,
            type: 'LIMIT',
            timeInForce: 'GTC',
            price: priceStr,
            quantity: qtyStr,
          },
        });
        if (linkedSl) {
          linkedSl.orderId = recreated.orderId;
          linkedSl.clientOrderId = recreated.clientOrderId || '';
          linkedSl.entryPrice = priceNum;
          savePendingSls();
        }
      }
      await syncAccountState(m);
      return { ok: true, kind, id, newPrice: priceStr };
    }

    if (kind === 'algo') {
      const algo = st.algoOrders.find((a) => String(a.algoId) === id && a.symbol === symbol);
      if (!algo) throw new Error('Order SL/TP sudah tidak aktif');
      await binanceRequest({
        mode: m,
        method: 'DELETE',
        endpoint: '/fapi/v1/algoOrder',
        signed: true,
        params: { symbol, algoId: algo.algoId },
      });
      const replaceParams = {
        algoType: 'CONDITIONAL',
        symbol,
        side: algo.side,
        positionSide: algo.positionSide,
        type: algo.type,
        triggerPrice: priceStr,
        workingType: algo.workingType || 'MARK_PRICE',
      };
      if (algo.closePosition || !(algo.qty > 0)) {
        replaceParams.closePosition = 'true';
      } else {
        replaceParams.quantity = floorToStep(algo.qty, meta.stepSize);
      }
      if ((algo.type === 'STOP' || algo.type === 'TAKE_PROFIT') && algo.limitPrice > 0) {
        replaceParams.price = priceStr;
      }
      await binanceRequest({
        mode: m,
        method: 'POST',
        endpoint: '/fapi/v1/algoOrder',
        signed: true,
        params: replaceParams,
      });
      await syncAccountState(m);
      return { ok: true, kind, id, newPrice: priceStr };
    }

    if (kind === 'legacy_stop') {
      const ord = st.openOrders.find((o) => String(o.orderId) === id && o.symbol === symbol);
      if (!ord) throw new Error('Order SL/TP sudah tidak aktif');
      await binanceRequest({
        mode: m,
        method: 'DELETE',
        endpoint: '/fapi/v1/order',
        signed: true,
        params: { symbol, orderId: ord.orderId },
      });
      await placeConditionalCloseOrder({
        mode: m,
        symbol,
        direction: ord.direction,
        orderType: ord.type.includes('TAKE_PROFIT') ? 'TAKE_PROFIT_MARKET' : 'STOP_MARKET',
        triggerPrice: priceStr,
        workingType: ord.workingType || 'MARK_PRICE',
      });
      await syncAccountState(m);
      return { ok: true, kind, id, newPrice: priceStr };
    }

    throw new Error(`Jenis order tidak dikenali: ${kind}`);
  }

  async function cancelLiveItem(body = {}) {
    const m = activeMode();
    const kind = String(body.kind || '');
    const symbol = String(body.symbol || '').trim().toUpperCase();
    const id = String(body.id || '');
    if (!id) throw new Error('ID order tidak valid');

    if (kind === 'pending_sl') {
      pendingSls[m] = pendingSls[m].filter((p) => p.id !== id);
      savePendingSls();
      broadcastState();
      return { ok: true, kind, id };
    }

    if (!symbol) throw new Error('Simbol wajib diisi');

    if (kind === 'algo') {
      await binanceRequest({
        mode: m,
        method: 'DELETE',
        endpoint: '/fapi/v1/algoOrder',
        signed: true,
        params: { symbol, algoId: id },
      });
      await syncAccountState(m);
      return { ok: true, kind, id };
    }

    if (kind === 'limit' || kind === 'legacy_stop') {
      await binanceRequest({
        mode: m,
        method: 'DELETE',
        endpoint: '/fapi/v1/order',
        signed: true,
        params: { symbol, orderId: id },
      });
      // Bila Limit Entry dibatalkan, hapus juga SL Siaga pasangannya agar bersih
      const before = pendingSls[m].length;
      pendingSls[m] = pendingSls[m].filter((p) => String(p.orderId) !== id);
      if (pendingSls[m].length !== before) savePendingSls();
      await syncAccountState(m);
      return { ok: true, kind, id };
    }

    throw new Error(`Jenis order tidak dikenali: ${kind}`);
  }

  async function closePositionMarket(body = {}) {
    const m = activeMode();
    const symbol = String(body.symbol || '').trim().toUpperCase();
    const direction = String(body.direction || body.positionSide || '').toUpperCase();
    if (!symbol || (direction !== 'LONG' && direction !== 'SHORT')) {
      throw new Error('Simbol & arah posisi (LONG/SHORT) wajib diisi');
    }

    // Pastikan ukuran posisi segar sebelum menembak Market Close
    await syncAccountState(m);
    const st = accountStates[m];
    const pos = st.positions.find((p) => p.symbol === symbol && p.direction === direction && p.amt > 0);
    if (!pos) {
      throw new Error(`Posisi ${symbol} ${direction} sudah tertutup`);
    }

    const meta = await getSymbolMeta(symbol, m);
    const qtyStr = floorToStep(pos.amt, meta.marketStepSize || meta.stepSize);
    const side = direction === 'LONG' ? 'SELL' : 'BUY';
    const closeParams = {
      symbol,
      side,
      positionSide: st.dualSidePosition ? direction : 'BOTH',
      type: 'MARKET',
      quantity: qtyStr,
    };
    if (!st.dualSidePosition) closeParams.reduceOnly = 'true';

    await binanceRequest({
      mode: m,
      method: 'POST',
      endpoint: '/fapi/v1/order',
      signed: true,
      params: closeParams,
    });

    // Bersihkan order SL/TP algo yang tersisa untuk sisi posisi yang baru ditutup
    const staleAlgos = st.algoOrders.filter((a) => a.symbol === symbol && a.direction === direction && a.closePosition);
    await Promise.allSettled(staleAlgos.map((a) => binanceRequest({
      mode: m,
      method: 'DELETE',
      endpoint: '/fapi/v1/algoOrder',
      signed: true,
      params: { symbol, algoId: a.algoId },
    })));

    await syncAccountState(m);
    return { ok: true, symbol, direction, closedQty: qtyStr };
  }

  // ---------- HTTP Router (/api/trade/*) & WS Client Handler (/trade-stream) ----------

  function readJsonBody(req, maxBytes = 32768) {
    // Mendukung req.body yang sudah diparse otomatis oleh runtime serverless (mis. Vercel)
    if (req.body && typeof req.body === 'object' && !Buffer.isBuffer(req.body)) {
      return Promise.resolve(req.body);
    }
    if (typeof req.body === 'string') {
      try { return Promise.resolve(req.body.trim() ? JSON.parse(req.body) : {}); } catch (e) {
        return Promise.reject(new Error('Body bukan JSON yang valid'));
      }
    }
    return new Promise((resolve, reject) => {
      const chunks = [];
      let total = 0;
      req.on('data', (c) => {
        total += c.length;
        if (total > maxBytes) {
          req.destroy();
          reject(new Error('Payload terlalu besar'));
          return;
        }
        chunks.push(c);
      });
      req.on('end', () => {
        const raw = Buffer.concat(chunks).toString('utf8').trim();
        if (!raw) { resolve({}); return; }
        try {
          resolve(JSON.parse(raw));
        } catch (e) {
          reject(new Error('Body bukan JSON yang valid'));
        }
      });
      req.on('error', reject);
    });
  }

  function sendJson(res, status, obj) {
    if (res.headersSent || res.writableEnded) return;
    const payload = (!persistToDisk && obj && obj.ok)
      ? {
          ...obj,
          state: obj.state || buildSnapshot(activeMode()),
          rawPendingSls: exportPendingSls(),
          events: emittedEvents.slice(),
        }
      : obj;
    res.writeHead(status, {
      'Content-Type': 'application/json',
      'Cache-Control': 'no-store',
    });
    res.end(JSON.stringify(payload));
  }

  async function handleHttp(req, res, u) {
    // Anti-CSRF untuk semua mutasi POST: wajib menyertakan header kustom X-Analyzer-Trade: 1
    // (memaksa CORS preflight di semua browser modern sehingga situs luar ditolak originAllowed).
    if (req.method === 'POST') {
      if (req.headers['x-analyzer-trade'] !== '1') {
        sendJson(res, 403, { ok: false, error: 'Header keamanan X-Analyzer-Trade wajib disertakan' });
        return;
      }
    } else if (req.method !== 'GET') {
      sendJson(res, 405, { ok: false, error: 'Method tidak diizinkan' });
      return;
    }

    try {
      const route = u.pathname.slice('/api/trade'.length) || '/';

      if (req.method === 'GET' && route === '/config') {
        sendJson(res, 200, { ok: true, ...getPublicConfig() });
        return;
      }

      if (req.method === 'GET' && route === '/state') {
        const sym = (u.searchParams.get('symbol') || '').trim().toUpperCase();
        const force = u.searchParams.get('refresh') === '1';
        const m = activeMode();
        if (force || (credsFor(m).configured && !accountStates[m].lastSyncAt)) {
          await syncAccountState(m);
        }
        const state = buildSnapshot(m);
        const symbolMeta = sym ? await getSymbolMeta(sym, m) : null;
        sendJson(res, 200, { ok: true, state, symbolMeta });
        return;
      }

      if (req.method === 'GET' && route === '/symbol-meta') {
        const sym = (u.searchParams.get('symbol') || '').trim().toUpperCase();
        if (!sym) { sendJson(res, 400, { ok: false, error: 'Parameter symbol wajib diisi' }); return; }
        const meta = await getSymbolMeta(sym, activeMode());
        sendJson(res, 200, { ok: true, symbolMeta: meta });
        return;
      }

      if (req.method === 'POST') {
        const body = await readJsonBody(req);

        if (route === '/config') {
          const state = await updateConfig(body);
          sendJson(res, 200, { ok: true, state });
          return;
        }
        if (route === '/test') {
          const result = await testConnection(body);
          sendJson(res, 200, result);
          return;
        }
        if (route === '/leverage') {
          const result = await setSymbolLeverage(body);
          sendJson(res, 200, result);
          return;
        }
        if (route === '/order') {
          const result = await placeSetupOrder(body);
          sendJson(res, 200, result);
          return;
        }
        if (route === '/modify') {
          const result = await modifyLiveItem(body);
          sendJson(res, 200, result);
          return;
        }
        if (route === '/cancel') {
          const result = await cancelLiveItem(body);
          sendJson(res, 200, result);
          return;
        }
        if (route === '/close-position') {
          const result = await closePositionMarket(body);
          sendJson(res, 200, result);
          return;
        }
        if (route === '/listen-key') {
          const m = activeMode();
          if (!credsFor(m).configured) {
            sendJson(res, 401, { ok: false, code: 'NO_CREDENTIALS', error: 'API Key belum diatur' });
            return;
          }
          const method = body && body.keepalive ? 'PUT' : 'POST';
          const lk = await binanceRequest({ mode: m, method, endpoint: '/fapi/v1/listenKey' });
          sendJson(res, 200, {
            ok: true,
            mode: m,
            listenKey: (lk && lk.listenKey) || null,
            wsHost: HOSTS[m].ws,
          });
          return;
        }
      }

      sendJson(res, 404, { ok: false, error: 'Endpoint trading tidak ditemukan' });
    } catch (err) {
      const status = err.code === 'NO_CREDENTIALS' ? 401 : 400;
      sendJson(res, status, {
        ok: false,
        error: err.message || 'Operasi trading gagal',
        code: err.binanceCode || err.code || null,
      });
    }
  }

  function attachWsClient(client) {
    wsClients.add(client);
    ensurePollLoop();

    // Kirim state terkini seketika saat tab tersambung
    try {
      client.send(JSON.stringify({ type: 'TRADE_STATE', state: buildSnapshot(activeMode()) }));
    } catch (e) {}

    const m = activeMode();
    if (credsFor(m).configured) {
      if (!userStream.ws || userStream.mode !== m) startUserStream(m);
      syncAccountState(m).catch(() => {});
    }

    let missedPings = 0;
    client.on('pong', () => { missedPings = 0; });
    const pingTimer = setInterval(() => {
      if (missedPings >= 2) {
        clearInterval(pingTimer);
        wsClients.delete(client);
        try { client.close(); } catch (e) {}
        return;
      }
      try { client.ping(); missedPings++; } catch (e) {
        clearInterval(pingTimer);
        wsClients.delete(client);
      }
    }, 30000);

    const cleanup = () => {
      clearInterval(pingTimer);
      wsClients.delete(client);
    };
    client.on('close', cleanup);
    client.on('error', cleanup);
  }

  function init() {
    ensurePollLoop();
    const m = activeMode();
    if (credsFor(m).configured) {
      syncAccountState(m).catch(() => {});
      startUserStream(m);
    }
  }

  function shutdown() {
    stopUserStream();
    if (pollTimer) { clearInterval(pollTimer); pollTimer = null; }
    if (debouncedSyncTimer) { clearTimeout(debouncedSyncTimer); debouncedSyncTimer = null; }
    for (const c of wsClients) { try { c.close(); } catch (e) {} }
    wsClients.clear();
  }

  return {
    init,
    shutdown,
    handleHttp,
    attachWsClient,
    // Ekspos untuk pengujian unit/integrasi
    getPublicConfig,
    updateConfig,
    testConnection,
    syncAccountState,
    getSymbolMeta,
    setSymbolLeverage,
    placeSetupOrder,
    modifyLiveItem,
    cancelLiveItem,
    closePositionMarket,
    handleUserStreamMessage,
    buildSnapshot,
  };
}

module.exports = {
  createTradeEngine,
  floorToStep,
  roundToTick,
  parseStepSpec,
  HOSTS,
};

return module.exports;
})();

// Cache publik non-sensitif (exchangeInfo tickSize/stepSize & selisih jam server Binance)
// aman dipakai lintas request hangat agar eksekusi order di HP secepat kilat (~25ms).
const SHARED_CACHES = {
    clockOffset: { demo: 0, live: 0 },
    clockSyncedAt: { demo: 0, live: 0 },
    exchangeCache: {
        demo: { at: 0, symbols: new Map(), inFlight: null },
        live: { at: 0, symbols: new Map(), inFlight: null },
    },
};

function timingSafePinMatch(expected, actual) {
    if (!expected || typeof actual !== 'string') return false;
    const a = Buffer.from(String(expected).trim(), 'utf8');
    const b = Buffer.from(actual.trim(), 'utf8');
    if (a.length === 0 || a.length !== b.length) return false;
    return crypto.timingSafeEqual(a, b);
}

function isOriginAllowed(req) {
    const origin = req.headers.origin;
    if (!origin) return true;
    try {
        const originHost = new URL(origin).host.toLowerCase();
        const targetHost = String(req.headers['x-forwarded-host'] || req.headers.host || '').split(',')[0].trim().toLowerCase();
        if (targetHost && originHost === targetHost) return true;
        const hn = new URL(origin).hostname.toLowerCase();
        return hn === 'localhost' || hn === '127.0.0.1' || hn === '[::1]';
    } catch (e) {
        return false;
    }
}

function decodeBase64Json(headerVal) {
    if (!headerVal || typeof headerVal !== 'string') return null;
    if (headerVal.length > 32768) return null;
    try {
        const jsonStr = Buffer.from(headerVal, 'base64').toString('utf8');
        const parsed = JSON.parse(jsonStr);
        return parsed && typeof parsed === 'object' ? parsed : null;
    } catch (e) {
        return null;
    }
}

function sendJson(res, status, obj) {
    res.statusCode = status;
    res.setHeader('Content-Type', 'application/json; charset=utf-8');
    res.setHeader('Cache-Control', 'no-store');
    res.end(JSON.stringify(obj));
}

module.exports = async function handler(req, res) {
    if (!isOriginAllowed(req)) {
        sendJson(res, 403, { ok: false, error: 'Origin tidak diizinkan' });
        return;
    }

    res.setHeader('Access-Control-Allow-Origin', req.headers.origin || '*');
    res.setHeader('Access-Control-Allow-Methods', 'GET, POST, OPTIONS');
    res.setHeader(
        'Access-Control-Allow-Headers',
        'Content-Type, X-Analyzer-Trade, X-Analyzer-Pin, X-Analyzer-Client-Creds, X-Analyzer-Pending-Sls'
    );
    if (req.method === 'OPTIONS') {
        res.statusCode = 204;
        res.end();
        return;
    }

    const host = String(req.headers['x-forwarded-host'] || req.headers.host || 'localhost');
    let u;
    try {
        u = new URL(req.url || '/api/trade', `https://${host}`);
    } catch (e) {
        sendJson(res, 400, { ok: false, error: 'URL tidak valid' });
        return;
    }

    // Normalisasi rewrite Vercel `/api/trade/:route*` -> `/api/trade?__route=...`
    const rw = u.searchParams.get('__route');
    if (rw && (u.pathname === '/api/trade' || u.pathname === '/api/trade/')) {
        const cleanRoute = String(rw).replace(/^\/+/, '');
        u.pathname = `/api/trade/${cleanRoute}`;
        u.searchParams.delete('__route');
    }

    const serverPin = String(process.env.ANALYZER_ACCESS_PIN || '').trim();
    const envDemoReady = !!(serverPin && process.env.BINANCE_DEMO_API_KEY && process.env.BINANCE_DEMO_API_SECRET);
    const envLiveReady = !!(serverPin && process.env.BINANCE_LIVE_API_KEY && process.env.BINANCE_LIVE_API_SECRET);

    // Health probe publik (tanpa membocorkan rahasia apa pun)
    if (req.method === 'GET' && u.pathname === '/api/trade/health') {
        sendJson(res, 200, {
            ok: true,
            cloud: true,
            region: process.env.VERCEL_REGION || 'cloud',
            pinRequired: !!serverPin,
            envDemoConfigured: envDemoReady,
            envLiveConfigured: envLiveReady,
        });
        return;
    }

    // Bila ANALYZER_ACCESS_PIN diatur di Vercel Env Vars, WAJIB cocok sebelum lanjut
    let pinVerified = false;
    if (serverPin) {
        const suppliedPin = String(req.headers['x-analyzer-pin'] || '');
        if (!timingSafePinMatch(serverPin, suppliedPin)) {
            sendJson(res, 401, {
                ok: false,
                code: 'PIN_REQUIRED',
                error: 'PIN Akses Cloud salah atau belum diisi. Masukkan PIN di seksi Pengaturan Trading.',
            });
            return;
        }
        pinVerified = true;
    }

    // Rakit kredensial per-request secara terisolasi (prioritas input HP -> fallback Vercel Env bila PIN valid)
    const clientCreds = decodeBase64Json(req.headers['x-analyzer-client-creds']) || {};
    const clientPendingSls = decodeBase64Json(req.headers['x-analyzer-pending-sls']) || { demo: [], live: [] };

    const pickCred = (modeKey, envKeyName, envSecName) => {
        const c = clientCreds[modeKey] || {};
        const ck = typeof c.apiKey === 'string' ? c.apiKey.trim() : '';
        const cs = typeof c.apiSecret === 'string' ? c.apiSecret.trim() : '';
        if (ck && cs) return { apiKey: ck, apiSecret: cs };
        if (pinVerified && process.env[envKeyName] && process.env[envSecName]) {
            return {
                apiKey: String(process.env[envKeyName]).trim(),
                apiSecret: String(process.env[envSecName]).trim(),
            };
        }
        return { apiKey: '', apiSecret: '' };
    };

    const initialSecrets = {
        mode: clientCreds.mode === 'live' ? 'live' : 'demo',
        demo: pickCred('demo', 'BINANCE_DEMO_API_KEY', 'BINANCE_DEMO_API_SECRET'),
        live: pickCred('live', 'BINANCE_LIVE_API_KEY', 'BINANCE_LIVE_API_SECRET'),
    };

    const engine = createTradeEngine({
        enableBackgroundLoops: false,
        persistToDisk: false,
        initialSecrets,
        initialPendingSls: clientPendingSls,
        sharedCaches: SHARED_CACHES,
        httpRequestImpl: req._mockBinanceHttp || null, // memudahkan unit test offline
    });

    await engine.handleHttp(req, res, u);
}
