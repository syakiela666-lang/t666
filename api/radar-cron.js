// api/radar-cron.js
// Vercel Serverless Function (Singapore `sin1`) — Radar Climax 24/7 Non-Stop via Pinger 1 Menit (cron-job.org)
//
// Cara Kerja Tanpa Database ($0 / Gratis Selamanya):
//   1. Dipicu tiap 1 menit oleh cron-job.org: GET https://<app>.vercel.app/api/radar-cron?key=<RADAR_CRON_SECRET>
//   2. Mengambil daftar koin ⭐ Favorit (dari query `?favs=` / env `RADAR_FAVORITES`) + 🚀 Top 25 Movers/Aktif 24h.
//   3. Mengambil 80 candle tertutup terakhir secara paralel cepat (~0.7 dtk dari Singapura `sin1`).
//   4. Mengevaluasi rumus identik 100% dengan `gateway/climaxRadar.js`:
//      - Mendukung penuh mode `hybrid` (`IMMEDIATE_WICK` pada bar terakhir + `CONFIRM_PLUS_1` dari bar -1!)
//      - Anti-spam Cooldown ganda: memori container hangat + verifikasi balik N bar histori (tahan cold-start!).
//   5. Mengirim sinyal ke Bot Telegram lengkap dengan deep-link `https://<app>.vercel.app/?symbol=...&tf=...`.

const crypto = require('node:crypto');

const { evaluateClimaxPole, checkPlusOneConfirmation, scoreSignalGrade, formatTelegramAlertHtml } = (function() {
const module = { exports: {} };
const exports = module.exports;
/**
 * ANALYZER Companion — Radar Climax 2-Arah & Notifikasi Telegram
 * --------------------------------------------------------------
 * Berjalan di proses Gateway lokal (127.0.0.1:8125) agar tetap memantau pasar
 * di latar belakang walaupun tab browser sedang fokus di 1 koin atau diminimize.
 *
 * Fitur Utama:
 *   1. Dual Watchlist Otomatis:
 *      - ⭐ Koin Favorit user (disinkronkan otomatis dari UI Dashboard & disimpan lokal)
 *      - 🚀 Auto-Scan Top Gainers / Top Losers & Koin Teraktif 24 jam Binance Futures
 *   2. Deteksi 2 Arah (TF 1m default, mendukung 1m/3m/5m/15m):
 *      - 🔻 SHORT (Exhaustion / Tiang Tinggi Pucuk → Potensi Dump)
 *      - 🟢 LONG  (Capitulation / Jarum Bantingan Bawah Ekstrem → Potensi Pantul)
 *   3. Filter 5 Lapis + 3 Veto Anti-Kegilas:
 *      - Ekspansi Range & Body (≥ N× rata-rata 20 bar & minimal % tinggi tiang)
 *      - Ledakan Volume (≥ M× rata-rata 20 bar / Z-Score volume) + Taker Buy/Sell Ratio
 *      - Lokasi Overextended pada Bollinger Bands (20, 2.5 SD)
 *      - Double Oscillator Extreme: Cyclic RSI (cRSI DomCycle 20) + StochRSI (14, 3, 3)
 *      - VETO 1: Pantulan Lantai / Jatuh dari Atap (1–3 bar sebelumnya dari ekstrem lawan)
 *      - VETO 2: Breakout/Breakdown Pertama dari Kompresi Sempit (Squeeze Ignition)
 *      - VETO 3: Cooldown per simbol & arah (anti-spam Telegram)
 *   4. Timing Hybrid:
 *      - Langsung saat candle tiang close bila ekor penolakan (wick) ≥ 25%
 *      - Bila tiang penuh tanpa ekor (< 25%), tahan 1 candle (+1) dan kirim HANYA jika
 *        candle +1 gagal lanjut / mengonfirmasi penolakan.
 *   5. Pengayaan Delta Open Interest (ΔOI) & Pengiriman Telegram tahan blokir DNS (DoH).
 */

const https = require('https');
const tls = require('tls');
const fs = require('fs');
const path = require('path');
let WebSocket = globalThis.WebSocket || null;
try {
  ({ WebSocket } = require('ws'));
} catch (e) {
  // Di Vercel Serverless (api/radar-cron.js), paket `ws` tidak diperlukan karena cron memakai REST murni
}

const REST_HOST = 'fapi.binance.com';
const WS_HOST = 'fstream.binance.com';
const TG_HOST = 'api.telegram.org';

const CONFIG_FILE = path.join(__dirname, '.radar-config.json');
const EXCLUDED_SYMBOLS = new Set(['USDCUSDT', 'BUSDUSDT', 'BTCDOMUSDT', 'BTCSTUSDT']);
const VALID_TFS = ['1m', '3m', '5m', '15m'];
const TF_SECONDS = { '1m': 60, '3m': 180, '5m': 300, '15m': 900 };

const MAX_KLINE_BUFFER = 160;
const SEED_KLINE_LIMIT = 120;
const UNIVERSE_REFRESH_MS = 3 * 60 * 1000; // Refresh Top Gainers/Aktif tiap 3 menit
const OI_SAMPLER_MS = 3 * 60 * 1000;       // Snapshot ringan OI untuk referensi ΔOI
const MAX_HISTORY_ITEMS = 30;

const DEFAULT_CONFIG = {
  enabled: false,
  botToken: '',
  chatId: '',
  dashboardUrl: 'http://localhost:5173',
  timeframes: ['1m'],
  watchFavorites: true,
  watchTopMovers: true,
  maxAutoCoins: 25,
  minQuoteVolume24h: 15000000, // $15M USDT likuiditas minimal untuk koin auto-scan
  enableShort: true,
  enableLong: true,
  timingMode: 'hybrid',        // 'hybrid' | 'immediate' | 'confirm1'
  minPolePct: 2.2,             // Minimal tinggi tiang (%) untuk TF 1m (diskalakan halus utk TF lebih besar)
  minRangeMult: 2.8,           // Tinggi tiang ≥ 2.8× rata-rata range 20 candle sebelumnya
  minVolMult: 2.8,             // Volume tiang ≥ 2.8× rata-rata volume 20 candle sebelumnya
  minRejectWickRatio: 0.25,    // Ekor penolakan minimal 25% untuk kirim langsung di mode hybrid
  cooldownMinutes: 15,         // Anti-spam per simbol + arah + TF
  favorites: [],
};

function maskToken(token) {
  if (!token || typeof token !== 'string') return '';
  const t = token.trim();
  if (t.length <= 10) return '••••';
  return `${t.slice(0, 6)}…${t.slice(-4)}`;
}

function clampNum(val, min, max, fallback) {
  const n = Number(val);
  if (!Number.isFinite(n)) return fallback;
  return Math.min(max, Math.max(min, n));
}

function sanitizeSymbolList(arr) {
  if (!Array.isArray(arr)) return [];
  const out = [];
  const seen = new Set();
  for (const raw of arr) {
    if (typeof raw !== 'string') continue;
    const s = raw.trim().toUpperCase();
    if (!/^[A-Z0-9]{2,24}USDT$/.test(s)) continue;
    if (EXCLUDED_SYMBOLS.has(s) || seen.has(s)) continue;
    seen.add(s);
    out.push(s);
  }
  return out.slice(0, 80);
}

function sanitizeTimeframes(arr) {
  if (!Array.isArray(arr)) return ['1m'];
  const out = [];
  for (const tf of arr) {
    if (VALID_TFS.includes(tf) && !out.includes(tf)) out.push(tf);
  }
  return out.length > 0 ? out : ['1m'];
}

function formatWIB(epochSec) {
  const d = new Date(epochSec * 1000 + 7 * 3600 * 1000);
  const pad = (n) => String(n).padStart(2, '0');
  return `${pad(d.getUTCHours())}:${pad(d.getUTCMinutes())} WIB`;
}

function formatSmartPrice(n) {
  const v = Number(n);
  if (!Number.isFinite(v)) return String(n);
  const abs = Math.abs(v);
  let fixed;
  if (abs >= 1000) fixed = v.toFixed(2);
  else if (abs >= 10) fixed = v.toFixed(4);
  else if (abs >= 1) fixed = v.toFixed(4);
  else if (abs >= 0.01) fixed = v.toFixed(6);
  else fixed = v.toFixed(8);
  return fixed.replace(/\.?0+$/, '') || '0';
}

function escapeHtml(s) {
  return String(s ?? '')
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;');
}

// ============================================================================
// INDIKATOR MURNI (Identik dengan src/indicators/MathUtils.js di Frontend)
// ============================================================================

/** Hitung seri BB(20, 2.5), RSI(14), StochRSI(14,3,3), dan Cyclic RSI (DomCycle 20)
 *  atas deret candle terkonfirmasi secara deterministik. */
function computeIndicatorSeries(candles, bbPeriod = 20, bbMult = 2.5, crsiDomCycle = 20) {
  const len = candles.length;
  const bb = new Array(len).fill(null);
  const srsi = new Array(len).fill(null);
  const crsi = new Array(len).fill(null);

  // 1. Bollinger Bands (20, 2.5)
  for (let i = bbPeriod - 1; i < len; i++) {
    let sum = 0;
    for (let j = i - bbPeriod + 1; j <= i; j++) sum += candles[j].close;
    const basis = sum / bbPeriod;
    let varSum = 0;
    for (let j = i - bbPeriod + 1; j <= i; j++) {
      const d = candles[j].close - basis;
      varSum += d * d;
    }
    const sd = Math.sqrt(varSum / bbPeriod);
    const upper = basis + sd * bbMult;
    const lower = basis - sd * bbMult;
    const widthPct = basis > 0 ? ((upper - lower) / basis) * 100 : 0;
    bb[i] = { basis, upper, lower, widthPct };
  }

  // 2. Wilder RSI(14) -> StochRSI(14, 3, 3)
  const rsiPeriod = 14;
  const rsiVals = new Array(len).fill(null);
  if (len > rsiPeriod) {
    let avgGain = 0;
    let avgLoss = 0;
    for (let i = 1; i <= rsiPeriod; i++) {
      const diff = candles[i].close - candles[i - 1].close;
      if (diff > 0) avgGain += diff;
      else avgLoss -= diff;
    }
    avgGain /= rsiPeriod;
    avgLoss /= rsiPeriod;
    const calcRsi = (g, l) => (g === 0 && l === 0 ? 50 : l === 0 ? 100 : 100 - 100 / (1 + g / l));
    rsiVals[rsiPeriod] = calcRsi(avgGain, avgLoss);
    for (let i = rsiPeriod + 1; i < len; i++) {
      const diff = candles[i].close - candles[i - 1].close;
      const gain = diff > 0 ? diff : 0;
      const loss = diff < 0 ? -diff : 0;
      avgGain = (avgGain * (rsiPeriod - 1) + gain) / rsiPeriod;
      avgLoss = (avgLoss * (rsiPeriod - 1) + loss) / rsiPeriod;
      rsiVals[i] = calcRsi(avgGain, avgLoss);
    }
  }

  const stochPeriod = 14;
  const rawK = new Array(len).fill(null);
  for (let i = 0; i < len; i++) {
    if (rsiVals[i] === null || i < rsiPeriod + stochPeriod - 1) continue;
    let minR = Infinity;
    let maxR = -Infinity;
    for (let j = i - stochPeriod + 1; j <= i; j++) {
      const v = rsiVals[j];
      if (v < minR) minR = v;
      if (v > maxR) maxR = v;
    }
    rawK[i] = maxR === minR ? 50 : ((rsiVals[i] - minR) / (maxR - minR)) * 100;
  }

  const smoothK = new Array(len).fill(null);
  for (let i = 2; i < len; i++) {
    if (rawK[i] !== null && rawK[i - 1] !== null && rawK[i - 2] !== null) {
      smoothK[i] = (rawK[i] + rawK[i - 1] + rawK[i - 2]) / 3;
    }
  }
  for (let i = 2; i < len; i++) {
    if (smoothK[i] !== null && smoothK[i - 1] !== null && smoothK[i - 2] !== null) {
      const d = (smoothK[i] + smoothK[i - 1] + smoothK[i - 2]) / 3;
      srsi[i] = { k: smoothK[i], d, rawK: rawK[i], rsi14: rsiVals[i] };
    }
  }

  // 3. Cyclic RSI (DomCycle = 20, identik dgn StatefulCyclicRSI di MathUtils.js)
  const cyclelen = crsiDomCycle / 2.0;
  const smaLength = Math.round(cyclelen);
  const vibration = 10;
  const leveling = 10.0;
  const phasingLag = Math.round((vibration - 1) / 2.0);
  const torque = 2.0 / (vibration + 1);
  const cyclicmemory = crsiDomCycle * 2;
  const cutCount = Math.ceil((leveling / 100.0) * cyclicmemory);

  let cAvgGain = 0;
  let cAvgLoss = 0;
  let prevCrsi = null;
  const cRsiHist = [];
  const cCrsiWindow = [];

  for (let i = 0; i < len; i++) {
    const count = i + 1;
    let curRsi = null;
    if (count === smaLength + 1) {
      let sg = 0;
      let sl = 0;
      for (let j = 1; j <= i; j++) {
        const diff = candles[j].close - candles[j - 1].close;
        if (diff > 0) sg += diff;
        else sl -= diff;
      }
      cAvgGain = sg / smaLength;
      cAvgLoss = sl / smaLength;
      curRsi = cAvgGain === 0 && cAvgLoss === 0 ? 50 : cAvgLoss === 0 ? 100 : cAvgGain === 0 ? 0 : 100 - 100 / (1 + cAvgGain / cAvgLoss);
    } else if (count > smaLength + 1) {
      const diff = candles[i].close - candles[i - 1].close;
      const gain = diff > 0 ? diff : 0;
      const loss = diff < 0 ? -diff : 0;
      cAvgGain = (gain + (cyclelen - 1) * cAvgGain) / cyclelen;
      cAvgLoss = (loss + (cyclelen - 1) * cAvgLoss) / cyclelen;
      curRsi = cAvgGain === 0 && cAvgLoss === 0 ? 50 : cAvgLoss === 0 ? 100 : cAvgGain === 0 ? 0 : 100 - 100 / (1 + cAvgGain / cAvgLoss);
    }

    if (curRsi !== null) {
      cRsiHist.push(curRsi);
      if (cRsiHist.length > phasingLag + 3) cRsiHist.shift();

      if (cRsiHist.length > phasingLag) {
        const lagged = cRsiHist[cRsiHist.length - 1 - phasingLag];
        const basePrev = prevCrsi !== null ? prevCrsi : curRsi;
        let val = torque * (2 * curRsi - lagged) + (1 - torque) * basePrev;
        val = Math.max(0, Math.min(100, val));
        prevCrsi = val;

        cCrsiWindow.push(val);
        if (cCrsiWindow.length > cyclicmemory) cCrsiWindow.shift();

        let upperBand = null;
        let lowerBand = null;
        if (cCrsiWindow.length >= cutCount * 2 + 1) {
          const sorted = [...cCrsiWindow].sort((a, b) => a - b);
          upperBand = sorted[sorted.length - cutCount];
          lowerBand = sorted[cutCount];
        }
        crsi[i] = { crsi: val, upperBand, lowerBand };
      }
    }
  }

  return { bb, srsi, crsi };
}

/** Skala ambang % tinggi tiang berdasar timeframe (1m=1.0×, 3m=1.35×, 5m=1.6×, 15m=2.2×) */
function tfPoleScale(tf) {
  if (tf === '3m') return 1.35;
  if (tf === '5m') return 1.6;
  if (tf === '15m') return 2.2;
  return 1.0;
}

/** Cek apakah pucuk/dasar candle menyentuh atau menyapu swing pivot S/R terdekat (25–75 bar ke belakang) */
function checkStructuralConfluence(candles, idx, side, atr) {
  const start = Math.max(2, idx - 75);
  const end = idx - 4;
  if (end <= start) return null;
  const cur = candles[idx];
  const tol = Math.max(atr * 0.6, cur.close * 0.003);

  if (side === 'SHORT') {
    for (let i = end; i >= start; i--) {
      const h = candles[i].high;
      if (h > candles[i - 1].high && h >= candles[i - 2].high && h > candles[i + 1].high && h >= candles[i + 2].high) {
        // Swing High ditemukan — belum ditembus close oleh bar sebelum tiang
        let brokenBefore = false;
        for (let k = i + 1; k < idx; k++) {
          if (candles[k].close > h + tol * 0.5) { brokenBefore = true; break; }
        }
        if (!brokenBefore && cur.high >= h - tol && cur.close <= h + tol) {
          return { type: 'SWING_RESISTANCE', level: h };
        }
      }
    }
  } else {
    for (let i = end; i >= start; i--) {
      const l = candles[i].low;
      if (l < candles[i - 1].low && l <= candles[i - 2].low && l < candles[i + 1].low && l <= candles[i + 2].low) {
        let brokenBefore = false;
        for (let k = i + 1; k < idx; k++) {
          if (candles[k].close < l - tol * 0.5) { brokenBefore = true; break; }
        }
        if (!brokenBefore && cur.low <= l + tol && cur.close >= l - tol) {
          return { type: 'SWING_SUPPORT', level: l };
        }
      }
    }
  }
  return null;
}

/**
 * Evaluasi MURNI apakah candle terakhir (candles[candles.length - 1]) merupakan
 * kandidat "Tiang Tinggi Pucuk (SHORT)" atau "Jarum/Tiang Bantingan Bawah (LONG)".
 *
 * Return:
 *   - null jika bukan kandidat atau terkena VETO
 *   - Objek sinyal kandidat (dengan `needsPlusOneConfirm: boolean` sesuai aturan Hybrid)
 */
function evaluateClimaxPole(candles, cfg = {}, meta = {}) {
  if (!Array.isArray(candles) || candles.length < 35) return null;
  const o = { ...DEFAULT_CONFIG, ...cfg };
  const tf = meta.tf || '1m';
  const idx = candles.length - 1;
  const cur = candles[idx];
  if (!cur || !(cur.high > cur.low) || !(cur.open > 0) || !(cur.close > 0)) return null;

  // Baseline 20 candle SEBELUM candle tiang:
  // Gunakan Upper-Trimmed Mean (buang 2 outlier tertinggi dari 20 bar -> ambil 18 bar normal)
  // supaya 1–2 tiang raksasa sebelumnya tidak merusak rata-rata range/volume saat retest pucuk/dasar.
  const lookback = 20;
  const baseStart = idx - lookback;
  const ranges = [];
  const bodies = [];
  const vols = [];
  let maxPrevRangePct = 0;
  for (let j = baseStart; j < idx; j++) {
    const k = candles[j];
    const r = Math.max(0, k.high - k.low);
    const b = Math.abs(k.close - k.open);
    const v = Math.max(0, k.volume || 0);
    ranges.push(r);
    bodies.push(b);
    vols.push(v);
    if (k.open > 0) {
      const rPct = (r / k.open) * 100;
      if (rPct > maxPrevRangePct) maxPrevRangePct = rPct;
    }
  }
  ranges.sort((a, b) => a - b);
  bodies.sort((a, b) => a - b);
  vols.sort((a, b) => a - b);
  const trimKeep = Math.max(10, lookback - 2); // 18 dari 20 bar
  let sumRange = 0;
  let sumBody = 0;
  let sumVol = 0;
  for (let j = 0; j < trimKeep; j++) {
    sumRange += ranges[j];
    sumBody += bodies[j];
    sumVol += vols[j];
  }
  const avgRange = sumRange / trimKeep;
  const avgBody = sumBody / trimKeep;
  const volMean = sumVol / trimKeep;
  if (!(avgRange > 0) || !(volMean > 0)) return null;

  let varVol = 0;
  for (let j = 0; j < trimKeep; j++) {
    const dv = vols[j] - volMean;
    varVol += dv * dv;
  }
  const volStd = Math.sqrt(varVol / trimKeep);
  const curVol = Math.max(0, cur.volume || 0);
  const volMult = curVol / volMean;
  const volZ = volStd > 0 ? (curVol - volMean) / volStd : (curVol > volMean ? 3 : 0);

  // Syarat dasar Volume Spike
  if (volMult < o.minVolMult && volZ < 2.2) return null;

  const curRange = cur.high - cur.low;
  const curBody = Math.abs(cur.close - cur.open);
  const rangeMult = curRange / avgRange;
  const bodyMult = avgBody > 0 ? curBody / avgBody : rangeMult;

  // Syarat dasar Ekspansi Ukuran Tiang
  if (rangeMult < o.minRangeMult && bodyMult < o.minRangeMult) return null;

  const minReqPct = o.minPolePct * tfPoleScale(tf);
  const upMovePct = ((cur.high - cur.open) / cur.open) * 100;
  const isBullishPole = cur.close > cur.open && upMovePct >= minReqPct;
  const downFlushPct = ((Math.max(cur.open, cur.high) - cur.low) / Math.max(cur.open, cur.high)) * 100;
  const lowerRejectRatio = (cur.close - cur.low) / curRange;
  const isBearishFlushPole = (cur.close < cur.open || lowerRejectRatio >= 0.45) && downFlushPct >= minReqPct;

  // Fast-exit O(1) sebelum menghitung seri indikator berat bila tinggi candle belum masuk ambang %
  if (!(o.enableShort && isBullishPole) && !(o.enableLong && isBearishFlushPole)) {
    return null;
  }

  const buyRatio = (curVol > 0 && Number.isFinite(cur.takerBuyVolume))
    ? Math.min(1, Math.max(0, cur.takerBuyVolume / curVol))
    : 0.5;
  const sellRatio = 1 - buyRatio;

  const { bb, srsi, crsi } = computeIndicatorSeries(candles, 20, 2.5, 20);
  const curBB = bb[idx];
  const curSrsi = srsi[idx];
  const curCrsi = crsi[idx];
  if (!curBB || !curSrsi || !curCrsi) return null;

  // Rata-rata BB width 15 candle sebelum tiang (untuk Veto Kompresi Sempit)
  let sumBBWidth = 0;
  let cntBBWidth = 0;
  for (let j = Math.max(0, idx - 15); j < idx; j++) {
    if (bb[j]) { sumBBWidth += bb[j].widthPct; cntBBWidth++; }
  }
  const prevAvgBBWidth = cntBBWidth > 0 ? sumBBWidth / cntBBWidth : 99;

  // ==========================================================================
  // CABANG 1: 🔻 SHORT — TIANG TINGGI PUCUK (Potensi Dump)
  // ==========================================================================
  if (o.enableShort && isBullishPole) {
    const upperWickRatio = (cur.high - cur.close) / curRange;
    const hitUpperBB = cur.high >= curBB.upper * 0.9985;
    const crsiOverbought = (curCrsi.upperBand !== null && curCrsi.crsi >= curCrsi.upperBand - 0.5) || curCrsi.crsi >= 68;
    // Bypass lag smoothing 3-bar StochRSI khusus God-Candle 1-bar dari fase sideways (mis. EVAA +30% 1m: rawK=100, RSI14 tinggi, tapi smoothK ketarik 2 bar sepi sebelumnya)
    const isGodPump = curSrsi.rawK !== null && curSrsi.rawK >= 95 && (curSrsi.rsi14 ?? 50) >= 65 && rangeMult >= 5.0 && volMult >= 4.0;
    const srsiOverbought = curSrsi.k >= 78 || isGodPump;

    if (hitUpperBB && crsiOverbought && srsiOverbought) {
      // VETO 1: Pantulan Lantai (Kasus EVAA 04:45 — baru saja mantul dari Lower BB / SRSI dasar!)
      let fromFloor = false;
      for (let k = Math.max(0, idx - 3); k < idx; k++) {
        const bPrev = bb[k];
        const sPrev = srsi[k];
        const cPrev = crsi[k];
        if (bPrev && candles[k].low <= bPrev.lower * 1.002) { fromFloor = true; break; }
        if (sPrev && sPrev.k <= 18 && cPrev && ((cPrev.lowerBand !== null && cPrev.crsi <= cPrev.lowerBand + 1) || cPrev.crsi <= 32)) {
          fromFloor = true;
          break;
        }
      }
      if (fromFloor) return null;

      // VETO 2: Breakout Pertama dari Kompresi Sangat Sempit (Squeeze Ignition)
      const isTightSqueezeBreakout = prevAvgBBWidth < 1.8 && maxPrevRangePct < 0.8 && upperWickRatio < 0.15 && buyRatio > 0.68;
      if (isTightSqueezeBreakout) return null;

      const confluence = checkStructuralConfluence(candles, idx, 'SHORT', avgRange);
      const needsConfirm = o.timingMode === 'confirm1'
        || (o.timingMode === 'hybrid' && upperWickRatio < o.minRejectWickRatio);

      return {
        side: 'SHORT',
        tf,
        poleTime: cur.time,
        poleOpen: cur.open,
        poleHigh: cur.high,
        poleLow: cur.low,
        poleClose: cur.close,
        poleRange: curRange,
        movePct: +upMovePct.toFixed(2),
        rangeMult: +rangeMult.toFixed(1),
        volMult: +volMult.toFixed(1),
        volZ: +volZ.toFixed(2),
        buyRatio: +(buyRatio * 100).toFixed(1),
        sellRatio: +(sellRatio * 100).toFixed(1),
        rejectWickPct: +(upperWickRatio * 100).toFixed(1),
        bbUpper: curBB.upper,
        bbLower: curBB.lower,
        bbBasis: curBB.basis,
        crsi: +curCrsi.crsi.toFixed(1),
        crsiBand: curCrsi.upperBand !== null ? +curCrsi.upperBand.toFixed(1) : 70,
        stochK: +curSrsi.k.toFixed(1),
        stochD: +curSrsi.d.toFixed(1),
        invalidationPrice: cur.high,
        baseRetracePrice: cur.open,
        confluence,
        needsPlusOneConfirm: needsConfirm,
      };
    }
  }

  // ==========================================================================
  // CABANG 2: 🟢 LONG — JARUM / TIANG BANTINGAN BAWAH EKSTREM (Potensi Pantul)
  // ==========================================================================
  if (o.enableLong && isBearishFlushPole) {
    const hitLowerBB = cur.low <= curBB.lower * 1.0015;
    const crsiOversold = (curCrsi.lowerBand !== null && curCrsi.crsi <= curCrsi.lowerBand + 0.5) || curCrsi.crsi <= 32;
    const isGodFlush = curSrsi.rawK !== null && curSrsi.rawK <= 5 && (curSrsi.rsi14 ?? 50) <= 35 && rangeMult >= 5.0 && volMult >= 4.0;
    const srsiOversold = curSrsi.k <= 22 || isGodFlush;

    if (hitLowerBB && crsiOversold && srsiOversold) {
      // VETO 1: Baru Jatuh Langsung dari Atap (1–3 bar sebelumnya masih di Upper BB)
      let fromCeiling = false;
      for (let k = Math.max(0, idx - 3); k < idx; k++) {
        const bPrev = bb[k];
        const sPrev = srsi[k];
        const cPrev = crsi[k];
        if (bPrev && candles[k].high >= bPrev.upper * 0.998) { fromCeiling = true; break; }
        if (sPrev && sPrev.k >= 82 && cPrev && ((cPrev.upperBand !== null && cPrev.crsi >= cPrev.upperBand - 1) || cPrev.crsi >= 68)) {
          fromCeiling = true;
          break;
        }
      }
      if (fromCeiling) return null;

      // VETO 2: Breakdown Pertama dari Kompresi Datar Tanpa Ekor Bawah
      const isTightBreakdown = prevAvgBBWidth < 1.8 && maxPrevRangePct < 0.8 && lowerRejectRatio < 0.15 && sellRatio > 0.68;
      if (isTightBreakdown) return null;

      const confluence = checkStructuralConfluence(candles, idx, 'LONG', avgRange);
      const needsConfirm = o.timingMode === 'confirm1'
        || (o.timingMode === 'hybrid' && lowerRejectRatio < o.minRejectWickRatio);

      return {
        side: 'LONG',
        tf,
        poleTime: cur.time,
        poleOpen: cur.open,
        poleHigh: cur.high,
        poleLow: cur.low,
        poleClose: cur.close,
        poleRange: curRange,
        movePct: +downFlushPct.toFixed(2),
        rangeMult: +rangeMult.toFixed(1),
        volMult: +volMult.toFixed(1),
        volZ: +volZ.toFixed(2),
        buyRatio: +(buyRatio * 100).toFixed(1),
        sellRatio: +(sellRatio * 100).toFixed(1),
        rejectWickPct: +(lowerRejectRatio * 100).toFixed(1),
        bbUpper: curBB.upper,
        bbLower: curBB.lower,
        bbBasis: curBB.basis,
        crsi: +curCrsi.crsi.toFixed(1),
        crsiBand: curCrsi.lowerBand !== null ? +curCrsi.lowerBand.toFixed(1) : 30,
        stochK: +curSrsi.k.toFixed(1),
        stochD: +curSrsi.d.toFixed(1),
        invalidationPrice: cur.low,
        baseRetracePrice: cur.open,
        confluence,
        needsPlusOneConfirm: needsConfirm,
      };
    }
  }

  return null;
}

/** Evaluasi konfirmasi candle +1 untuk kandidat yang ditahan karena tiang mulus tanpa ekor. */
function checkPlusOneConfirmation(pending, nextCandle) {
  if (!pending || !nextCandle) return null;
  const rng = Math.max(1e-12, nextCandle.high - nextCandle.low);

  if (pending.side === 'SHORT') {
    // Batal bila candle +1 close tembus di atas high tiang atau terbang >0.8% di atas high tiang
    if (nextCandle.close > pending.poleHigh || nextCandle.high > pending.poleHigh * 1.008) {
      return null;
    }
    const upperWick = (nextCandle.high - nextCandle.close) / rng;
    const isBearishOrRejected = nextCandle.close < nextCandle.open
      || upperWick >= 0.30
      || nextCandle.close <= pending.poleClose - pending.poleRange * 0.15;
    if (!isBearishOrRejected) return null;

    return {
      ...pending,
      needsPlusOneConfirm: false,
      triggerType: 'CONFIRM_PLUS_1',
      signalTime: nextCandle.time,
      currentPrice: nextCandle.close,
      invalidationPrice: Math.max(pending.poleHigh, nextCandle.high),
    };
  }

  if (pending.side === 'LONG') {
    if (nextCandle.close < pending.poleLow || nextCandle.low < pending.poleLow * 0.992) {
      return null;
    }
    const lowerWick = (nextCandle.close - nextCandle.low) / rng;
    const isBullishOrBounced = nextCandle.close > nextCandle.open
      || lowerWick >= 0.30
      || nextCandle.close >= pending.poleClose + pending.poleRange * 0.15;
    if (!isBullishOrBounced) return null;

    return {
      ...pending,
      needsPlusOneConfirm: false,
      triggerType: 'CONFIRM_PLUS_1',
      signalTime: nextCandle.time,
      currentPrice: nextCandle.close,
      invalidationPrice: Math.min(pending.poleLow, nextCandle.low),
    };
  }

  return null;
}

/** Skor kualitas sinyal untuk menentukan label 🔥 SNIPER A+ vs 👀 WATCH */
function scoreSignalGrade(sig, extra = {}) {
  let pts = 60;
  if (sig.rejectWickPct >= 35) pts += 12;
  else if (sig.rejectWickPct >= 25) pts += 6;
  if (sig.volMult >= 5) pts += 10;
  else if (sig.volMult >= 3.8) pts += 5;
  if (sig.triggerType === 'CONFIRM_PLUS_1') pts += 10;
  if (sig.confluence) pts += 12;
  if (Math.abs(extra.change24hPct || 0) >= 25) pts += 8;
  if (typeof extra.oiDeltaPct === 'number') {
    // Short squeeze habis bensin (SHORT + OI turun) atau capitulation long liquidation (LONG + OI turun)
    if (extra.oiDeltaPct <= -0.3) pts += 10;
    // Bull/Bear trap dengan ekor panjang (OI naik tapi gagal tembus)
    else if (extra.oiDeltaPct >= 0.5 && sig.rejectWickPct >= 30) pts += 8;
  }
  const score = Math.min(99, Math.round(pts));
  const grade = score >= 80 ? 'A+' : 'B';
  return { score, grade };
}

/** Format pesan HTML Telegram yang rapi & informatif untuk eksekusi manual */
function formatTelegramAlertHtml(sig, extra = {}) {
  const sym = sig.symbol || 'UNKNOWN';
  const coin = sym.replace(/USDT$/, '');
  const isShort = sig.side === 'SHORT';
  const gradeBadge = sig.grade === 'A+' ? '🔥 <b>SNIPER A+</b>' : '👀 <b>WATCH (Grade B)</b>';
  const dirHeader = isShort
    ? `🔻 <b>POTENSI DUMP (SHORT) — #${escapeHtml(coin)}</b>`
    : `🟢 <b>POTENSI PANTUL (LONG) — #${escapeHtml(coin)}</b>`;

  const tags = [];
  if (extra.isFavorite) tags.push('⭐ Favorit');
  if (typeof extra.change24hPct === 'number' && Number.isFinite(extra.change24hPct)) {
    const sign = extra.change24hPct >= 0 ? '+' : '';
    tags.push(`24h: ${sign}${extra.change24hPct.toFixed(1)}%`);
  }
  tags.push(`TF ${escapeHtml(sig.tf)}`);

  const timingLabel = sig.triggerType === 'CONFIRM_PLUS_1'
    ? 'Candle +1 Gagal Lanjut ✓'
    : `Close Tiang (Ekor ${sig.rejectWickPct}%)`;

  let oiLine = '';
  if (typeof extra.oiDeltaPct === 'number' && Number.isFinite(extra.oiDeltaPct)) {
    const s = extra.oiDeltaPct >= 0 ? '+' : '';
    const note = extra.oiDeltaPct <= -0.25
      ? (isShort ? ' (Short Squeeze habis bensin)' : ' (Long Liquidation washout)')
      : (extra.oiDeltaPct >= 0.4 ? ' (Posisi baru nyangkut di ujung)' : '');
    oiLine = `\n• <b>Δ Open Interest:</b> ${s}${extra.oiDeltaPct.toFixed(2)}%${note}`;
  }

  const confLine = sig.confluence
    ? `\n• <b>Struktur:</b> Sapu ${sig.confluence.type === 'SWING_RESISTANCE' ? 'Swing High' : 'Swing Low'} (${formatSmartPrice(sig.confluence.level)})`
    : '';

  const baseUrl = (extra.dashboardUrl || DEFAULT_CONFIG.dashboardUrl).replace(/\/+$/, '');
  const chartUrl = `${baseUrl}/?symbol=${encodeURIComponent(sym)}&tf=${encodeURIComponent(sig.tf)}`;

  return [
    `${dirHeader}  ·  ${gradeBadge} <i>(${sig.score})</i>`,
    `<code>${escapeHtml(tags.join('  |  '))}</code>`,
    ``,
    `• <b>Harga Kini:</b> <code>${formatSmartPrice(sig.currentPrice ?? sig.poleClose)}</code> <i>(${formatWIB(sig.signalTime || sig.poleTime)})</i>`,
    `• <b>Anatomi Tiang:</b> ${isShort ? '+' : '-'}${sig.movePct}% (${sig.rangeMult}× range) · Ekor ${sig.rejectWickPct}%`,
    `• <b>Orderflow:</b> Vol <b>${sig.volMult}×</b> (Z=${sig.volZ}) · Taker Buy ${sig.buyRatio}%`,
    `• <b>Indikator:</b> ${isShort ? 'Tembus Upper' : 'Tembus Lower'} BB(2.5) · cRSI ${sig.crsi} · SRSI ${sig.stochK}`,
    `• <b>Pemicu:</b> ${timingLabel}${oiLine}${confLine}`,
    ``,
    `🎯 <b>Acuan Manual:</b>`,
    `• Invalidasi (Ujung Wick): <code>${formatSmartPrice(sig.invalidationPrice)}</code>`,
    `• Pangkal Tiang (100%): <code>${formatSmartPrice(sig.baseRetracePrice)}</code>`,
    `👉 <a href="${escapeHtml(chartUrl)}">Buka ${escapeHtml(coin)} (${escapeHtml(sig.tf)}) di Dashboard ANALYZER</a>`,
  ].join('\n');
}

// ============================================================================
// FACTORY RADAR ENGINE (Berjalan di dalam Gateway Node.js)
// ============================================================================

function createClimaxRadar(opts = {}) {
  const resolveHost = opts.resolveHost || ((host) => Promise.resolve(host));
  const invalidateCache = opts.invalidateCache || (() => {});
  const configPath = opts.configPath || CONFIG_FILE;
  const enableBackgroundLoops = opts.enableBackgroundLoops !== false;
  const binanceFetchImpl = opts.binanceFetchImpl || null;
  const sendTelegramImpl = opts.sendTelegramImpl || null;

  let config = loadConfigFromDisk();

  // State runtime
  const klineBuffers = new Map();     // "SYM|tf" -> Array<candle> (confirmed)
  const pendingMap = new Map();       // "SYM|tf" -> pending candidate
  const cooldownMap = new Map();      // "SYM|tf|SIDE" -> { atMs, refExtreme }
  const tickerMetaMap = new Map();    // "SYM" -> { change24hPct, quoteVolume, lastPrice }
  const oiSnapshotMap = new Map();    // "SYM" -> { oi, atMs }
  const recentSignals = [];           // Riwayat sinyal terbaru utk ditampilkan di UI / toast

  let activeSymbols = [];
  let autoPickedSymbols = [];
  let wsUpstream = null;
  let wsStreamKey = '';
  let wsReconnectTimer = null;
  let universeTimer = null;
  let oiTimer = null;
  let isSeeding = false;
  let seedGeneration = 0;
  let lastError = '';
  let lastTelegramAt = 0;
  let totalSentCount = 0;
  const wsUiClients = new Set();

  function loadConfigFromDisk() {
    const base = { ...DEFAULT_CONFIG, timeframes: [...DEFAULT_CONFIG.timeframes], favorites: [] };
    try {
      if (!fs.existsSync(configPath)) return base;
      const raw = JSON.parse(fs.readFileSync(configPath, 'utf8'));
      if (!raw || typeof raw !== 'object') return base;
      return normalizeConfig(raw, base);
    } catch (e) {
      return base;
    }
  }

  function normalizeConfig(patch, current = DEFAULT_CONFIG) {
    const next = { ...current };
    if (typeof patch.enabled === 'boolean') next.enabled = patch.enabled;
    if (typeof patch.botToken === 'string') next.botToken = patch.botToken.trim();
    if (typeof patch.chatId === 'string' || typeof patch.chatId === 'number') {
      next.chatId = String(patch.chatId).trim();
    }
    if (typeof patch.dashboardUrl === 'string' && patch.dashboardUrl.trim()) {
      next.dashboardUrl = patch.dashboardUrl.trim();
    }
    if (patch.timeframes !== undefined) next.timeframes = sanitizeTimeframes(patch.timeframes);
    if (typeof patch.watchFavorites === 'boolean') next.watchFavorites = patch.watchFavorites;
    if (typeof patch.watchTopMovers === 'boolean') next.watchTopMovers = patch.watchTopMovers;
    if (patch.maxAutoCoins !== undefined) next.maxAutoCoins = Math.round(clampNum(patch.maxAutoCoins, 5, 50, next.maxAutoCoins));
    if (patch.minQuoteVolume24h !== undefined) next.minQuoteVolume24h = Math.round(clampNum(patch.minQuoteVolume24h, 1000000, 500000000, next.minQuoteVolume24h));
    if (typeof patch.enableShort === 'boolean') next.enableShort = patch.enableShort;
    if (typeof patch.enableLong === 'boolean') next.enableLong = patch.enableLong;
    if (['hybrid', 'immediate', 'confirm1'].includes(patch.timingMode)) next.timingMode = patch.timingMode;
    if (patch.minPolePct !== undefined) next.minPolePct = +clampNum(patch.minPolePct, 0.8, 12, next.minPolePct).toFixed(2);
    if (patch.minRangeMult !== undefined) next.minRangeMult = +clampNum(patch.minRangeMult, 1.8, 8, next.minRangeMult).toFixed(1);
    if (patch.minVolMult !== undefined) next.minVolMult = +clampNum(patch.minVolMult, 1.8, 12, next.minVolMult).toFixed(1);
    if (patch.minRejectWickRatio !== undefined) next.minRejectWickRatio = +clampNum(patch.minRejectWickRatio, 0.1, 0.7, next.minRejectWickRatio).toFixed(2);
    if (patch.cooldownMinutes !== undefined) next.cooldownMinutes = Math.round(clampNum(patch.cooldownMinutes, 1, 180, next.cooldownMinutes));
    if (patch.favorites !== undefined) next.favorites = sanitizeSymbolList(patch.favorites);
    return next;
  }

  function saveConfigToDisk() {
    try {
      fs.writeFileSync(configPath, JSON.stringify(config, null, 2), { mode: 0o600 });
    } catch (e) {
      console.error('[Radar] Gagal menyimpan config:', e.message);
    }
  }

  function getPublicState() {
    const favSet = new Set(config.favorites);
    const favActiveCount = activeSymbols.filter((s) => favSet.has(s)).length;
    const autoActiveCount = activeSymbols.length - favActiveCount;
    return {
      enabled: config.enabled,
      telegramConfigured: !!(config.botToken && config.chatId),
      botTokenHint: maskToken(config.botToken),
      chatId: config.chatId,
      dashboardUrl: config.dashboardUrl,
      timeframes: config.timeframes,
      watchFavorites: config.watchFavorites,
      watchTopMovers: config.watchTopMovers,
      maxAutoCoins: config.maxAutoCoins,
      minQuoteVolume24h: config.minQuoteVolume24h,
      enableShort: config.enableShort,
      enableLong: config.enableLong,
      timingMode: config.timingMode,
      minPolePct: config.minPolePct,
      minRangeMult: config.minRangeMult,
      minVolMult: config.minVolMult,
      minRejectWickRatio: config.minRejectWickRatio,
      cooldownMinutes: config.cooldownMinutes,
      favoritesCount: config.favorites.length,
      activeSymbols,
      activeCount: activeSymbols.length,
      favActiveCount,
      autoActiveCount,
      wsConnected: !!(wsUpstream && wsUpstream.readyState === WebSocket.OPEN),
      isSeeding,
      totalSentCount,
      lastTelegramAt,
      lastError,
      recentSignals: recentSignals.slice(0, 12),
    };
  }

  function broadcastState(extraEvent = null) {
    if (wsUiClients.size === 0) return;
    const msg = JSON.stringify({
      type: 'RADAR_STATE',
      state: getPublicState(),
      event: extraEvent,
    });
    for (const c of wsUiClients) {
      if (c.readyState === WebSocket.OPEN) {
        try { c.send(msg); } catch (e) {}
      }
    }
  }

  // ---------- HTTP Helper ke Binance (pakai DoH gateway) ----------

  async function binanceGetJson(apiPath, timeoutMs = 9000) {
    if (binanceFetchImpl) return binanceFetchImpl(apiPath);
    const ip = await resolveHost(REST_HOST);
    return new Promise((resolve, reject) => {
      const req = https.request({
        host: ip,
        port: 443,
        path: apiPath,
        method: 'GET',
        servername: REST_HOST,
        headers: {
          Host: REST_HOST,
          'User-Agent': 'Mozilla/5.0 AnalyzerClimaxRadar/1.0',
          Accept: 'application/json',
        },
        timeout: timeoutMs,
      }, (res) => {
        let raw = '';
        res.setEncoding('utf8');
        res.on('data', (chunk) => { raw += chunk; });
        res.on('end', () => {
          if (res.statusCode < 200 || res.statusCode >= 300) {
            return reject(new Error(`Binance HTTP ${res.statusCode}`));
          }
          try {
            resolve(JSON.parse(raw));
          } catch (e) {
            reject(new Error('Respons JSON Binance tidak valid'));
          }
        });
      });
      req.on('timeout', () => { req.destroy(); reject(new Error('Timeout request Binance')); });
      req.on('error', (err) => {
        invalidateCache(REST_HOST);
        reject(err);
      });
      req.end();
    });
  }

  // ---------- Pengirim Telegram (Direct HTTPS + fallback DoH otomatis) ----------

  function postTelegramOnce(hostOrIp, token, payloadStr, timeoutMs = 8000) {
    return new Promise((resolve, reject) => {
      const req = https.request({
        host: hostOrIp,
        port: 443,
        path: `/bot${token}/sendMessage`,
        method: 'POST',
        servername: TG_HOST,
        headers: {
          Host: TG_HOST,
          'Content-Type': 'application/json; charset=utf-8',
          'Content-Length': Buffer.byteLength(payloadStr),
        },
        timeout: timeoutMs,
      }, (res) => {
        let raw = '';
        res.setEncoding('utf8');
        res.on('data', (c) => { raw += c; });
        res.on('end', () => {
          let parsed = null;
          try { parsed = JSON.parse(raw); } catch (e) {}
          if (res.statusCode >= 200 && res.statusCode < 300 && parsed && parsed.ok) {
            return resolve(parsed.result);
          }
          const desc = (parsed && parsed.description) ? parsed.description : `HTTP ${res.statusCode}`;
          const err = new Error(`Telegram menolak: ${desc}`);
          err.isTelegramApiError = true;
          reject(err);
        });
      });
      req.on('timeout', () => { req.destroy(); reject(new Error('Koneksi ke api.telegram.org timeout')); });
      req.on('error', reject);
      req.write(payloadStr);
      req.end();
    });
  }

  async function sendTelegramMessage(htmlText, overrideCreds = null) {
    const token = (overrideCreds && overrideCreds.botToken ? overrideCreds.botToken : config.botToken || '').trim();
    const chatId = (overrideCreds && overrideCreds.chatId ? String(overrideCreds.chatId) : config.chatId || '').trim();
    if (!token || !chatId) {
      throw new Error('Bot Token dan Chat ID Telegram wajib diisi terlebih dahulu.');
    }
    if (sendTelegramImpl) {
      return sendTelegramImpl({ token, chatId, text: htmlText });
    }
    const payloadStr = JSON.stringify({
      chat_id: chatId,
      text: htmlText,
      parse_mode: 'HTML',
      disable_web_page_preview: true,
    });
    try {
      return await postTelegramOnce(TG_HOST, token, payloadStr, 7000);
    } catch (err) {
      if (err.isTelegramApiError) throw err;
      // Fallback DoH bila DNS ISP meracuni api.telegram.org
      const tgIp = await resolveHost(TG_HOST);
      return postTelegramOnce(tgIp, token, payloadStr, 8000);
    }
  }

  // ---------- Pemilihan Watchlist (Favorit + Top Gainers / Teraktif) ----------

  async function refreshUniverse() {
    if (!config.enabled) return;

    const favs = config.watchFavorites ? sanitizeSymbolList(config.favorites) : [];
    const favSet = new Set(favs);
    let movers = [];

    if (config.watchTopMovers) {
      try {
        const tickers = await binanceGetJson('/fapi/v1/ticker/24hr', 10000);
        if (Array.isArray(tickers)) {
          const eligible = [];
          for (const t of tickers) {
            const sym = t && t.symbol;
            if (!sym || !sym.endsWith('USDT') || EXCLUDED_SYMBOLS.has(sym)) continue;
            const qVol = parseFloat(t.quoteVolume) || 0;
            const chg = parseFloat(t.priceChangePercent) || 0;
            const lastPrice = parseFloat(t.lastPrice) || 0;
            tickerMetaMap.set(sym, { change24hPct: chg, quoteVolume: qVol, lastPrice });
            // Lewati koin yang sudah masuk daftar Favorit agar kuota Auto penuh murni koin tambahan
            if (qVol >= config.minQuoteVolume24h && lastPrice > 0 && !favSet.has(sym)) {
              eligible.push({ symbol: sym, chg, absChg: Math.abs(chg), qVol });
            }
          }
          // Gabungkan: ~60% slot Top Gainers/Movers (|24h%| tertinggi), ~40% slot Koin Teraktif (Volume tertinggi dengan gerak ≥ 3%)
          const cap = config.maxAutoCoins;
          const moverQuota = Math.ceil(cap * 0.65);
          const byMover = [...eligible].sort((a, b) => b.absChg - a.absChg);
          const byVol = [...eligible].filter((x) => x.absChg >= 3.0).sort((a, b) => b.qVol - a.qVol);

          const picked = new Set();
          for (const item of byMover) {
            if (picked.size >= moverQuota) break;
            picked.add(item.symbol);
          }
          for (const item of byVol) {
            if (picked.size >= cap) break;
            picked.add(item.symbol);
          }
          // Jika masih sisa slot, penuhi dari byMover berikutnya
          for (const item of byMover) {
            if (picked.size >= cap) break;
            picked.add(item.symbol);
          }
          movers = [...picked];
          autoPickedSymbols = movers;
          lastError = '';
        }
      } catch (err) {
        lastError = `Gagal muat Top Movers: ${err.message}`;
        movers = autoPickedSymbols; // Pertahankan daftar sebelumnya bila gagal sesaat
      }
    } else {
      autoPickedSymbols = [];
    }

    const merged = [];
    const seen = new Set();
    for (const s of [...favs, ...movers]) {
      if (!seen.has(s)) {
        seen.add(s);
        merged.push(s);
      }
    }
    activeSymbols = merged;
    broadcastState();

    await seedMissingBuffers(activeSymbols, config.timeframes);
    ensureWsConnected();
  }

  async function seedMissingBuffers(symbols, timeframes) {
    if (!config.enabled || symbols.length === 0) return;
    const myGen = ++seedGeneration;
    const jobs = [];
    for (const sym of symbols) {
      for (const tf of timeframes) {
        const key = `${sym}|${tf}`;
        const existing = klineBuffers.get(key);
        if (!existing || existing.length < 40) {
          jobs.push({ sym, tf, key });
        }
      }
    }
    if (jobs.length === 0) return;

    isSeeding = true;
    broadcastState();
    try {
      // Concurrency ringan (3 paralel, jeda kecil) agar aman dari rate-limit 429
      let cursor = 0;
      const worker = async () => {
        while (cursor < jobs.length) {
          if (!config.enabled || myGen !== seedGeneration) return;
          const job = jobs[cursor++];
          try {
            const raw = await binanceGetJson(
              `/fapi/v1/klines?symbol=${encodeURIComponent(job.sym)}&interval=${encodeURIComponent(job.tf)}&limit=${SEED_KLINE_LIMIT}`,
              8000
            );
            if (Array.isArray(raw) && raw.length > 1) {
              // Elemen paling akhir dari REST klines umumnya masih berjalan (belum close) -> ambil yang sudah close
              const nowMs = Date.now();
              const closed = [];
              for (const d of raw) {
                const closeTimeMs = Number(d[6]) || 0;
                if (closeTimeMs > nowMs + 1500) continue; // skip candle yang masih berjalan
                closed.push({
                  time: Math.floor(Number(d[0]) / 1000),
                  open: parseFloat(d[1]),
                  high: parseFloat(d[2]),
                  low: parseFloat(d[3]),
                  close: parseFloat(d[4]),
                  volume: parseFloat(d[5]) || 0,
                  takerBuyVolume: Number.isFinite(parseFloat(d[9])) ? parseFloat(d[9]) : null,
                });
              }
              if (closed.length > 0) {
                klineBuffers.set(job.key, closed.slice(-MAX_KLINE_BUFFER));
              }
            }
          } catch (e) {
            // Lewati koin gagal sesaat; akan terisi otomatis atau di-seed ulang berikutnya
          }
          await new Promise((r) => setTimeout(r, 120));
        }
      };
      await Promise.all([worker(), worker(), worker()]);
    } finally {
      if (myGen === seedGeneration) {
        isSeeding = false;
        broadcastState();
      }
    }
  }

  // ---------- Snapshot Ringan Open Interest (untuk referensi ΔOI) ----------

  async function sampleOpenInterestBatch() {
    if (!config.enabled || activeSymbols.length === 0) return;
    // Sample bergilir maks 15 koin teratas agar weight super hemat
    const targetList = activeSymbols.slice(0, 20);
    for (const sym of targetList) {
      if (!config.enabled) return;
      try {
        const res = await binanceGetJson(`/fapi/v1/openInterest?symbol=${encodeURIComponent(sym)}`, 4000);
        const oi = parseFloat(res && res.openInterest);
        if (Number.isFinite(oi) && oi > 0) {
          oiSnapshotMap.set(sym, { oi, atMs: Date.now() });
        }
      } catch (e) {}
      await new Promise((r) => setTimeout(r, 150));
    }
  }

  async function fetchLiveOiDeltaPct(symbol) {
    const prev = oiSnapshotMap.get(symbol);
    try {
      const res = await binanceGetJson(`/fapi/v1/openInterest?symbol=${encodeURIComponent(symbol)}`, 2800);
      const curOi = parseFloat(res && res.openInterest);
      if (!Number.isFinite(curOi) || curOi <= 0) return null;
      oiSnapshotMap.set(symbol, { oi: curOi, atMs: Date.now() });
      if (!prev || !(prev.oi > 0) || Date.now() - prev.atMs > 30 * 60 * 1000) return null;
      return ((curOi - prev.oi) / prev.oi) * 100;
    } catch (e) {
      return null;
    }
  }

  // ---------- Stream WebSocket Gabungan Semua Koin & TF ----------

  function closeWsUpstream() {
    if (wsReconnectTimer) {
      clearTimeout(wsReconnectTimer);
      wsReconnectTimer = null;
    }
    wsStreamKey = '';
    if (wsUpstream) {
      try { wsUpstream.removeAllListeners(); wsUpstream.terminate(); } catch (e) {}
      wsUpstream = null;
    }
  }

  function scheduleWsReconnect(delayMs = 4000) {
    if (!config.enabled || !enableBackgroundLoops) return;
    if (wsReconnectTimer) return;
    wsReconnectTimer = setTimeout(() => {
      wsReconnectTimer = null;
      ensureWsConnected(true);
    }, delayMs);
  }

  function ensureWsConnected(force = false) {
    if (!enableBackgroundLoops) return;
    if (!config.enabled || activeSymbols.length === 0 || config.timeframes.length === 0) {
      closeWsUpstream();
      broadcastState();
      return;
    }

    const streams = [];
    for (const sym of activeSymbols) {
      const lower = sym.toLowerCase();
      for (const tf of config.timeframes) {
        streams.push(`${lower}@kline_${tf}`);
      }
    }
    const nextKey = streams.slice().sort().join('/');
    if (!force && wsUpstream && (wsUpstream.readyState === WebSocket.OPEN || wsUpstream.readyState === WebSocket.CONNECTING) && wsStreamKey === nextKey) {
      return;
    }

    closeWsUpstream();
    wsStreamKey = nextKey;

    resolveHost(WS_HOST).then((ip) => {
      if (!config.enabled || wsStreamKey !== nextKey) return;
      const u = new URL(`wss://${WS_HOST}/market/stream`);
      u.searchParams.set('streams', streams.join('/'));
      const sock = new WebSocket(u.toString(), {
        handshakeTimeout: 10000,
        createConnection: () => tls.connect({ host: ip, port: 443, servername: WS_HOST }),
      });
      wsUpstream = sock;

      sock.on('open', () => {
        lastError = '';
        console.log(`[ClimaxRadar] WS aktif memantau ${activeSymbols.length} koin (${config.timeframes.join(',')})`);
        broadcastState();
      });

      sock.on('message', (raw) => {
        try {
          const msg = JSON.parse(typeof raw === 'string' ? raw : raw.toString('utf8'));
          const d = msg && msg.data;
          if (!d || d.e !== 'kline' || !d.k || !d.k.x) return; // Hanya proses saat candle CLOSE (k.x === true)!
          const k = d.k;
          const candle = {
            time: Math.floor(Number(k.t) / 1000),
            open: parseFloat(k.o),
            high: parseFloat(k.h),
            low: parseFloat(k.l),
            close: parseFloat(k.c),
            volume: parseFloat(k.v) || 0,
            takerBuyVolume: Number.isFinite(parseFloat(k.V)) ? parseFloat(k.V) : null,
          };
          ingestClosedCandle(k.s, k.i, candle).catch((err) => {
            console.error('[ClimaxRadar ingest error]', err.message);
          });
        } catch (e) {}
      });

      sock.on('error', (err) => {
        invalidateCache(WS_HOST);
        lastError = `WS Radar: ${err.message}`;
        closeWsUpstream();
        broadcastState();
        scheduleWsReconnect(4000);
      });

      sock.on('close', () => {
        if (wsUpstream === sock) {
          wsUpstream = null;
          broadcastState();
          scheduleWsReconnect(4000);
        }
      });
    }).catch((err) => {
      lastError = `DNS Radar: ${err.message}`;
      broadcastState();
      scheduleWsReconnect(5000);
    });
  }

  // ---------- Pipeline Evaluasi Candle Close -> Cooldown -> Telegram ----------

  function passesCooldown(symbol, tf, sig) {
    const cdKey = `${symbol}|${tf}|${sig.side}`;
    const prev = cooldownMap.get(cdKey);
    if (!prev) return true;
    const elapsedMs = Date.now() - prev.atMs;
    const minMs = config.cooldownMinutes * 60 * 1000;
    if (elapsedMs >= minMs) return true;
    // Izinkan bypass cooldown hanya bila membuat ekstrem baru ≥ 1.5% lebih jauh
    if (sig.side === 'SHORT' && sig.invalidationPrice >= prev.refExtreme * 1.015) return true;
    if (sig.side === 'LONG' && sig.invalidationPrice <= prev.refExtreme * 0.985) return true;
    return false;
  }

  async function dispatchSignal(symbol, tf, rawSig) {
    if (!passesCooldown(symbol, tf, rawSig)) return null;

    const oiDeltaPct = await fetchLiveOiDeltaPct(symbol);
    const meta = tickerMetaMap.get(symbol) || {};
    const isFavorite = config.favorites.includes(symbol);
    const { score, grade } = scoreSignalGrade(rawSig, {
      change24hPct: meta.change24hPct,
      oiDeltaPct,
    });

    const finalSig = {
      ...rawSig,
      id: `${symbol}_${tf}_${rawSig.side}_${rawSig.signalTime || rawSig.poleTime}`,
      symbol,
      tf,
      score,
      grade,
      isFavorite,
      change24hPct: Number.isFinite(meta.change24hPct) ? +meta.change24hPct.toFixed(2) : null,
      oiDeltaPct: typeof oiDeltaPct === 'number' && Number.isFinite(oiDeltaPct) ? +oiDeltaPct.toFixed(2) : null,
      sentToTelegram: false,
      createdAt: Date.now(),
    };

    cooldownMap.set(`${symbol}|${tf}|${rawSig.side}`, {
      atMs: Date.now(),
      refExtreme: rawSig.invalidationPrice,
    });

    if (config.botToken && config.chatId) {
      try {
        const html = formatTelegramAlertHtml(finalSig, {
          isFavorite,
          change24hPct: meta.change24hPct,
          oiDeltaPct,
          dashboardUrl: config.dashboardUrl,
        });
        await sendTelegramMessage(html);
        finalSig.sentToTelegram = true;
        lastTelegramAt = Date.now();
        totalSentCount++;
        lastError = '';
      } catch (err) {
        lastError = err.message;
        console.error(`[ClimaxRadar] Gagal kirim Telegram (${symbol}):`, err.message);
      }
    }

    recentSignals.unshift(finalSig);
    if (recentSignals.length > MAX_HISTORY_ITEMS) recentSignals.length = MAX_HISTORY_ITEMS;

    broadcastState({
      kind: 'CLIMAX_SIGNAL',
      signal: finalSig,
    });

    return finalSig;
  }

  async function ingestClosedCandle(symbol, tf, candle) {
    const key = `${symbol}|${tf}`;
    let buf = klineBuffers.get(key);
    if (!buf) {
      buf = [];
      klineBuffers.set(key, buf);
    }
    if (buf.length > 0 && candle.time === buf[buf.length - 1].time) {
      buf[buf.length - 1] = candle;
    } else if (buf.length === 0 || candle.time > buf[buf.length - 1].time) {
      buf.push(candle);
      if (buf.length > MAX_KLINE_BUFFER) buf.splice(0, buf.length - MAX_KLINE_BUFFER);
    } else {
      return null;
    }

    // Update harga terakhir di meta cache
    const m = tickerMetaMap.get(symbol);
    if (m) m.lastPrice = candle.close;

    // 1. Cek apakah ada kandidat +1 konfirmasi dari tepat 1 candle sebelumnya
    const pending = pendingMap.get(key);
    if (pending) {
      pendingMap.delete(key);
      const tfSec = TF_SECONDS[tf] || 60;
      if (candle.time - pending.poleTime <= tfSec * 2) {
        const confirmed = checkPlusOneConfirmation(pending, candle);
        if (confirmed) {
          return dispatchSignal(symbol, tf, confirmed);
        }
      }
    }

    // 2. Evaluasi apakah candle yang baru close ini adalah Tiang Climax baru
    const candidate = evaluateClimaxPole(buf, config, { tf, symbol });
    if (!candidate) return null;

    if (candidate.needsPlusOneConfirm) {
      pendingMap.set(key, candidate);
      return null;
    }

    return dispatchSignal(symbol, tf, {
      ...candidate,
      triggerType: 'IMMEDIATE_WICK',
      signalTime: candle.time,
      currentPrice: candle.close,
    });
  }

  // ---------- Lifecycle Background Loops ----------

  function applyLifecycle() {
    if (universeTimer) { clearInterval(universeTimer); universeTimer = null; }
    if (oiTimer) { clearInterval(oiTimer); oiTimer = null; }

    if (!config.enabled) {
      seedGeneration++;
      isSeeding = false;
      closeWsUpstream();
      activeSymbols = [];
      broadcastState();
      return;
    }

    if (enableBackgroundLoops) {
      refreshUniverse().then(() => sampleOpenInterestBatch()).catch(() => {});
      universeTimer = setInterval(() => {
        refreshUniverse().catch(() => {});
      }, UNIVERSE_REFRESH_MS);
      oiTimer = setInterval(() => {
        sampleOpenInterestBatch().catch(() => {});
      }, OI_SAMPLER_MS);
    }
  }

  function init() {
    if (config.enabled) applyLifecycle();
  }

  function stop() {
    if (universeTimer) { clearInterval(universeTimer); universeTimer = null; }
    if (oiTimer) { clearInterval(oiTimer); oiTimer = null; }
    closeWsUpstream();
  }

  // ---------- HTTP & WS Handler untuk UI Dashboard ----------

  function sendJson(res, status, obj) {
    if (res.headersSent || res.writableEnded) return;
    res.writeHead(status, {
      'Content-Type': 'application/json',
      'Cache-Control': 'no-store',
    });
    res.end(JSON.stringify(obj));
  }

  function readJsonBody(req) {
    return new Promise((resolve, reject) => {
      let body = '';
      req.setEncoding('utf8');
      req.on('data', (chunk) => {
        body += chunk;
        if (body.length > 256 * 1024) {
          req.destroy();
          reject(new Error('Payload terlalu besar'));
        }
      });
      req.on('end', () => {
        if (!body.trim()) return resolve({});
        try {
          resolve(JSON.parse(body));
        } catch (e) {
          reject(new Error('JSON tidak valid'));
        }
      });
      req.on('error', reject);
    });
  }

  async function updateConfig(patch = {}) {
    const prevEnabled = config.enabled;
    const prevTfs = config.timeframes.join(',');
    const prevFavs = config.favorites.join(',');
    const prevWatchFav = config.watchFavorites;
    const prevWatchTop = config.watchTopMovers;
    const prevMaxAuto = config.maxAutoCoins;
    const prevMinVol = config.minQuoteVolume24h;

    const cleanPatch = { ...patch };
    // Jika botToken dikirim kosong dan bukan clearCredentials eksplisit, pertahankan token tersimpan
    if (cleanPatch.clearCredentials) {
      cleanPatch.botToken = '';
      cleanPatch.chatId = '';
    } else if (typeof cleanPatch.botToken === 'string' && cleanPatch.botToken.trim() === '') {
      delete cleanPatch.botToken;
    }

    config = normalizeConfig(cleanPatch, config);
    saveConfigToDisk();

    const universeChanged = prevEnabled !== config.enabled
      || prevTfs !== config.timeframes.join(',')
      || prevFavs !== config.favorites.join(',')
      || prevWatchFav !== config.watchFavorites
      || prevWatchTop !== config.watchTopMovers
      || prevMaxAuto !== config.maxAutoCoins
      || prevMinVol !== config.minQuoteVolume24h;

    if (prevEnabled !== config.enabled) {
      applyLifecycle();
    } else if (config.enabled && universeChanged && enableBackgroundLoops) {
      refreshUniverse().catch(() => {});
    } else {
      broadcastState();
    }

    return getPublicState();
  }

  async function handleHttp(req, res, u) {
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
      const route = u.pathname.slice('/api/radar'.length) || '/';

      if (req.method === 'GET' && (route === '/state' || route === '/')) {
        sendJson(res, 200, { ok: true, state: getPublicState() });
        return;
      }

      if (req.method === 'POST') {
        const body = await readJsonBody(req);

        if (route === '/config') {
          const state = await updateConfig(body);
          sendJson(res, 200, { ok: true, state });
          return;
        }

        if (route === '/favorites') {
          const state = await updateConfig({ favorites: body.favorites || [] });
          sendJson(res, 200, { ok: true, state });
          return;
        }

        if (route === '/test') {
          const token = typeof body.botToken === 'string' && body.botToken.trim()
            ? body.botToken.trim()
            : config.botToken;
          const chatId = (body.chatId !== undefined && String(body.chatId).trim())
            ? String(body.chatId).trim()
            : config.chatId;
          const html = [
            `📡 <b>ANALYZER Climax Radar — Test Koneksi Berhasil!</b>`,
            ``,
            `• <b>Mode Pantau:</b> ${config.enableShort ? '🔻 SHORT ' : ''}${config.enableLong ? '🟢 LONG' : ''}`,
            `• <b>Watchlist:</b> ${config.watchFavorites ? `⭐ Favorit (${config.favorites.length})` : ''} ${config.watchTopMovers ? `+ 🚀 Top ${config.maxAutoCoins} Movers/Aktif` : ''}`,
            `• <b>Timeframe:</b> ${config.timeframes.join(', ')} · Timing: <b>${config.timingMode.toUpperCase()}</b>`,
            `• <b>Status Radar:</b> ${config.enabled ? '🟢 AKTIF' : '⚪ Standby (nyalakan toggle ON untuk mulai scan)'}`,
          ].join('\n');
          await sendTelegramMessage(html, { botToken: token, chatId });
          sendJson(res, 200, { ok: true, message: 'Pesan tes berhasil dikirim ke Telegram!' });
          return;
        }
      }

      sendJson(res, 404, { ok: false, error: 'Endpoint radar tidak ditemukan' });
    } catch (err) {
      sendJson(res, 400, { ok: false, error: err.message || 'Operasi radar gagal' });
    }
  }

  function attachWsClient(client) {
    wsUiClients.add(client);
    try {
      client.send(JSON.stringify({ type: 'RADAR_STATE', state: getPublicState() }));
    } catch (e) {}

    let missedPings = 0;
    client.on('pong', () => { missedPings = 0; });
    const pingTimer = setInterval(() => {
      if (missedPings >= 2) {
        clearInterval(pingTimer);
        wsUiClients.delete(client);
        try { client.terminate(); } catch (e) {}
        return;
      }
      try { client.ping(); missedPings++; } catch (e) {
        clearInterval(pingTimer);
        wsUiClients.delete(client);
      }
    }, 30000);

    const cleanup = () => {
      clearInterval(pingTimer);
      wsUiClients.delete(client);
    };
    client.on('close', cleanup);
    client.on('error', cleanup);
  }

  return {
    init,
    stop,
    handleHttp,
    attachWsClient,
    updateConfig,
    getPublicState,
    ingestClosedCandle,
    seedKlineBuffer: (symbol, tf, candles) => klineBuffers.set(`${symbol}|${tf}`, candles.slice(-MAX_KLINE_BUFFER)),
  };
}

module.exports = {
  createClimaxRadar,
  computeIndicatorSeries,
  evaluateClimaxPole,
  checkPlusOneConfirmation,
  scoreSignalGrade,
  formatTelegramAlertHtml,
};

return module.exports;
})();

const BINANCE_REST_BASE = 'https://fapi.binance.com';
const EXCLUDED_SYMBOLS = new Set(['USDCUSDT', 'BUSDUSDT', 'BTCDOMUSDT', 'BTCSTUSDT']);
const VALID_TFS = ['1m', '3m', '5m', '15m'];
const TF_SECONDS = { '1m': 60, '3m': 180, '5m': 300, '15m': 900 };

// Memori lintas-eksekusi selama container Vercel hangat (mencegah dobel kirim, menghemat 95% bandwidth & CPU!)
const WARM_STATE = {
    sentIds: new Set(),
    cooldownMap: new Map(), // `${sym}_${tf}_${side}` -> epochSec
    oiHistory: new Map(),   // sym -> Array<{ tsMs, oi }>
    klineBuffers: new Map(), // `${sym}|${tf}` -> Array<closedCandle>
    tickerCache: { at: 0, rows: null },
};

function timingSafeSecretMatch(expected, actual) {
    if (!expected || typeof actual !== 'string') return false;
    const a = Buffer.from(String(expected).trim(), 'utf8');
    const b = Buffer.from(actual.trim(), 'utf8');
    if (a.length === 0 || a.length !== b.length) return false;
    return crypto.timingSafeEqual(a, b);
}

function sendJson(res, status, obj) {
    res.statusCode = status;
    res.setHeader('Content-Type', 'application/json; charset=utf-8');
    res.setHeader('Cache-Control', 'no-store');
    res.end(JSON.stringify(obj));
}

function clampNum(val, min, max, fallback) {
    const n = Number(val);
    if (!Number.isFinite(n)) return fallback;
    return Math.min(max, Math.max(min, n));
}

/** Normalisasi daftar simbol (menerima 'EVAA,ELSAUSDT' -> ['EVAAUSDT', 'ELSAUSDT']) */
function parseSymbolCsv(raw) {
    if (!raw) return [];
    const items = Array.isArray(raw) ? raw : String(raw).split(',');
    const out = [];
    const seen = new Set();
    for (const item of items) {
        let s = String(item || '').trim().toUpperCase();
        if (!s) continue;
        if (!s.endsWith('USDT')) s += 'USDT';
        if (!/^[A-Z0-9]{2,24}USDT$/.test(s)) continue;
        if (EXCLUDED_SYMBOLS.has(s) || seen.has(s)) continue;
        seen.add(s);
        out.push(s);
    }
    return out.slice(0, 60);
}

function parseTimeframesCsv(raw) {
    if (!raw) return ['1m'];
    const parts = String(raw).split(',').map((s) => s.trim().toLowerCase());
    const out = [];
    for (const tf of parts) {
        if (VALID_TFS.includes(tf) && !out.includes(tf)) out.push(tf);
        if (out.length >= 2) break; // Maks 2 TF per cron agar eksekusi selalu < 2 detik
    }
    return out.length > 0 ? out : ['1m'];
}

function inferDashboardUrl(req, envUrl) {
    if (envUrl && /^https?:\/\//i.test(envUrl.trim())) {
        return envUrl.trim().replace(/\/+$/, '');
    }
    const host = String(req.headers['x-forwarded-host'] || req.headers.host || '').split(',')[0].trim();
    if (!host) return 'http://localhost:5173';
    const proto = /^(localhost|127\.0\.0\.1)/i.test(host) ? 'http' : 'https';
    return `${proto}://${host}`;
}

function extractRequestKey(req, urlObj) {
    const qKey = urlObj.searchParams.get('key') || urlObj.searchParams.get('secret') || '';
    if (qKey) return qKey;
    const hKey = req.headers['x-radar-key'];
    if (typeof hKey === 'string' && hKey) return hKey;
    const auth = req.headers.authorization || '';
    if (typeof auth === 'string' && auth.toLowerCase().startsWith('bearer ')) {
        return auth.slice(7).trim();
    }
    return '';
}

/** Evaluasi satu deret candle tertutup dengan pengecekan Cooldown mundur tahan Cold-Start. */
function evaluateStatelessClosedSeries(closedCandles, cfg, tf, nowSec, warmState = WARM_STATE) {
    if (!Array.isArray(closedCandles) || closedCandles.length < 36) return null;
    const M = closedCandles.length - 1;
    const lastBar = closedCandles[M];
    const tfSec = TF_SECONDS[tf] || 60;

    // Hanya proses candle yang baru saja tutup (maks ~2× durasi TF + toleransi antrean cron 60 dtk)
    const closeEpochSec = lastBar.time + tfSec;
    if (nowSec - closeEpochSec > Math.max(120, tfSec + 75)) {
        return null;
    }

    // 1. Cek kandidat langsung pada bar terakhir (M)
    let matched = null;
    const candNow = evaluateClimaxPole(closedCandles, cfg, { tf });
    if (candNow && !candNow.needsPlusOneConfirm) {
        matched = {
            ...candNow,
            triggerType: 'IMMEDIATE_WICK',
            signalTime: lastBar.time,
            currentPrice: lastBar.close,
        };
    }

    // 2. Bila bar terakhir bukan immediate, cek apakah bar M-1 adalah pending yang dikonfirmasi bar M (+1)
    if (!matched && closedCandles.length >= 37) {
        const candPrev = evaluateClimaxPole(closedCandles.slice(0, M), cfg, { tf });
        if (candPrev && candPrev.needsPlusOneConfirm) {
            const conf = checkPlusOneConfirmation(candPrev, lastBar);
            if (conf) matched = conf;
        }
    }

    if (!matched) return null;

    // 3. Cek Cooldown mundur secara Stateless di deret closedCandles (tahan cold-start container baru!)
    //    Tetap izinkan bypass bila sinyal baru mencetak ekstrem harga ≥ 1.5% lebih jauh (identik dgn climaxRadar.js!)
    const isNewExtremeBypass = (newSig, oldRefPrice) => {
        if (!(oldRefPrice > 0)) return false;
        if (newSig.side === 'SHORT' && newSig.invalidationPrice >= oldRefPrice * 1.015) return true;
        if (newSig.side === 'LONG' && newSig.invalidationPrice <= oldRefPrice * 0.985) return true;
        return false;
    };

    const cooldownBars = Math.max(1, Math.round(((cfg.cooldownMinutes || 15) * 60) / tfSec));
    const checkFrom = Math.max(35, M - cooldownBars);
    for (let k = checkFrom; k < M; k++) {
        // Jangan hitung bar M-1 yang memang baru saja jadi pasangan CONFIRM_PLUS_1 untuk bar M!
        if (matched.triggerType === 'CONFIRM_PLUS_1' && k === M - 1) continue;
        const sub = closedCandles.slice(0, k + 1);
        const pastCand = evaluateClimaxPole(sub, cfg, { tf });
        if (!pastCand || pastCand.side !== matched.side) continue;
        if (!pastCand.needsPlusOneConfirm) {
            if (!isNewExtremeBypass(matched, pastCand.invalidationPrice)) return null;
        } else if (k + 1 < M) {
            const pastConf = checkPlusOneConfirmation(pastCand, closedCandles[k + 1]);
            if (pastConf && pastConf.side === matched.side) {
                if (!isNewExtremeBypass(matched, pastConf.invalidationPrice)) return null;
            }
        }
    }

    // 4. Cek Warm Cache (anti dobel bila cron terpanggil 2x di menit yang sama)
    if (warmState) {
        const sigKey = `${cfg._symbol || ''}_${tf}_${matched.side}_${matched.signalTime}`;
        if (warmState.sentIds && warmState.sentIds.has(sigKey)) return null;
        const cdKey = `${cfg._symbol || ''}_${tf}_${matched.side}`;
        const prevEntry = warmState.cooldownMap ? warmState.cooldownMap.get(cdKey) : null;
        if (prevEntry && nowSec - prevEntry.atSec < (cfg.cooldownMinutes || 15) * 60) {
            if (!isNewExtremeBypass(matched, prevEntry.refExtreme)) return null;
        }
    }

    return matched;
}

/** Jalankan 1 siklus penuh pemindaian Cloud Radar (mudah di-unit-test dengan mock fetchImpl). */
async function runCloudRadarScan(opts = {}) {
    const fetchFn = opts.fetchImpl || fetch;
    const nowMs = opts.nowMs || Date.now();
    const nowSec = Math.floor(nowMs / 1000);
    const warm = opts.warmState || WARM_STATE;

    const botToken = String(opts.botToken || '').trim();
    const chatId = String(opts.chatId || '').trim();
    const favorites = parseSymbolCsv(opts.favorites);
    const favSet = new Set(favorites);
    const watchFavorites = opts.watchFavorites !== false;
    const watchTopMovers = opts.watchTopMovers !== false;
    const maxAutoCoins = clampNum(opts.maxAutoCoins, 5, 45, 25);
    const minQuoteVol = clampNum(opts.minQuoteVolume24h, 1000000, 500000000, 15000000);
    const timeframes = Array.isArray(opts.timeframes) && opts.timeframes.length ? opts.timeframes : ['1m'];

    const evalCfgBase = {
        enableShort: opts.enableShort !== false,
        enableLong: opts.enableLong !== false,
        timingMode: ['hybrid', 'immediate', 'confirm1'].includes(opts.timingMode) ? opts.timingMode : 'hybrid',
        minPolePct: clampNum(opts.minPolePct, 0.8, 15, 2.2),
        minRangeMult: clampNum(opts.minRangeMult, 1.5, 10, 2.8),
        minVolMult: clampNum(opts.minVolMult, 1.5, 15, 2.8),
        minRejectWickRatio: clampNum(opts.minRejectWickRatio, 0.1, 0.6, 0.25),
        cooldownMinutes: clampNum(opts.cooldownMinutes, 1, 180, 15),
        dashboardUrl: opts.dashboardUrl || 'http://localhost:5173',
    };

    // 1. Ambil 24hr Ticker (cache 3 menit di container hangat -> hemat 67% bandwidth & CPU JSON parse)
    let tickers = null;
    if (warm.tickerCache && warm.tickerCache.rows && nowMs - warm.tickerCache.at < 180000) {
        tickers = warm.tickerCache.rows;
    } else {
        const tRes = await fetchFn(`${BINANCE_REST_BASE}/fapi/v1/ticker/24hr`, {
            signal: AbortSignal.timeout(6000),
        });
        if (!tRes.ok) throw new Error(`Binance 24hr HTTP ${tRes.status}`);
        tickers = await tRes.json();
        if (warm.tickerCache) {
            warm.tickerCache = { at: nowMs, rows: tickers };
        }
    }

    const tickerMeta = new Map();
    const candidates = [];
    for (const row of Array.isArray(tickers) ? tickers : []) {
        const sym = row && row.symbol;
        if (!sym || typeof sym !== 'string' || !sym.endsWith('USDT') || EXCLUDED_SYMBOLS.has(sym)) continue;
        const qv = Number(row.quoteVolume || 0);
        const chg = Number(row.priceChangePercent || 0);
        if (!Number.isFinite(qv) || !Number.isFinite(chg) || !(Number(row.lastPrice) > 0)) continue;
        tickerMeta.set(sym, { change24hPct: chg, quoteVolume: qv });
        if (qv >= minQuoteVol) {
            const activityScore = Math.abs(chg) * 0.55 + Math.log10(Math.max(1, qv)) * 2.5;
            candidates.push({ sym, activityScore });
        }
    }
    candidates.sort((a, b) => b.activityScore - a.activityScore);

    const universe = [];
    if (watchFavorites) {
        for (const f of favorites) {
            if (!universe.includes(f)) universe.push(f);
        }
    }
    let autoAdded = 0;
    if (watchTopMovers) {
        for (const c of candidates) {
            if (autoAdded >= maxAutoCoins) break;
            if (favSet.has(c.sym) || universe.includes(c.sym)) continue;
            universe.push(c.sym);
            autoAdded++;
        }
    }

    const pairs = [];
    for (const sym of universe) {
        for (const tf of timeframes) {
            pairs.push({ sym, tf });
        }
    }

    // 2. Fetch candle per koin dalam batch paralel:
    //    - Cold-start: limit=75 (~10 KB)
    //    - Container hangat (sudah punya histori ≥50 bar & selisih ≤2 bar): CUKUP limit=4 (~0.5 KB — hemat 95% kuota!)
    const BATCH_SIZE = 12;
    const triggeredSignals = [];

    for (let i = 0; i < pairs.length; i += BATCH_SIZE) {
        const batch = pairs.slice(i, i + BATCH_SIZE);
        const batchResults = await Promise.all(
            batch.map(async ({ sym, tf }) => {
                try {
                    const bufKey = `${sym}|${tf}`;
                    const tfSec = TF_SECONDS[tf] || 60;
                    const cachedBuf = warm.klineBuffers ? warm.klineBuffers.get(bufKey) : null;
                    const canIncremental = Array.isArray(cachedBuf) &&
                        cachedBuf.length >= 50 &&
                        (nowSec - cachedBuf[cachedBuf.length - 1].time) <= tfSec * 3;
                    const fetchLimit = canIncremental ? 4 : 75;

                    const kRes = await fetchFn(
                        `${BINANCE_REST_BASE}/fapi/v1/klines?symbol=${sym}&interval=${tf}&limit=${fetchLimit}`,
                        { signal: AbortSignal.timeout(5000) }
                    );
                    if (!kRes.ok) return null;
                    const raw = await kRes.json();
                    if (!Array.isArray(raw) || raw.length === 0) return null;

                    const freshClosed = [];
                    for (const d of raw) {
                        const closeMs = Number(d[6]);
                        if (closeMs <= nowMs) {
                            freshClosed.push({
                                time: Math.floor(Number(d[0]) / 1000),
                                open: Number(d[1]),
                                high: Number(d[2]),
                                low: Number(d[3]),
                                close: Number(d[4]),
                                volume: Number(d[5]),
                                takerBuyVolume: Number(d[9]),
                            });
                        }
                    }

                    let closed;
                    if (canIncremental) {
                        const merged = cachedBuf.slice();
                        for (const fc of freshClosed) {
                            const lastIdx = merged.length - 1;
                            if (lastIdx >= 0 && merged[lastIdx].time === fc.time) {
                                merged[lastIdx] = fc;
                            } else if (lastIdx < 0 || fc.time > merged[lastIdx].time) {
                                merged.push(fc);
                            }
                        }
                        closed = merged.slice(-90);
                    } else {
                        closed = freshClosed;
                    }
                    if (warm.klineBuffers && closed.length >= 36) {
                        warm.klineBuffers.set(bufKey, closed);
                    }
                    if (closed.length < 36) return null;

                    const matched = evaluateStatelessClosedSeries(
                        closed,
                        { ...evalCfgBase, _symbol: sym },
                        tf,
                        nowSec,
                        warm
                    );
                    return matched ? { sym, tf, matched } : null;
                } catch (e) {
                    return null;
                }
            })
        );

        for (const item of batchResults) {
            if (item) triggeredSignals.push(item);
        }
    }

    // 3. Perkaya sinyal yang lolos dengan ΔOI (jika ada di warm cache) & kirim ke Bot Telegram
    let sentCount = 0;
    const summarySignals = [];

    for (const { sym, tf, matched } of triggeredSignals) {
        let oiDeltaPct = null;
        try {
            const oiRes = await fetchFn(`${BINANCE_REST_BASE}/fapi/v1/openInterest?symbol=${sym}`, {
                signal: AbortSignal.timeout(3000),
            });
            if (oiRes.ok) {
                const oiJson = await oiRes.json();
                const curOi = Number(oiJson && oiJson.openInterest);
                if (Number.isFinite(curOi) && curOi > 0 && warm.oiHistory) {
                    const arr = warm.oiHistory.get(sym) || [];
                    const ref = arr.find((x) => nowMs - x.tsMs >= 120000) || arr[0];
                    if (ref && ref.oi > 0) {
                        oiDeltaPct = +(((curOi - ref.oi) / ref.oi) * 100).toFixed(2);
                    }
                    arr.push({ tsMs: nowMs, oi: curOi });
                    while (arr.length > 8) arr.shift();
                    warm.oiHistory.set(sym, arr);
                }
            }
        } catch (e) {}

        const meta = tickerMeta.get(sym) || {};
        const extra = {
            isFavorite: favSet.has(sym),
            change24hPct: meta.change24hPct,
            oiDeltaPct,
            dashboardUrl: evalCfgBase.dashboardUrl,
        };
        const { score, grade } = scoreSignalGrade(matched, extra);
        const fullSig = {
            ...matched,
            symbol: sym,
            score,
            grade,
        };

        let sent = false;
        if (botToken && chatId) {
            const html = formatTelegramAlertHtml(fullSig, extra);
            const tgRes = await fetchFn(`https://api.telegram.org/bot${botToken}/sendMessage`, {
                method: 'POST',
                headers: { 'Content-Type': 'application/json' },
                body: JSON.stringify({
                    chat_id: chatId,
                    text: html,
                    parse_mode: 'HTML',
                    disable_web_page_preview: true,
                }),
                signal: AbortSignal.timeout(6000),
            });
            const tgData = await tgRes.json().catch(() => ({}));
            if (tgRes.ok && tgData && tgData.ok) {
                sent = true;
                sentCount++;
                const sigKey = `${sym}_${tf}_${matched.side}_${matched.signalTime}`;
                const cdKey = `${sym}_${tf}_${matched.side}`;
                if (warm.sentIds) {
                    warm.sentIds.add(sigKey);
                    if (warm.sentIds.size > 500) {
                        const first = warm.sentIds.values().next().value;
                        warm.sentIds.delete(first);
                    }
                }
                if (warm.cooldownMap) {
                    warm.cooldownMap.set(cdKey, { atSec: nowSec, refExtreme: fullSig.invalidationPrice });
                }
            } else {
                throw new Error(`Telegram menolak: ${(tgData && tgData.description) || `HTTP ${tgRes.status}`}`);
            }
        }

        summarySignals.push({
            symbol: sym,
            tf,
            side: fullSig.side,
            grade: fullSig.grade,
            movePct: fullSig.movePct,
            volMult: fullSig.volMult,
            sent,
        });
    }

    return {
        scanned: universe.length,
        favCount: watchFavorites ? favorites.length : 0,
        autoCount: autoAdded,
        matched: triggeredSignals.length,
        sent: sentCount,
        signals: summarySignals,
    };
}

module.exports = async function handler(req, res) {
    res.setHeader('Access-Control-Allow-Origin', req.headers.origin || '*');
    res.setHeader('Access-Control-Allow-Methods', 'GET, POST, OPTIONS');
    res.setHeader('Access-Control-Allow-Headers', 'Content-Type, Authorization, X-Radar-Key');
    if (req.method === 'OPTIONS') {
        res.statusCode = 204;
        res.end();
        return;
    }

    const startMs = Date.now();
    const expectedSecret = (process.env.RADAR_CRON_SECRET || process.env.CRON_SECRET || '').trim();
    const botToken = (process.env.TELEGRAM_BOT_TOKEN || '').trim();
    const chatId = (process.env.TELEGRAM_CHAT_ID || '').trim();

    if (!expectedSecret) {
        sendJson(res, 503, {
            ok: false,
            code: 'CRON_SECRET_MISSING',
            error: 'Env var RADAR_CRON_SECRET belum diisi di Vercel Settings -> Environment Variables.',
        });
        return;
    }

    const urlObj = new URL(req.url || '/api/radar-cron', 'http://localhost');
    const providedKey = extractRequestKey(req, urlObj);
    if (!timingSafeSecretMatch(expectedSecret, providedKey)) {
        sendJson(res, 401, {
            ok: false,
            code: 'UNAUTHORIZED',
            error: 'Key cron tidak cocok. Pastikan ?key= sesuai dengan RADAR_CRON_SECRET di Vercel.',
        });
        return;
    }

    if (!botToken || !chatId) {
        sendJson(res, 503, {
            ok: false,
            code: 'TELEGRAM_ENV_MISSING',
            error: 'Env var TELEGRAM_BOT_TOKEN atau TELEGRAM_CHAT_ID belum diisi di Vercel.',
        });
        return;
    }

    // Merge daftar favorit dari Env Var + Query `?favs=`
    const envFavs = parseSymbolCsv(process.env.RADAR_FAVORITES || '');
    const queryFavs = parseSymbolCsv(urlObj.searchParams.get('favs') || '');
    const mergedFavs = parseSymbolCsv([...queryFavs, ...envFavs]);
    const timeframes = parseTimeframesCsv(urlObj.searchParams.get('tf') || process.env.RADAR_TF || '1m');
    const dashboardUrl = inferDashboardUrl(req, process.env.RADAR_DASHBOARD_URL);

    // Mode Test Koneksi 1-Klik (`?test=1`): langsung kirim pesan uji ke Telegram!
    if (urlObj.searchParams.get('test') === '1') {
        try {
            const msg = [
                `☁️ <b>ANALYZER Cloud Radar 24/7 — Aktif!</b>`,
                ``,
                `• <b>Server:</b> Vercel Cloud (Singapura <code>sin1</code>)`,
                `• <b>Watchlist:</b> ⭐ Favorit (${mergedFavs.length}) + 🚀 Top ${urlObj.searchParams.get('auto') || 25} Movers`,
                `• <b>Timeframe:</b> ${timeframes.join(', ')}`,
                `• <b>Link Chart:</b> <a href="${dashboardUrl}">Buka Dashboard Vercel</a>`,
                ``,
                `<i>Tinggal tempel URL cron (tanpa &amp;test=1) ke cron-job.org dengan jadwal Every 1 minute!</i>`,
            ].join('\n');

            const tgRes = await fetch(`https://api.telegram.org/bot${botToken}/sendMessage`, {
                method: 'POST',
                headers: { 'Content-Type': 'application/json' },
                body: JSON.stringify({
                    chat_id: chatId,
                    text: msg,
                    parse_mode: 'HTML',
                    disable_web_page_preview: true,
                }),
                signal: AbortSignal.timeout(6000),
            });
            const tgData = await tgRes.json().catch(() => ({}));
            if (!tgRes.ok || !tgData.ok) {
                throw new Error(tgData.description || `Telegram HTTP ${tgRes.status}`);
            }
            sendJson(res, 200, {
                ok: true,
                mode: 'test',
                message: 'Pesan tes Cloud Radar 24/7 berhasil dikirim ke Telegram!',
                favCount: mergedFavs.length,
                dashboardUrl,
            });
        } catch (err) {
            sendJson(res, 500, { ok: false, error: err.message || 'Gagal kirim pesan tes Telegram' });
        }
        return;
    }

    try {
        const result = await runCloudRadarScan({
            botToken,
            chatId,
            favorites: mergedFavs,
            watchFavorites: urlObj.searchParams.get('watchFavs') !== '0',
            watchTopMovers: urlObj.searchParams.get('watchAuto') !== '0',
            maxAutoCoins: urlObj.searchParams.get('auto') || process.env.RADAR_MAX_AUTO || 25,
            timeframes,
            timingMode: urlObj.searchParams.get('timing') || process.env.RADAR_TIMING || 'hybrid',
            minPolePct: urlObj.searchParams.get('pole') || process.env.RADAR_MIN_POLE_PCT || 2.2,
            minVolMult: urlObj.searchParams.get('vol') || process.env.RADAR_MIN_VOL_MULT || 2.8,
            cooldownMinutes: urlObj.searchParams.get('cd') || process.env.RADAR_COOLDOWN_MIN || 15,
            enableShort: urlObj.searchParams.get('short') !== '0',
            enableLong: urlObj.searchParams.get('long') !== '0',
            dashboardUrl,
        });

        sendJson(res, 200, {
            ok: true,
            ...result,
            durationMs: Date.now() - startMs,
        });
    } catch (err) {
        sendJson(res, 500, {
            ok: false,
            error: err.message || 'Gagal menjalankan scan Cloud Radar',
            durationMs: Date.now() - startMs,
        });
    }
}
