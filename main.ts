// PNG Squeeze entry: pure-JS lossless PNG recompressor.
// Per image: colour-type / palette reduction, per-row filter screen (zlib6),
// then optimal-parse DEFLATE (hash-chain LZ77 + shortest-path DP, entropy cost
// model, iterative refinement, dynamic Huffman, block split). Deterministic:
// every setting is a function of the input bytes; no clock, no randomness.
// Node 22 runs `node /bot/main.ts`; reads /input/<id>/image.png (or
// MAKEFUN_INPUT_DIR), writes /output/<id>/image.png (or MAKEFUN_OUTPUT_DIR).
import { mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateRawSync, deflateSync, inflateSync } from 'node:zlib';

// ---------- CRC32 / Adler32 ----------
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) { let c = n; for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1; t[n] = c; }
  return t;
})();
function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------- PNG chunks ----------
const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, d] of chunks) size += 12 + d.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let k = 0; k < 4; k++) out[at + 4 + k] = type.charCodeAt(k);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width); v.setUint32(4, height);
  d[8] = 8; d[9] = colourType;
  return d;
}
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function decodePng(bytes) {
  if (bytes.length < 8 || SIGNATURE.some((b, i) => bytes[i] !== b)) throw new Error('bad signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, header = null, palette = null, trns = null;
  const idat = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), colourType: data[9] };
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
  }
  if (!header) throw new Error('no IHDR');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride, p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) { for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0); }
    else if (ft === 2) { for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0); }
    else if (ft === 3) { for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1); }
    else { for (let i = 0; i < stride; i++) { const a = i >= bpp ? samples[o + i - bpp] : 0; const b = y > 0 ? samples[p + i] : 0; const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0; samples[o + i] = raw[src + i] + paeth(a, b, c); } }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) { const g = samples[i]; rgba[d] = rgba[d + 1] = rgba[d + 2] = g; rgba[d + 3] = g === key ? 0 : 255; }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) { rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s]; rgba[d + 3] = samples[s + 1]; }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3]; lut[e * 4 + 1] = palette[e * 3 + 1]; lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) { const e = samples[i]; rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3]; }
  }
  return { width, height, rgba };
}

// ---------- image analysis / forms ----------
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) { if (counts.size === 256) many = true; else counts.set(c, 1); }
      else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
  });
  return { opaque, grey, colours };
}
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v; else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [['count', [0]], ['luminance', [0, 'minsum']]]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 1, 2, 4, 'minsum', 'pairs'] });
  return forms;
}

// ---------- filters ----------
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) { for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0); }
  else if (type === 2) { for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]); }
  else if (type === 3) { for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1); }
  else { for (let i = 0; i < n; i++) { const a = i >= bpp ? cur[i - bpp] : 0; const b = prev === null ? 0 : prev[i]; const c = prev !== null && i >= bpp ? prev[i - bpp] : 0; out[i] = cur[i] - paeth(a, b, c); } }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t]);
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t]);
      else {
        cost = 0; stamp++;
        for (let i = 1; i < stride; i++) { const pair = (trial[t][i - 1] << 8) | trial[t][i]; if (seen[pair] !== stamp) { seen[pair] = stamp; cost++; } }
      }
      if (cost < best) { best = cost; type = t; }
    }
    raw[at] = type;
    raw.set(trial[type], at + 1);
  }
  return raw;
}

// ---------- optimal DEFLATE ----------
// Hash-chain LZ77 + shortest-path DP (zopfli-style), entropy cost model,
// iterative refinement, dynamic Huffman, block split.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LEN_IDX = new Uint8Array(259);
for (let s = 0; s < 29; s++) { const b = LEN_BASE[s], e = s === 28 ? 258 : LEN_BASE[s + 1] - 1; for (let l = b; l <= e; l++) LEN_IDX[l] = s; }
function distSym(d) { let s = 0; while (s < 29 && d >= DIST_BASE[s + 1]) s++; return s; }
// DP lengths: every length 3..32 plus the max of each longer length-symbol bucket.
const L43 = [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
function fixedCosts() {
  const lit = new Float64Array(288), dist = new Float64Array(30);
  for (let i = 0; i < 144; i++) lit[i] = 8;
  for (let i = 144; i < 256; i++) lit[i] = 9;
  for (let i = 256; i < 280; i++) lit[i] = 7;
  for (let i = 280; i < 288; i++) lit[i] = 8;
  for (let s = 0; s < 30; s++) dist[s] = 5;
  return { lit, dist };
}
function entropyCosts(lf, df) {
  const lit = new Float64Array(288), dist = new Float64Array(30);
  let tot = 0; for (const f of lf) tot += f;
  const lt = Math.log2(Math.max(1, tot));
  for (let i = 0; i < 288; i++) lit[i] = lf[i] > 0 ? lt - Math.log2(lf[i]) : lt;
  let totD = 0; for (const f of df) totD += f;
  const dt = Math.log2(Math.max(1, totD));
  for (let i = 0; i < 30; i++) dist[i] = df[i] > 0 ? dt - Math.log2(df[i]) : dt;
  return { lit, dist };
}
function parseDP(data, litCost, distCost, chain4, chain3) {
  const n = data.length;
  const buf = data.byteOffset === 0 ? data : data.slice();
  const padded = new Uint8Array(n + 8); padded.set(buf);
  const u32 = new Uint32Array(padded.buffer);
  const wordAt = (p) => { const w = p >> 2, s = (p & 3) * 8; return s === 0 ? u32[w] : ((u32[w] >>> s) | (u32[w + 1] << (32 - s))); };
  const run = new Uint16Array(n + 1);
  for (let i = n - 1; i >= 0; i--) run[i] = (i + 1 < n && padded[i] === padded[i + 1]) ? Math.min(1000, run[i + 1] + 1) : 1;
  // Dual-hash CSR buckets: hash4 (18-bit, 4-byte) finds len>=4 matches with
  // ~8x shallower buckets than hash3; hash3 (15-bit, 3-byte) runs only when
  // no len>=4 match exists, to find a len-3. Positions are grouped
  // contiguously per hash (increasing order); a per-bucket inserted-count
  // makes the walk a backwards scan over contiguous memory.
  const H3N = 32768, H4N = 262144;
  const h3 = new Uint16Array(n), h4 = new Uint32Array(n);
  const c3 = new Int32Array(H3N), c4 = new Int32Array(H4N);
  for (let p = 0; p + 2 < n; p++) { const a = (((padded[p] << 10) ^ (padded[p + 1] << 5) ^ padded[p + 2]) & 0x7fff); h3[p] = a; c3[a]++; }
  for (let p = 0; p + 3 < n; p++) { const b = ((((padded[p] * 31 + padded[p + 1]) * 31 + padded[p + 2]) * 31 + padded[p + 3]) & 0x3ffff); h4[p] = b; c4[b]++; }
  const s3 = new Int32Array(H3N + 1), s4 = new Int32Array(H4N + 1);
  for (let h = 0; h < H3N; h++) s3[h + 1] = s3[h] + c3[h];
  for (let h = 0; h < H4N; h++) s4[h + 1] = s4[h] + c4[h];
  const pos3 = new Int32Array(n), pos4 = new Int32Array(n);
  const f3 = new Int32Array(H3N), f4 = new Int32Array(H4N);
  for (let p = 0; p + 2 < n; p++) { const a = h3[p]; pos3[s3[a] + f3[a]++] = p; }
  for (let p = 0; p + 3 < n; p++) { const b = h4[p]; pos4[s4[b] + f4[b]++] = p; }
  const ins3 = new Int32Array(H3N), ins4 = new Int32Array(H4N);
  const costs = new Float64Array(n + 1).fill(Infinity); costs[0] = 0;
  const lenArr = new Uint16Array(n + 1);
  const distArr = new Uint16Array(n + 1);
  const lenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) { const s = LEN_IDX[l]; lenCost[l] = litCost[257 + s] + LEN_EXTRA[s]; }
  const distCostFull = new Float64Array(30);
  for (let s = 0; s < 30; s++) distCostFull[s] = distCost[s] + DIST_EXTRA[s];
  let minLenCost = Infinity; for (let l = 3; l <= 258; l++) if (lenCost[l] < minLenCost) minLenCost = lenCost[l];
  let minDistCost = Infinity; for (let s = 0; s < 30; s++) if (distCostFull[s] < minDistCost) minDistCost = distCostFull[s];
  const mincost = minLenCost + minDistCost;
  const sublen = new Uint16Array(259);
  const matchCost258 = lenCost[258] + distCostFull[0];
  let i = 0;
  while (i < n) {
    const j = i, cj = costs[j];
    if (run[i] > 516 && i > 259 && i + 517 < n && run[i - 258] > 258) {
      const base = i;
      for (let k = 0; k < 258; k++) {
        const jj = base + k;
        const nc = costs[jj] + matchCost258;
        if (nc < costs[jj + 258]) { costs[jj + 258] = nc; lenArr[jj + 258] = 258; distArr[jj + 258] = 1; }
        ins3[h3[jj]]++; if (jj + 3 < n) ins4[h4[jj]]++;
      }
      i = base + 258;
      continue;
    }
    const lc = cj + litCost[padded[i]];
    if (lc < costs[j + 1]) { costs[j + 1] = lc; lenArr[j + 1] = 1; }
    if (i + 3 <= n) {
      const limit = Math.min(258, n - i);
      let bestLen = 1, bestDist = 0;
      if (i + 4 <= n) {
        let bi = s4[h4[i]] + ins4[h4[i]] - 1; const bEnd = s4[h4[i]]; let ch = chain4;
        while (bi >= bEnd && ch-- > 0) {
          const cand = pos4[bi--];
          const dist = i - cand; if (dist > 32768) break;
          let curLen = 0;
          if (bestLen < limit && padded[cand + bestLen] === padded[i + bestLen]) {
            let len = 0;
            if (padded[cand] === padded[i]) len = Math.min(run[i], run[cand], limit);
            while (len + 4 <= limit && wordAt(cand + len) === wordAt(i + len)) len += 4;
            while (len < limit && padded[cand + len] === padded[i + len]) len++;
            curLen = len;
          }
          if (curLen > bestLen) {
            for (let k = bestLen + 1; k <= curLen; k++) sublen[k] = dist;
            bestLen = curLen; bestDist = dist;
            if (curLen >= limit) break;
          }
        }
      }
      if (bestLen < 4) {
        let bi = s3[h3[i]] + ins3[h3[i]] - 1; const bEnd = s3[h3[i]]; let ch = chain3;
        while (bi >= bEnd && ch-- > 0) {
          const cand = pos3[bi--];
          const dist = i - cand; if (dist > 32768) break;
          let curLen = 0;
          if (padded[cand] === padded[i]) {
            let len = 0;
            while (len < limit && padded[cand + len] === padded[i + len]) len++;
            curLen = len;
          }
          if (curLen > bestLen) {
            for (let k = bestLen + 1; k <= curLen; k++) sublen[k] = dist;
            bestLen = curLen; bestDist = dist;
            if (curLen >= limit) break;
          }
        }
      }
      if (bestLen >= 3) {
        const minadd = cj + mincost;
        for (let k = 0; k < L43.length; k++) {
          const L = L43[k]; if (L > bestLen) break;
          if (costs[j + L] <= minadd) continue;
          const nc = cj + lenCost[L] + distCostFull[distSym(sublen[L])];
          if (nc < costs[j + L]) { costs[j + L] = nc; lenArr[j + L] = L; distArr[j + L] = sublen[L]; }
        }
        if (bestLen > 3 && !L43.includes(bestLen)) {
          const nc = cj + lenCost[bestLen] + distCostFull[distSym(sublen[bestLen])];
          if (nc < costs[j + bestLen]) { costs[j + bestLen] = nc; lenArr[j + bestLen] = bestLen; distArr[j + bestLen] = sublen[bestLen]; }
        }
      }
      ins3[h3[i]]++; if (i + 4 <= n) ins4[h4[i]]++;
    }
    i++;
  }
  return { choice: lenArr, distArr, cost: costs[n] };
}
function tokensOf(data, lenArr, distArr) {
  const toks = []; let e = data.length;
  while (e > 0) { const L = lenArr[e]; if (L === 1) { toks.push(data[e - 1]); e--; } else { toks.push([L, distArr[e]]); e -= L; } }
  toks.reverse(); return toks;
}
function freqOf(toks) {
  const lf = new Uint32Array(288), df = new Uint32Array(30);
  for (const t of toks) { if (typeof t === 'number') lf[t]++; else { lf[257 + LEN_IDX[t[0]]]++; df[distSym(t[1])]++; } }
  lf[256] = 1; return { lf, df };
}
function huffLengths(freq, maxBits = 15) {
  const n = freq.length;
  // Build a Huffman tree for the given frequencies and return its code
  // lengths. If the tree is deeper than maxBits, flatten the frequencies
  // (halving the dynamic range) and rebuild: a flatter distribution gives
  // a shallower tree, and the rebuilt tree is always a complete prefix
  // code (Kraft sum exactly 1), so the emitted stream is always valid.
  // (The old zlib-style overflow fix could leave the code oversubscribed
  // when overflowed codes were deeper than maxBits+1, which produced an
  // "invalid literal/lengths set" stream on some images.)
  let cur = freq;
  for (;;) {
    const lens = new Uint8Array(n);
    const idx = []; for (let s = 0; s < n; s++) if (cur[s] > 0) idx.push(s);
    if (idx.length === 0) return lens;
    if (idx.length === 1) { lens[idx[0]] = 1; return lens; }
    idx.sort((a, b) => cur[a] - cur[b] || a - b);
    const nodes = [];
    for (const s of idx) nodes.push({ f: cur[s], sym: s, left: -1, right: -1 });
    const q1 = idx.map((s, i) => i); const q2 = []; let p1 = 0, p2 = 0;
    const take = () => { if (p2 >= q2.length || (p1 < q1.length && nodes[q1[p1]].f <= nodes[q2[p2]].f)) return q1[p1++]; return q2[p2++]; };
    while (q1.length - p1 + q2.length - p2 > 1) {
      const a = take(), b = take();
      nodes.push({ f: nodes[a].f + nodes[b].f, sym: -1, left: a, right: b });
      q2.push(nodes.length - 1);
    }
    const root = q2.length ? q2[q2.length - 1] : q1[q1.length - 1];
    const stack = [[root, 0]];
    while (stack.length) { const [nd, d] = stack.pop(); const node = nodes[nd]; if (node.sym >= 0) lens[node.sym] = d; else { stack.push([node.left, d + 1]); stack.push([node.right, d + 1]); } }
    let maxLen = 0; for (const l of lens) if (l > maxLen) maxLen = l;
    if (maxLen <= maxBits) return lens;
    const next = new Uint32Array(n);
    for (let s = 0; s < n; s++) next[s] = cur[s] > 0 ? 1 + Math.floor(cur[s] / 2) : 0;
    cur = next;
  }
}
function canon(lens) {
  const max = Math.max(...lens); const bl = new Uint32Array(max + 1);
  for (const l of lens) if (l > 0) bl[l]++;
  const next = new Uint32Array(max + 1); let code = 0;
  for (let b = 1; b <= max; b++) { code = (code + bl[b - 1]) << 1; next[b] = code; }
  const out = new Uint32Array(lens.length);
  for (let s = 0; s < lens.length; s++) if (lens[s] > 0) out[s] = next[lens[s]]++;
  return out;
}
class BitWriter {
  constructor() { this.out = []; this.bitbuf = 0; this.bitcnt = 0; }
  putBits(v, n) { this.bitbuf |= (v << this.bitcnt); this.bitcnt += n; while (this.bitcnt >= 8) { this.out.push(this.bitbuf & 0xff); this.bitbuf >>>= 8; this.bitcnt -= 8; } }
  putCode(code, len) { for (let k = len - 1; k >= 0; k--) this.putBits((code >> k) & 1, 1); }
  finish() { if (this.bitcnt > 0) this.out.push(this.bitbuf & 0xff); return Buffer.from(this.out); }
}
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
function emitDynamicInto(w, toks, litLens, distLens, isLast) {
  w.putBits(isLast ? 1 : 0, 1); w.putBits(2, 2);
  let hlit = 286; while (hlit > 257 && litLens[hlit - 1] === 0) hlit--;
  let hdist = 30; while (hdist > 1 && distLens[hdist - 1] === 0) hdist--;
  const all = [...litLens.slice(0, hlit), ...distLens.slice(0, hdist)];
  const clItems = [];
  let i = 0;
  while (i < all.length) {
    const v = all[i]; let run = 1; while (i + run < all.length && all[i + run] === v) run++;
    const totalRun = run;
    if (v === 0) {
      let r = run;
      while (r >= 11) { const take = Math.min(r, 138); clItems.push([18, 7, take - 11]); r -= take; }
      if (r >= 3) { clItems.push([17, 3, r - 3]); r = 0; }
      while (r > 0) { clItems.push([0, 0, 0]); r--; }
    } else {
      clItems.push([v, 0, 0]); run--;
      while (run >= 3) { const take = Math.min(run, 6); clItems.push([16, 2, take - 3]); run -= take; }
      while (run > 0) { clItems.push([v, 0, 0]); run--; }
    }
    i += totalRun;
  }
  const clFreq = new Uint32Array(19);
  for (const [s] of clItems) clFreq[s]++;
  const clLens = huffLengths(clFreq, 7);
  let hclen = 19; while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
  w.putBits(hlit - 257, 5); w.putBits(hdist - 1, 5); w.putBits(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) w.putBits(clLens[CL_ORDER[k]], 3);
  const clCode = canon(clLens);
  for (const [s, eb, ev] of clItems) { w.putCode(clCode[s], clLens[s]); if (eb) w.putBits(ev, eb); }
  const litCode = canon(litLens), distCode = canon(distLens);
  for (const t of toks) {
    if (typeof t === 'number') w.putCode(litCode[t], litLens[t]);
    else {
      const [len, dist] = t; const s = LEN_IDX[len];
      w.putCode(litCode[257 + s], litLens[257 + s]);
      const eb = LEN_EXTRA[s]; if (eb) w.putBits(len - LEN_BASE[s], eb);
      const ds = distSym(dist); w.putCode(distCode[ds], distLens[ds]);
      const ed = DIST_EXTRA[ds]; if (ed) w.putBits(dist - DIST_BASE[ds], ed);
    }
  }
  w.putCode(litCode[256], litLens[256]);
  return w;
}
function emitTokensSplit(toks, dataLen, nblocks) {
  // Split token stream at uniform input-byte positions; each block gets its own Huffman.
  const pos = []; let p = 0;
  for (const t of toks) { pos.push(p); p += typeof t === 'number' ? 1 : t[0]; }
  const bounds = [0];
  for (let b = 1; b < nblocks; b++) {
    const target = Math.floor(dataLen * b / nblocks);
    let bi = 0; while (bi < toks.length && pos[bi] < target) bi++;
    bounds.push(bi);
  }
  bounds.push(toks.length);
  const w = new BitWriter();
  for (let b = 0; b < nblocks; b++) {
    const seg = toks.slice(bounds[b], bounds[b + 1]);
    const { lf, df } = freqOf(seg);
    const ll = huffLengths(lf, 15), dl = huffLengths(df, 15);
    emitDynamicInto(w, seg, ll, dl, b === nblocks - 1);
  }
  return w.finish();
}
// Hash3-only CSR parse (for 1-byte/sample data: palette and grey). The
// 4-byte hash is a poor fit there because palette indices / grey values have
// few distinct 4-byte patterns, so hash4 buckets are extremely deep and a
// cap misses the best matches. Hash3 with a large cap is better for them.
function parseDPHash3(data, litCost, distCost, chainCap) {
  const n = data.length;
  const buf = data.byteOffset === 0 ? data : data.slice();
  const padded = new Uint8Array(n + 8); padded.set(buf);
  const u32 = new Uint32Array(padded.buffer);
  const wordAt = (p) => { const w = p >> 2, s = (p & 3) * 8; return s === 0 ? u32[w] : ((u32[w] >>> s) | (u32[w + 1] << (32 - s))); };
  const run = new Uint16Array(n + 1);
  for (let i = n - 1; i >= 0; i--) run[i] = (i + 1 < n && padded[i] === padded[i + 1]) ? Math.min(1000, run[i + 1] + 1) : 1;
  const HASHN = 32768;
  const bucketHash = new Uint16Array(n);
  const bucketCount = new Int32Array(HASHN);
  for (let p = 0; p + 2 < n; p++) { const h = (((padded[p] << 10) ^ (padded[p + 1] << 5) ^ padded[p + 2]) & 0x7fff); bucketHash[p] = h; bucketCount[h]++; }
  const bucketStart = new Int32Array(HASHN + 1);
  for (let h = 0; h < HASHN; h++) bucketStart[h + 1] = bucketStart[h] + bucketCount[h];
  const bucketPos = new Int32Array(n);
  const bucketFill = new Int32Array(HASHN);
  for (let p = 0; p + 2 < n; p++) { const h = bucketHash[p]; bucketPos[bucketStart[h] + bucketFill[h]++] = p; }
  const bucketInserted = new Int32Array(HASHN);
  const costs = new Float64Array(n + 1).fill(Infinity); costs[0] = 0;
  const lenArr = new Uint16Array(n + 1);
  const distArr = new Uint16Array(n + 1);
  const lenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) { const s = LEN_IDX[l]; lenCost[l] = litCost[257 + s] + LEN_EXTRA[s]; }
  const distCostFull = new Float64Array(30);
  for (let s = 0; s < 30; s++) distCostFull[s] = distCost[s] + DIST_EXTRA[s];
  let minLenCost = Infinity; for (let l = 3; l <= 258; l++) if (lenCost[l] < minLenCost) minLenCost = lenCost[l];
  let minDistCost = Infinity; for (let s = 0; s < 30; s++) if (distCostFull[s] < minDistCost) minDistCost = distCostFull[s];
  const mincost = minLenCost + minDistCost;
  const sublen = new Uint16Array(259);
  const matchCost258 = lenCost[258] + distCostFull[0];
  let i = 0;
  while (i < n) {
    const j = i, cj = costs[j];
    if (run[i] > 516 && i > 259 && i + 517 < n && run[i - 258] > 258) {
      const base = i;
      for (let k = 0; k < 258; k++) {
        const jj = base + k;
        const nc = costs[jj] + matchCost258;
        if (nc < costs[jj + 258]) { costs[jj + 258] = nc; lenArr[jj + 258] = 258; distArr[jj + 258] = 1; }
        bucketInserted[bucketHash[jj]]++;
      }
      i = base + 258;
      continue;
    }
    const lc = cj + litCost[padded[i]];
    if (lc < costs[j + 1]) { costs[j + 1] = lc; lenArr[j + 1] = 1; }
    if (i + 3 <= n) {
      const h = bucketHash[i];
      let bestLen = 1, bestDist = 0;
      const limit = Math.min(258, n - i);
      let bi = bucketStart[h] + bucketInserted[h] - 1; const bEnd = bucketStart[h];
      let chain = chainCap;
      while (bi >= bEnd && chain-- > 0) {
        const cand = bucketPos[bi--];
        const dist = i - cand; if (dist > 32768) break;
        let curLen = 0;
        if (bestLen < limit && padded[cand + bestLen] === padded[i + bestLen]) {
          let len = 0;
          if (padded[cand] === padded[i]) len = Math.min(run[i], run[cand], limit);
          while (len + 4 <= limit && wordAt(cand + len) === wordAt(i + len)) len += 4;
          while (len < limit && padded[cand + len] === padded[i + len]) len++;
          curLen = len;
        }
        if (curLen > bestLen) {
          for (let k = bestLen + 1; k <= curLen; k++) sublen[k] = dist;
          bestLen = curLen; bestDist = dist;
          if (curLen >= limit) break;
        }
      }
      if (bestLen >= 3) {
        const minadd = cj + mincost;
        for (let k = 0; k < L43.length; k++) {
          const L = L43[k]; if (L > bestLen) break;
          if (costs[j + L] <= minadd) continue;
          const nc = cj + lenCost[L] + distCostFull[distSym(sublen[L])];
          if (nc < costs[j + L]) { costs[j + L] = nc; lenArr[j + L] = L; distArr[j + L] = sublen[L]; }
        }
        if (bestLen > 3 && !L43.includes(bestLen)) {
          const nc = cj + lenCost[bestLen] + distCostFull[distSym(sublen[bestLen])];
          if (nc < costs[j + bestLen]) { costs[j + bestLen] = nc; lenArr[j + bestLen] = bestLen; distArr[j + bestLen] = sublen[bestLen]; }
        }
      }
      bucketInserted[h]++;
    }
    i++;
  }
  return { choice: lenArr, distArr, cost: costs[n] };
}
function deflateOptimal(data, chain4, chain3, iterations, chain4Second = chain4) {
  let { lit, dist } = fixedCosts();
  let best = null;
  for (let it = 0; it < iterations; it++) {
    // Later iterations may use a cheaper chain: the entropy model from
    // iteration 1 is what matters, and a cheaper 2nd parse still beats a
    // 1-iteration (fixed-costs) parse on bimodal (alpha) data.
    const c4 = it === 0 ? chain4 : chain4Second;
    const res = parseDP(data, lit, dist, c4, chain3);
    const toks = tokensOf(data, res.choice, res.distArr);
    const { lf, df } = freqOf(toks);
    const bytes = emitTokensSplit(toks, data.length, 6);
    if (best === null || bytes.length < best.length) best = bytes;
    ({ lit, dist } = entropyCosts(lf, df));
  }
  return best;
}
function deflateOptimalHash3(data, chainCap, iterations, chainCapSecond = chainCap) {
  let { lit, dist } = fixedCosts();
  let best = null;
  for (let it = 0; it < iterations; it++) {
    const res = parseDPHash3(data, lit, dist, it === 0 ? chainCap : chainCapSecond);
    const toks = tokensOf(data, res.choice, res.distArr);
    const { lf, df } = freqOf(toks);
    const bytes = emitTokensSplit(toks, data.length, 6);
    if (best === null || bytes.length < best.length) best = bytes;
    ({ lit, dist } = entropyCosts(lf, df));
  }
  return best;
}
function zlibWrap(rawDeflate, raw) {
  const out = new Uint8Array(2 + rawDeflate.length + 4);
  out[0] = 0x78; out[1] = 0xda;
  out.set(rawDeflate, 2);
  new DataView(out.buffer).setUint32(2 + rawDeflate.length, adler32(raw));
  return out;
}

// ---------- per-image compression ----------
// Phase 1 (screen): zlib-6 winner over all forms/filters.
function screenImage(rgba, width, height) {
  const forms = formsOf(rgba);
  const SCREEN = { level: 6, memLevel: 8 };
  let best = null;
  for (const form of forms) {
    const chunks = (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0) + 37;
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const z = deflateSync(data, SCREEN).length;
      if (best === null || z + chunks < best.bytes) best = { form, data, bytes: z + chunks };
    }
  }
  return best;
}
// Phase 2 (optimal deflate on the screen winner; keep whichever stream is
// smaller). Time allocation is deterministic (no clock): 1-byte data
// (palette/grey) always gets 2 iterations with a cheap first parse
// (iteration 1 only feeds the entropy model) and a full second parse.
// Multi-byte data gets a 2nd iteration only when the caller flags it:
// the 2nd iteration gains a near-constant ~10-26 pts per image whatever
// its size, but its time cost grows with content complexity, so huge
// screen winners (>300k) are excluded and at most 2 images per set get
// one (see main). Matcher: 1-byte data uses hash3-CSR with a large cap;
// multi-byte data uses dual-hash.
function finishImage(best, width, height, secondIter) {
  let opt;
  if (best.form.bpp === 1) {
    // 1-byte data is very cap-sensitive in the SECOND parse (best matches
    // sit deep in the chain); the FIRST parse only feeds the entropy model,
    // so a cheap cap 256 there is ~free in bytes (~+15B) and saves ~1s per
    // image. Large grey images keep second cap 512: 1024 costs +1.7s there
    // for only -417B.
    const cap2 = best.form.colourType === 0 && best.bytes > 100000 ? 512 : 1024;
    opt = deflateOptimalHash3(best.data, 256, 2, cap2);
  } else {
    if (secondIter) opt = deflateOptimal(best.data, 8, 32, 2, 192);
    else opt = deflateOptimal(best.data, 256, 32, 1);
  }
  // Fallback safety net (optimal should always win; level 6 is ~2x faster
  // than level 9 and within ~1% of it, so it is the cheap safe comparison).
  const z9 = deflateRawSync(best.data, { level: 6, memLevel: 8 });
  const rawDeflate = opt.length <= z9.length ? opt : z9;
  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', zlibWrap(rawDeflate, best.data)]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------- main ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const jobs = [];
for (const id of ids) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  jobs.push({ id, width: image.width, height: image.height, best: screenImage(image.rgba, image.width, image.height) });
}
// Second-iteration budget for multi-byte images: only for screen winners
// in (100k, 300k]. Below 100k the gain is small in bytes; above 300k the
// parse is slow (deep hash buckets) while the points gain stays
// ~constant, so those are the worst value. Smallest first: same points
// for less time. Big sets leave less wall headroom (their base parse is
// slower), so a set totalling >900k screen bytes gets only 1 second
// iteration, otherwise 2. Ties break by id (deterministic).
const totalBytes = jobs.reduce((s, j) => s + j.best.bytes, 0);
const maxSecond = totalBytes > 900000 ? 1 : 2;
const cands = jobs
  .filter((j) => j.best.form.bpp > 1 && j.best.bytes > 100000 && j.best.bytes <= 300000)
  .sort((a, b) => a.best.bytes - b.best.bytes || (a.id < b.id ? -1 : 1));
const secondIter = new Set(cands.slice(0, maxSecond).map((j) => j.id));
for (const job of jobs) {
  const out = finishImage(job.best, job.width, job.height, secondIter.has(job.id));
  mkdirSync(join(O, job.id), { recursive: true });
  writeFileSync(join(O, job.id, 'image.png'), out);
}
