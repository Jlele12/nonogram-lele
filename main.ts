// LineProp: a 2-colour nonogram solver.
//
// Every line (row or column) is solved exactly by a two-sided dynamic program
// over block placements: it decides, cell by cell, whether some placement can
// fill it and whether some placement can leave it empty. Forced cells are
// mirrored into the crossing line and propagated to a fixpoint. What is left
// is resolved by deterministic backtracking search: branch on the line with
// the fewest remaining placements (enumerating all of them when that is
// cheap), otherwise on the cell of that line whose "filled" and "empty"
// placement counts are most balanced - both counts come from the same DP, so
// no trial propagation is needed.
//
// Reads /input/<id>/puzzle.txt and writes /output/<id>/solution.txt.
// puzzle.txt: "width height", then height row-clue lines, then width column
// clue lines, each a space-separated list of block lengths.
//
// Determinism: no clock, no randomness; identical input gives byte-identical
// output. A fixed work-unit budget bounds the worst case. Local run on the
// practice set:
//   mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

type Line = {
  clues: number[];
  cells: Int8Array;
  k: number;
  n: number;
  pre: Uint8Array;
  suf: Uint8Array;
  ecount: Int32Array;
  diff: Int16Array;
  fpre: Float64Array;
  fsuf: Float64Array;
  fill: Float64Array;
};

function parsePuzzle(text: string) {
  const lines = text.split('\n').map((l) => l.trim()).filter((l) => l.length > 0);
  const head = lines[0]!.split(/\s+/).map(Number);
  const width = head[0]!, height = head[1]!;
  const clue = (l: string) =>
    l.split(/\s+/).filter((s) => s.length > 0).map(Number).filter((v) => Number.isFinite(v) && v > 0);
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  if (rows.length !== height || cols.length !== width) throw new Error('clue count mismatch');
  return { width, height, rows, cols };
}

function makeLine(clues: number[], len: number): Line {
  const k = clues.length;
  const W = len + 1, K = k + 1, sz = W * K;
  return {
    clues, cells: new Int8Array(len).fill(UNKNOWN), k, n: len,
    pre: new Uint8Array(sz),
    suf: new Uint8Array(sz),
    ecount: new Int32Array(len + 1),
    diff: new Int16Array(len + 1),
    fpre: new Float64Array(sz),
    fsuf: new Float64Array(sz),
    fill: new Float64Array(len),
  };
}

// Work-unit counter (deterministic effort bound: no clock anywhere).
let work = 0;
const WORK_LIMIT = +(process.env.DFS_WORK_LIMIT ?? 600_000);

// Line solver. Returns -1 contradiction, 1 changed, 0 unchanged. Every forced
// cell is written directly; the caller must mirror it into the crossing line.
function solveLine(line: Line): number {
  work++;
  const { cells, clues, n, k, pre, suf, ecount, diff } = line;
  const W = k + 1;
  ecount[0] = 0;
  for (let i = 0; i < n; i++) ecount[i + 1] = ecount[i]! + (cells[i] === EMPTY ? 1 : 0);
  const spanOk = (s: number, e: number) => ecount[e] === ecount[s];
  pre.fill(0);
  suf.fill(0);
  // suf[i][j]: cells [i,n) laid out with blocks [j,k); "ready" state: cell i-1
  // is empty (or i==0), so the next block may start at i without extra checks.
  suf[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    if (i > 0 && cells[i - 1] === FILLED) continue; // ready state needs cell i-1 empty
    for (let j = k; j >= 0; j--) {
      let v = 0;
      if (cells[i] !== FILLED && suf[(i + 1) * W + j]) v = 1;
      if (!v && j < k) {
        const b = clues[j]!;
        const e = i + b;
        if (e <= n && spanOk(i, e)) {
          if (e === n) { if (j + 1 === k) v = 1; }
          else if (cells[e] !== FILLED && suf[(e + 1) * W + (j + 1)]) v = 1;
        }
      }
      suf[i * W + j] = v;
    }
  }
  if (!suf[0]) return -1;
  // pre[i][j]: cells [0,i) laid out with blocks [0,j); ready at i.
  pre[0] = 1;
  for (let i = 0; i < n; i++) {
    if (i > 0 && cells[i - 1] === FILLED) continue; // ready state needs cell i-1 empty
    for (let j = 0; j <= k; j++) {
      if (!pre[i * W + j]) continue;
      if (cells[i] !== FILLED) pre[(i + 1) * W + j] = 1;
      if (j < k) {
        const b = clues[j]!;
        const e = i + b;
        if (e <= n && spanOk(i, e)) {
          if (e === n) { if (j + 1 === k) pre[n * W + k] = 1; }
          else if (cells[e] !== FILLED) pre[(e + 1) * W + (j + 1)] = 1;
        }
      }
    }
  }
  if (!pre[n * W + k]) return -1;

  // Sweep every feasible placement's span so "some placement fills p" is O(1).
  diff.fill(0, 0, n + 1);
  for (let j = 0; j < k; j++) {
    const b = clues[j]!;
    for (let s = 0; s + b <= n; s++) {
      if (!pre[s * W + j]) continue;
      const e = s + b;
      if (!spanOk(s, e)) continue;
      if (e === n) { if (j + 1 !== k) continue; }
      else if (cells[e] === FILLED || !suf[(e + 1) * W + (j + 1)]) continue;
      diff[s] = diff[s]! + 1;
      diff[e] = diff[e]! - 1;
    }
  }
  let changed = false;
  let cover = 0;
  for (let p = 0; p < n; p++) {
    cover += diff[p]!;
    if (cells[p] !== UNKNOWN) continue;
    // can-empty: either cell p-1 is empty (ready prefix at p), or block j-1
    // ends exactly at p-1 and cell p is its separator.
    let canEmpty = false;
    for (let j = 0; j <= k && !canEmpty; j++) {
      if (pre[p * W + j] && suf[(p + 1) * W + j]) { canEmpty = true; break; }
      if (j === 0) continue;
      const b = clues[j - 1]!;
      const sp = p - b;
      if (sp < 0) continue;
      if (pre[sp * W + (j - 1)] && spanOk(sp, p) && suf[(p + 1) * W + j]) canEmpty = true;
    }
    const canFill = cover > 0;
    if (!canEmpty && !canFill) return -1;
    if (canEmpty && canFill) continue;
    cells[p] = canFill ? FILLED : EMPTY;
    changed = true;
  }
  return changed ? 1 : 0;
}

// Exact (until saturation) per-cell fill counts for the branching heuristic:
// fill[p] = number of feasible placements that fill cell p. Uses the same
// ready-state recurrences as solveLine but with += counting.
function fillCounts(line: Line): number {
  work += 4;
  const { cells, clues, n, k, fpre, fsuf, ecount, fill } = line;
  const W = k + 1;
  const SAT = 1e15;
  ecount[0] = 0;
  for (let i = 0; i < n; i++) ecount[i + 1] = ecount[i]! + (cells[i] === EMPTY ? 1 : 0);
  const spanOk = (s: number, e: number) => ecount[e] === ecount[s];
  fpre.fill(0);
  fsuf.fill(0);
  fsuf[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    if (i > 0 && cells[i - 1] === FILLED) continue;
    for (let j = k; j >= 0; j--) {
      let v = 0;
      if (cells[i] !== FILLED) v = fsuf[(i + 1) * W + j]!;
      if (j < k) {
        const b = clues[j]!;
        const e = i + b;
        if (e <= n && spanOk(i, e)) {
          if (e === n) { if (j + 1 === k) v += 1; }
          else if (cells[e] !== FILLED) v += fsuf[(e + 1) * W + (j + 1)]!;
        }
      }
      fsuf[i * W + j] = v > SAT ? SAT : v;
    }
  }
  const total = fsuf[0]!;
  if (total === 0) return 0;
  fpre[0] = 1;
  for (let i = 0; i < n; i++) {
    if (i > 0 && cells[i - 1] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      const base = fpre[i * W + j]!;
      if (base === 0) continue;
      if (cells[i] !== FILLED) fpre[(i + 1) * W + j] += base;
      if (j < k) {
        const b = clues[j]!;
        const e = i + b;
        if (e <= n && spanOk(i, e)) {
          if (e === n) { if (j + 1 === k) fpre[n * W + k] += base; }
          else if (cells[e] !== FILLED) fpre[(e + 1) * W + (j + 1)] += base;
        }
      }
    }
  }
  fill.fill(0, 0, n);
  for (let j = 0; j < k; j++) {
    const b = clues[j]!;
    for (let s = 0; s + b <= n; s++) {
      const pw = fpre[s * W + j]!;
      if (pw === 0) continue;
      const e = s + b;
      if (!spanOk(s, e)) continue;
      let sw = 0;
      if (e === n) { if (j + 1 === k) sw = 1; }
      else if (cells[e] !== FILLED) sw = fsuf[(e + 1) * W + (j + 1)]!;
      if (sw === 0) continue;
      const w = pw * sw;
      for (let p = s; p < e; p++) fill[p]! += w;
    }
  }
  return total;
}


// Fixed-point of pure line propagation: every cell the line solver can prove.
function propagateFixed(width: number, height: number, rows: number[][], cols: number[][]): Int8Array | null {
  const rowL: Line[] = rows.map((r) => makeLine(r, width));
  const colL: Line[] = cols.map((c) => makeLine(c, height));
  const all: Line[] = [...rowL, ...colL];
  const N = all.length;
  const crossIndex = (li: number, pos: number) => (li < height ? height + pos : pos);
  const crossPos = (li: number, pos: number) => (li < height ? li : li - height);
  const queue: number[] = [];
  const inQ = new Uint8Array(N);
  const push = (i: number) => { if (!inQ[i]) { inQ[i] = 1; queue.push(i); } };
  for (let i = 0; i < N; i++) push(i);
  while (queue.length > 0) {
    const li = queue.shift()!;
    inQ[li] = 0;
    const line = all[li]!;
    const r = solveLine(line);
    if (r < 0) return null;
    if (r > 0) {
      for (let p = 0; p < line.n; p++) {
        const v = line.cells[p]!;
        all[crossIndex(li, p)]!.cells[crossPos(li, p)] = v;
        push(crossIndex(li, p));
      }
    }
  }
  const out = new Int8Array(width * height).fill(UNKNOWN);
  for (let r = 0; r < height; r++) for (let c = 0; c < width; c++) {
    const v = rowL[r]!.cells[c]!;
    out[r * width + c] = v === UNKNOWN ? -1 : v;
  }
  return out;
}

// ---- Simulated annealing fallback for the hard dense instances ----
//
// Energy of a candidate grid = total number of cells that would have to
// change so that every line matches its clues; computed per line by a small
// DP over block placements. Fully deterministic: fixed seed, fixed iteration
// budget, no clock.
function mulberry32(seed: number): () => number {
  return () => {
    seed |= 0; seed = (seed + 0x6D2B79F5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

type ALine = { clues: number[]; n: number; k: number; cost: number; cells: Int32Array };

function anneal(
  width: number, height: number, rows: number[][], cols: number[][],
  fixed: Int8Array | null, iters: number, seed: number,
): string[] | null {
  const rng = mulberry32(seed);
  const N = width * height;
  const g = new Uint8Array(N);
  let filledClues = 0;
  for (const r of rows) for (const v of r) filledClues += v;
  const dens = filledClues / N;
  for (let i = 0; i < N; i++) {
    g[i] = fixed && fixed[i] >= 0 ? (fixed[i] === FILLED ? 1 : 0) : (rng() < dens ? 1 : 0);
  }
  const lines: ALine[] = [];
  for (let r = 0; r < height; r++) {
    const cells = new Int32Array(width);
    for (let c = 0; c < width; c++) cells[c] = r * width + c;
    lines.push({ clues: rows[r]!, n: width, k: rows[r]!.length, cost: 0, cells });
  }
  for (let c = 0; c < width; c++) {
    const cells = new Int32Array(height);
    for (let r = 0; r < height; r++) cells[r] = r * width + c;
    lines.push({ clues: cols[c]!, n: height, k: cols[c]!.length, cost: 0, cells });
  }
  const maxN = Math.max(width, height);
  const maxK = Math.max(...rows.map((r) => r.length), ...cols.map((c) => c.length));
  const pref = new Int32Array(maxN + 1);
  const dp = new Int32Array((maxN + 1) * (maxK + 1));
  const INF = 1 << 29;
  const lineCost = (ln: ALine): number => {
    const { clues, n, k, cells } = ln;
    for (let i = 0; i < n; i++) pref[i + 1] = pref[i]! + (g[cells[i]!] === 1 ? 1 : 0);
    const W = k + 1;
    dp.fill(INF, 0, (n + 1) * W);
    dp[0] = 0;
    for (let i = 0; i < n; i++) {
      for (let j = 0; j <= k; j++) {
        const cur = dp[i * W + j]!;
        if (cur >= INF) continue;
        const c1 = cur + (g[cells[i]!] === 0 ? 0 : 1);
        if (c1 < dp[(i + 1) * W + j]!) dp[(i + 1) * W + j] = c1;
        if (j < k) {
          const b = clues[j]!;
          const e = i + b!;
          if (e <= n) {
            const c2 = cur + (pref[e]! - pref[i]!);
            if (e === n) {
              if (j + 1 === k && c2 < dp[n * W + k]!) dp[n * W + k] = c2;
            } else {
              const c3 = c2 + (g[cells[e]!] === 0 ? 0 : 1);
              if (c3 < dp[(e + 1) * W + (j + 1)]!) dp[(e + 1) * W + (j + 1)] = c3;
            }
          }
        }
      }
    }
    return dp[n * W + k]!;
  };
  for (const ln of lines) ln.cost = lineCost(ln);
  let E = 0;
  for (const ln of lines) E += ln.cost;
  let bestE = E;
  const bestGrid = Uint8Array.from(g);
  const T0 = 2.5, T1 = 0.03;
  const logRatio = Math.log(T1 / T0);
  let restart = 0;
  const RESTART_EVERY = Math.floor(iters / 4);
  for (let it = 0; it < iters; it++) {
    if ((it + 1) % RESTART_EVERY === 0) {
      restart++;
      for (let i = 0; i < N; i++) {
        g[i] = fixed && fixed[i] >= 0 ? (fixed[i] === FILLED ? 1 : 0) : (rng() < dens ? 1 : 0);
      }
      E = 0;
      for (const ln of lines) { ln.cost = lineCost(ln); E += ln.cost; }
      continue;
    }
    const T = T0 * Math.exp(logRatio * (it / iters));
    const idx = (rng() * N) | 0;
    if (fixed && fixed[idx]! >= 0) continue;
    const r = (idx / width) | 0;
    const rl = lines[r]!;
    const cl = lines[height + (idx % width)]!;
    g[idx] ^= 1;
    const nr = lineCost(rl);
    const nc = lineCost(cl);
    const dE = (nr - rl.cost) + (nc - cl.cost);
    if (dE <= 0 || rng() < Math.exp(-dE / T)) {
      rl.cost = nr;
      cl.cost = nc;
      E += dE;
      if (E < bestE) { bestE = E; bestGrid.set(g); }
      if (E === 0) break;
    } else {
      g[idx] ^= 1;
    }
  }
  if (bestE !== 0) return null;
  const grid: string[] = [];
  for (let r = 0; r < height; r++) {
    let row = '';
    for (let c = 0; c < width; c++) row += bestGrid[r * width + c] === 1 ? '#' : '.';
    grid.push(row);
  }
  return grid;
}

function solve(width: number, height: number, rows: number[][], cols: number[][]): string[] | null {
  const rowL: Line[] = rows.map((r) => makeLine(r, width));
  const colL: Line[] = cols.map((c) => makeLine(c, height));
  const all: Line[] = [...rowL, ...colL];
  const N = all.length;

  // cell owner helpers: position of (line index, pos) in the crossing line
  const crossIndex = (li: number, pos: number) => (li < height ? height + pos : pos);
  const crossPos = (li: number, pos: number) => (li < height ? li : li - height);

  const queue: number[] = [];
  let qHead = 0;
  const inQ = new Uint8Array(N);
  const push = (i: number) => { if (!inQ[i]) { inQ[i] = 1; queue.push(i); } };
  const clearQueue = () => { queue.length = 0; qHead = 0; inQ.fill(0); };
  for (let i = 0; i < N; i++) push(i);

  const propagate = (): boolean => {
    work++;
    while (qHead < queue.length) {
      const li = queue[qHead++]!;
      inQ[li] = 0;
      const line = all[li]!;
      const r = solveLine(line);
      if (r < 0) return false;
      if (r > 0) {
        for (let p = 0; p < line.n; p++) {
          const v = line.cells[p]!;
          const cj = crossIndex(li, p);
          const cp = crossPos(li, p);
          if (all[cj]!.cells[cp] !== v) {
            all[cj]!.cells[cp] = v;
            push(cj);
          }
        }
      }
    }
    return true;
  };
  if (!propagate()) return null;

  const setCell = (li: number, p: number, v: number) => {
    all[li]!.cells[p] = v;
    all[crossIndex(li, p)]!.cells[crossPos(li, p)] = v;
    push(li);
    push(crossIndex(li, p));
  };

  // Snapshot arena indexed by search depth: snapshot and restore are flat
  // copies into preallocated storage (grown on demand), no per-probe allocation.
  const totalCells = all.reduce((a, l) => a + l.n, 0);
  let arena = new Int8Array(totalCells * 256);
  let arenaCap = 256;
  let depthMark = 0;
  const snapshot = (): number => {
    const idx = depthMark++;
    if (idx >= arenaCap) {
      const bigger = new Int8Array(totalCells * arenaCap * 2);
      bigger.set(arena);
      arena = bigger;
      arenaCap *= 2;
    }
    const off = idx * totalCells;
    let o = off;
    for (let i = 0; i < N; i++) { arena.set(all[i]!.cells, o); o += all[i]!.n; }
    return idx;
  };
  const restore = (idx: number) => {
    const off = idx * totalCells;
    let o = off;
    for (let i = 0; i < N; i++) { all[i]!.cells.set(arena.subarray(o, o + all[i]!.n)); o += all[i]!.n; }
  };

  const CAP = 1024;
  let cwMemo = new Int32Array(0);
  for (const l of all) { const sz = (l.n + 1) * (l.k + 1); if (sz > cwMemo.length) cwMemo = new Int32Array(sz); }
  const countWays = (line: Line): number => {
    work += 2;
    const { cells, clues, n, k, ecount } = line;
    const W = k + 1;
    const memo = cwMemo.subarray(0, (n + 1) * W);
    ecount[0] = 0;
    for (let i = 0; i < n; i++) ecount[i + 1] = ecount[i]! + (cells[i] === EMPTY ? 1 : 0);
    memo.fill(0);
    memo[n * W + k] = 1;
    for (let i = n - 1; i >= 0; i--) {
      for (let j = k; j >= 0; j--) {
        let v = 0;
        if (cells[i] !== FILLED) v = memo[(i + 1) * W + j]!;
        if (j < k && v < CAP) {
          const b = clues[j]!;
          const e = i + b;
          if (e <= n && ecount[e] === ecount[i]) {
            let add = 0;
            if (e === n) { if (j + 1 === k) add = 1; }
            else if (cells[e] !== FILLED) add = memo[(e + 1) * W + (j + 1)]!;
            v = Math.min(CAP, v + add);
          }
        }
        memo[i * W + j] = v;
      }
    }
    return memo[0]!;
  };

  const placements = (line: Line): Int8Array[] | null => {
    const { cells, clues, n, k } = line;
    const out: Int8Array[] = [];
    const S = new Int32Array(k + 1);
    for (let j = k - 1; j >= 0; j--) S[j] = S[j + 1]! + clues[j]! + (j < k - 1 ? 1 : 0);
    const cur = Int8Array.from(cells);
    const rec = (pos: number, bi: number): boolean => {
      if (bi === k) {
        for (let i = pos; i < n; i++) {
          if (cells[i] === FILLED) return true;
          cur[i] = EMPTY;
        }
        out.push(Int8Array.from(cur));
        for (let i = pos; i < n; i++) cur[i] = cells[i]!;
        return out.length < 4096;
      }
      if (n - pos < S[bi]!) return true;
      if (pos < n && cells[pos] !== FILLED) {
        cur[pos] = EMPTY;
        if (!rec(pos + 1, bi)) return false;
        cur[pos] = cells[pos]!;
      }
      const b = clues[bi]!;
      const e = pos + b;
      if (pos < n && e <= n && (pos === 0 || cells[pos - 1] !== FILLED)) {
        let ok = true;
        for (let t = pos; t < e; t++) if (cells[t] === EMPTY) { ok = false; break; }
        if (ok) {
          for (let t = pos; t < e; t++) cur[t] = FILLED;
          if (e === n) { if (bi + 1 === k) out.push(Int8Array.from(cur)); }
          else if (cells[e] !== FILLED) {
            cur[e] = EMPTY;
            if (!rec(e + 1, bi + 1)) return false;
            cur[e] = cells[e]!;
          }
          for (let t = pos; t < e; t++) cur[t] = cells[t]!;
        }
      }
      return true;
    };
    rec(0, 0);
    return out;
  };

  {
    // Hopeless-state bail: when every line with unknowns still has a huge
    // number of placements, backtracking search degenerates into blind
    // guessing; hand the instance to the annealing fallback instead.
    let minW = CAP + 1;
    for (let idx = 0; idx < N; idx++) {
      const l = all[idx]!;
      let hasUnknown = false;
      for (let i = 0; i < l.n; i++) if (l.cells[i] === UNKNOWN) { hasUnknown = true; break; }
      if (!hasUnknown) continue;
      const w = countWays(l);
      if (w === 0) return null;
      if (w < minW) minW = w;
    }
    if (minW >= CAP && width * height >= 1000) return null;
  }

  const search = (): boolean => {
    for (;;) {
      if (work > WORK_LIMIT) return false;
      if (!propagate()) return false;
      let best: Line | null = null;
      let bestIdx = -1;
      let bestWays = CAP + 1;
      for (let idx = 0; idx < N; idx++) {
        const l = all[idx]!;
        let hasUnknown = false;
        for (let i = 0; i < l.n; i++) if (l.cells[i] === UNKNOWN) { hasUnknown = true; break; }
        if (!hasUnknown) continue;
        const w = countWays(l);
        if (w === 0) return false;
        if (w >= 2 && w < bestWays) { bestWays = w; best = l; bestIdx = idx; }
      }
      if (!best) {
        // No line has >= 2 placements left: apply the unique placement of the
        // first remaining unknown line (or finish).
        let advanced = false;
        for (let idx = 0; idx < N; idx++) {
          const l = all[idx]!;
          let hasUnknown = false;
          for (let i = 0; i < l.n; i++) if (l.cells[i] === UNKNOWN) { hasUnknown = true; break; }
          if (!hasUnknown) continue;
          const opts = placements(l);
          if (opts === null || opts.length === 0) return false;
          for (let i = 0; i < l.n; i++) {
            if (l.cells[i] !== opts[0]![i]!) setCell(idx, i, opts[0]![i]!);
          }
          advanced = true;
          break;
        }
        if (!advanced) return true;
        continue;
      }
      const li = bestIdx;
      const before = snapshot();

      // Probe pass over the unknown cells of the most constrained line: a
      // value that contradicts fixes the opposite value outright; otherwise
      // the cell with the largest combined cascade chooses the branch.
      let branchPos = -1;
      let branchScore = -1;
      let branchFill = 0;
      {
        const probeSnap = snapshot();
        let fixPos = -1;
        let fixVal = 0;
        for (let p = 0; p < best.n && fixPos < 0; p++) {
          if (best.cells[p] !== UNKNOWN) continue;
          let sf = -1, se = -1;
          let died = 0;
          for (const v of [FILLED, EMPTY] as const) {
            const w0 = work;
            setCell(li, p, v);
            clearQueue();
            push(li);
            const ok = propagate();
            const cascade = work - w0;
            restore(probeSnap);
            if (!ok) { died = v; break; }
            if (v === FILLED) sf = cascade; else se = cascade;
          }
          if (died) { fixPos = p; fixVal = died === FILLED ? EMPTY : FILLED; break; }
          if (sf + se > branchScore) { branchScore = sf + se; branchPos = p; branchFill = sf >= se ? 1 : 0; }
        }
        if (fixPos >= 0) {
          setCell(li, fixPos, fixVal);
          clearQueue();
          for (let idx = 0; idx < N; idx++) push(idx);
          continue; // re-derive from the top with the fix folded in
        }
      }

      if (bestWays <= 48) {
        // Enumerate every placement of the most constrained line and try each.
        const opts = placements(best);
        if (opts === null || opts.length === 0) { restore(before); return false; }
        for (const pl of opts) {
          for (let i = 0; i < best.n; i++) {
            if (best.cells[i] !== pl[i]) setCell(li, i, pl[i]!);
          }
          clearQueue();
          push(li);
          if (propagate() && search()) return true;
          restore(before);
          if (work > WORK_LIMIT) return false;
        }
        return false;
      }

      // Branch on the probed most-forcing cell. branchFill encodes which side
      // cascaded harder (tried first); fall back to exact fill counts when the
      // probe pass found no unknown cells to score.
      let first: number;
      if (branchPos < 0) {
        const total = fillCounts(best);
        if (total === 0) { restore(before); return false; }
        let bestBal = Infinity;
        for (let p = 0; p < best.n; p++) {
          if (best.cells[p] !== UNKNOWN) continue;
          const f = best.fill[p]!;
          const e = total - f;
          const score = f <= e ? e : f;
          if (score < bestBal) { bestBal = score; branchPos = p; branchFill = f >= e ? 1 : 0; }
        }
        if (branchPos < 0) { restore(before); return false; }
      }
      first = branchFill === 1 ? FILLED : EMPTY;
      const trial: number[] = first === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
      for (const v of trial) {
        setCell(li, branchPos, v);
        clearQueue();
        push(li);
        if (propagate() && search()) return true;
        restore(before);
        if (work > WORK_LIMIT) return false;
      }
      return false;
    }
  };

  if (!search()) return null;
  const grid: string[] = [];
  for (let r = 0; r < height; r++) {
    const l = rowL[r]!;
    let row = '';
    for (let c = 0; c < width; c++) {
      const v = l.cells[c];
      if (v === UNKNOWN) return null;
      row += v === FILLED ? '#' : '.';
    }
    grid.push(row);
  }
  return grid;
}

function verify(width: number, height: number, rows: number[][], cols: number[][], grid: string[]): boolean {
  if (grid.length !== height) return false;
  const runs = (s: string): number[] => {
    const b: number[] = []; let r = 0;
    for (const ch of s) { if (ch === '#') r++; else if (r > 0) { b.push(r); r = 0; } }
    if (r > 0) b.push(r);
    return b;
  };
  const eq = (a: number[], b: number[]) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let r = 0; r < height; r++) {
    const row = grid[r]!;
    if (row.length !== width || /[^#.]/.test(row)) return false;
    if (!eq(runs(row), rows[r]!)) return false;
  }
  for (let c = 0; c < width; c++) {
    if (!eq(runs(grid.map((g) => g[c]).join('')), cols[c]!)) return false;
  }
  return true;
}

function main() {
  for (const id of readdirSync(I).sort()) {
    const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
    let out = '';
    try {
      const { width, height, rows, cols } = parsePuzzle(text);
      let grid = solve(width, height, rows, cols);
      if (!grid) {
        const fixed = propagateFixed(width, height, rows, cols);
        grid = anneal(width, height, rows, cols, fixed, +(process.env.ANNEAL_ITERS ?? 60_000), 0xC0FFEE + width * 131 + height);
      }
      out = grid && verify(width, height, rows, cols, grid)
        ? grid.join('\n') + '\n'
        : Array.from({ length: height }, () => '.'.repeat(width)).join('\n') + '\n';
    } catch {
      const head = text.trim().split('\n')[0]!.trim().split(/\s+/).map(Number);
      out = Array.from({ length: head[1] ?? 0 }, () => '.'.repeat(head[0] ?? 0)).join('\n') + '\n';
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), out);
  }
}

main();
