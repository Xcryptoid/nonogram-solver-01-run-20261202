// Gridline: a nonogram solver that answers a whole set in one run.
//
// Ten puzzles, one wall of sixty seconds for the lot. The solver works
// line by line: every row and column is solved exactly, the cells every
// arrangement of its blocks agrees on are written in, and the pass repeats
// until nothing moves. What line solving alone cannot finish is searched:
// the most constrained line is branched on, whole placements at a time,
// depth first, until a grid satisfies every clue. The work is counted in
// line solves, never read off a clock, so two runs write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const DEBUG = process.env.MAKEFUN_DEBUG === '1';

// Scratch tables for the line solver, grown once to the longest line seen
// and reused by every call, so the search allocates almost nothing.
let fwdTab = new Uint8Array(0);
let bwdTab = new Uint8Array(0);
let preE = new Int32Array(0);
let preF = new Int32Array(0);
let canE = new Uint8Array(0);
let fillM = new Int32Array(0);
let tabK = 0;
let tabL = 0;

function ensureTables(k: number, L: number): void {
  if (k <= tabK && L <= tabL) return;
  tabK = Math.max(tabK, k);
  tabL = Math.max(tabL, L);
  fwdTab = new Uint8Array((tabK + 1) * (tabL + 1));
  bwdTab = new Uint8Array((tabK + 1) * (tabL + 2));
  preE = new Int32Array(tabL + 1);
  preF = new Int32Array(tabL + 1);
  canE = new Uint8Array(tabL);
  fillM = new Int32Array(tabL + 1);
}

// One line solved exactly: `line` against `clue`. Writes the cells every
// arrangement of the blocks agrees on into `out`, and answers true, or
// answers false when no arrangement fits the cells already set.
function solveLine(line: Int8Array, clue: number[], out: Int8Array): boolean {
  const L = line.length;
  const k = clue.length;
  ensureTables(k, L);
  for (let i = 0; i < L; i++) {
    preE[i + 1] = preE[i] + (line[i] === EMPTY ? 1 : 0);
    preF[i + 1] = preF[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a: number, b: number): boolean => preE[b] - preE[a] === 0;
  const noFilled = (a: number, b: number): boolean => preF[b] - preF[a] === 0;
  const W1 = L + 1;
  // fwd[j * W1 + i]: blocks 0..j-1 fit inside [0, i).
  for (let i = 0; i <= L; i++) fwdTab[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = fwdTab[base + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwdTab[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwdTab[prev + s - 1] === 1;
      }
      fwdTab[base + i] = ok ? 1 : 0;
    }
  }
  if (fwdTab[k * W1 + L] !== 1) return false;
  const W2 = L + 2;
  // bwd[j * W2 + i]: blocks j..k-1 fit inside [i, L).
  for (let i = 0; i <= L; i++) bwdTab[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwdTab[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwdTab[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwdTab[next + e + 1] === 1;
      }
      bwdTab[base + i] = ok ? 1 : 0;
    }
  }
  canE.fill(0, 0, L);
  fillM.fill(0, 0, L + 1);
  for (let c = 0; c < L; c++) {
    if (line[c] !== UNKNOWN) continue;
    for (let j = 0; j <= k; j++) {
      if (fwdTab[j * W1 + c] === 1 && bwdTab[j * W2 + c + 1] === 1) {
        canE[c] = 1;
        break;
      }
    }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwdTab[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwdTab[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwdTab[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwdTab[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillM[s]++;
      fillM[s + len]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillM[c];
    if (line[c] !== UNKNOWN) {
      out[c] = line[c];
      continue;
    }
    const f = run > 0;
    const e = canE[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// Scratch for counting a line's placements, kept apart from the solver's
// tables so the two never step on each other mid-search.
let waysTab = new Int32Array(0);
let waysK = 0;
let waysL = 0;

function ensureWays(k: number, L: number): void {
  if (k <= waysK && L <= waysL) return;
  waysK = Math.max(waysK, k);
  waysL = Math.max(waysL, L);
  waysTab = new Int32Array((waysK + 1) * (waysL + 1));
}

// How many ways the blocks fit this line's set cells, counted up to cap + 1
// (a count past the cap just means "many", the exact number is not needed).
function countWays(line: Int8Array, clue: number[], cap: number): number {
  const L = line.length;
  const k = clue.length;
  ensureWays(k, L);
  ensureTables(k, L);
  for (let i = 0; i < L; i++) {
    preE[i + 1] = preE[i] + (line[i] === EMPTY ? 1 : 0);
    preF[i + 1] = preF[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a: number, b: number): boolean => preE[b] - preE[a] === 0;
  const noFilled = (a: number, b: number): boolean => preF[b] - preF[a] === 0;
  const W = L + 1;
  for (let i = 0; i <= L; i++) waysTab[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let n = line[i - 1] !== FILLED ? waysTab[base + i - 1] : 0;
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        if (j === 1) n += waysTab[s];
        else if (s >= 1 && line[s - 1] !== FILLED) n += waysTab[prev + s - 1];
      }
      waysTab[base + i] = n > cap ? cap + 1 : n;
    }
  }
  return waysTab[k * W + L];
}

// Every placement of the blocks on this line, as full lines of FILLED and
// EMPTY, in left-to-right order. Only called when the count is small.
function enumPlacements(line: Int8Array, clue: number[], found: Int8Array[]): void {
  const L = line.length;
  const k = clue.length;
  ensureTables(k, L);
  for (let i = 0; i < L; i++) {
    preE[i + 1] = preE[i] + (line[i] === EMPTY ? 1 : 0);
    preF[i + 1] = preF[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a: number, b: number): boolean => preE[b] - preE[a] === 0;
  const noFilled = (a: number, b: number): boolean => preF[b] - preF[a] === 0;
  const assign = new Int8Array(L).fill(EMPTY);
  const restLen = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) restLen[j] = restLen[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  const place = (j: number, pos: number): void => {
    if (j === k) {
      if (noFilled(pos, L)) found.push(assign.slice());
      return;
    }
    const len = clue[j];
    const last = L - restLen[j];
    for (let s = pos; s <= last; s++) {
      if (!noFilled(pos, s)) break;
      if (!noEmpty(s, s + len)) continue;
      if (s > 0 && line[s - 1] === FILLED) continue;
      for (let c = s; c < s + len; c++) assign[c] = FILLED;
      if (j === k - 1) {
        if (noFilled(s + len, L)) found.push(assign.slice());
      } else if (s + len < L && line[s + len] !== FILLED) {
        place(j + 1, s + len + 1);
      }
      for (let c = s; c < s + len; c++) assign[c] = EMPTY;
    }
  };
  place(0, 0);
}

// Whether a full grid satisfies every clue.
function verify(puzzle: Puzzle, grid: Int8Array): boolean {
  const { width: W, height: H } = puzzle;
  const same = (cells: number[], clue: number[]): boolean => {
    const runs: number[] = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) {
        runs.push(run);
        run = 0;
      }
    }
    if (run > 0) runs.push(run);
    return runs.length === clue.length && runs.every((v, i) => v === clue[i]);
  };
  for (let y = 0; y < H; y++) {
    const row: number[] = [];
    for (let x = 0; x < W; x++) row.push(grid[y * W + x]);
    if (!same(row, puzzle.rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col: number[] = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(col, puzzle.cols[x])) return false;
  }
  return true;
}

type Puzzle = { width: number; height: number; rows: number[][]; cols: number[][] };

// puzzle.txt: "<width> <height>", then one line of block lengths a row,
// top to bottom, then one a column, left to right; "0" is an empty clue.
function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l: string): number[] => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

// A work ledger: counts line solves and placement counts in deterministic
// units, never wall time, so a run cut short by its budget still writes
// the same bytes the next run does.
type Ledger = { used: number; limit: number; nodes: number };

// Line solving to a fixed point on `grid` (changed in place). Answers
// 'solved' when no unknown cell is left and every clue holds, 'stuck'
// when it stops moving or the budget runs out, 'contradiction' when a
// line admits no arrangement at all. With `initRows`/`initCols` given, it
// propagates from those dirty lines only, so a trial that sets one cell
// costs a few line solves instead of a whole pass.
function propagate(
  puzzle: Puzzle,
  grid: Int8Array,
  ledger: Ledger,
  initRows?: Uint8Array,
  initCols?: Uint8Array,
): string {
  const { width: W, height: H } = puzzle;
  const rowDirty = initRows ? initRows.slice() : new Uint8Array(H).fill(1);
  const colDirty = initCols ? initCols.slice() : new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++ledger.used > ledger.limit) return 'stuck';
      if (!solveLine(rowBuf, puzzle.rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++ledger.used > ledger.limit) return 'stuck';
      if (!solveLine(colBuf, puzzle.cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(puzzle, grid) ? 'solved' : 'contradiction';
}

// The line to branch on: the one with the fewest consistent placements,
// rows before columns on a tie. Placement counts are capped, so counting
// them all is cheap, and a line with few placements settles the most.
function chooseBranch(
  puzzle: Puzzle,
  grid: Int8Array,
  ledger: Ledger,
): { kind: number; idx: number; ways: number } {
  const { width: W, height: H } = puzzle;
  let bestKind = 0;
  let bestIdx = 0;
  let bestWays = Infinity;
  const lineBuf = new Int8Array(Math.max(W, H));
  for (let y = 0; y < H; y++) {
    let unknown = 0;
    for (let x = 0; x < W; x++) {
      lineBuf[x] = grid[y * W + x];
      if (lineBuf[x] === UNKNOWN) unknown++;
    }
    if (unknown === 0) continue;
    const ways = countWays(lineBuf.subarray(0, W), puzzle.rows[y], 25);
    if (++ledger.used > ledger.limit) return { kind: bestKind, idx: bestIdx, ways: bestWays };
    if (ways < bestWays) {
      bestWays = ways;
      bestKind = 0;
      bestIdx = y;
    }
  }
  for (let x = 0; x < W; x++) {
    let unknown = 0;
    for (let y = 0; y < H; y++) {
      lineBuf[y] = grid[y * W + x];
      if (lineBuf[y] === UNKNOWN) unknown++;
    }
    if (unknown === 0) continue;
    const ways = countWays(lineBuf.subarray(0, H), puzzle.cols[x], 25);
    if (++ledger.used > ledger.limit) return { kind: bestKind, idx: bestIdx, ways: bestWays };
    if (ways < bestWays) {
      bestWays = ways;
      bestKind = 1;
      bestIdx = x;
    }
  }
  return { kind: bestKind, idx: bestIdx, ways: bestWays };
}

// Probing on one line: every unknown cell of it tried filled and empty,
// each trial propagated from that cell alone. A value that contradicts
// is ruled out and the other is forced, and the cells both trials agree
// on are set too. Answers 'solved' when a trial finishes the grid,
// 'contradiction' when a cell admits neither value, 'moved' when at
// least one cell was forced, 'stuck' otherwise.
function probeLine(
  puzzle: Puzzle,
  grid: Int8Array,
  ledger: Ledger,
  kind: number,
  idx: number,
): { status: string; moved: boolean } {
  const { width: W, height: H } = puzzle;
  const cells: number[] = [];
  if (kind === 0) {
    for (let x = 0; x < W; x++) if (grid[idx * W + x] === UNKNOWN) cells.push(idx * W + x);
  } else {
    for (let y = 0; y < H; y++) if (grid[y * W + idx] === UNKNOWN) cells.push(y * W + idx);
  }
  let moved = false;
  for (const cell of cells) {
    if (grid[cell] !== UNKNOWN) continue;
    if (ledger.used >= ledger.limit) return { status: 'stuck', moved };
    const y = Math.floor(cell / W);
    const x = cell % W;
    const gF = grid.slice();
    gF[cell] = FILLED;
    const drF = new Uint8Array(H);
    const dcF = new Uint8Array(W);
    drF[y] = 1;
    dcF[x] = 1;
    const sF = propagate(puzzle, gF, ledger, drF, dcF);
    if (sF === 'solved') {
      grid.set(gF);
      return { status: 'solved', moved: true };
    }
    const gE = grid.slice();
    gE[cell] = EMPTY;
    const drE = new Uint8Array(H);
    const dcE = new Uint8Array(W);
    drE[y] = 1;
    dcE[x] = 1;
    const sE = propagate(puzzle, gE, ledger, drE, dcE);
    if (sE === 'solved') {
      grid.set(gE);
      return { status: 'solved', moved: true };
    }
    if (sF === 'contradiction' && sE === 'contradiction') return { status: 'contradiction', moved };
    let forced = false;
    if (sF === 'contradiction') {
      grid[cell] = EMPTY;
      forced = true;
    } else if (sE === 'contradiction') {
      grid[cell] = FILLED;
      forced = true;
    } else {
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && gF[i] !== UNKNOWN && gF[i] === gE[i]) {
          grid[i] = gF[i];
          forced = true;
        }
      }
    }
    if (forced) {
      moved = true;
      const s = propagate(puzzle, grid, ledger);
      if (s === 'solved') return { status: 'solved', moved: true };
      if (s === 'contradiction') return { status: 'contradiction', moved };
    }
  }
  return { status: moved ? 'moved' : 'stuck', moved };
}

// Depth-first search for a grid that satisfies every clue. Each node is
// settled first: line solving to a fixed point, then probing on the most
// constrained line, a few rounds of it, since a forced cell there can
// settle the whole grid. Only then is the line branched on: when it has
// few placements, each whole placement is tried in turn; otherwise a
// single cell is tried filled, then empty. Answers the solved grid, or
// null when the tree is exhausted or the work budget runs out.
function search(puzzle: Puzzle, grid: Int8Array, ledger: Ledger): Int8Array | null {
  ledger.nodes++;
  const { width: W, height: H } = puzzle;
  let branch = { kind: 0, idx: 0, ways: Infinity };
  for (let round = 0; round < 3; round++) {
    const status = propagate(puzzle, grid, ledger);
    if (status === 'solved') return grid;
    if (status === 'contradiction' || ledger.used >= ledger.limit) return null;
    branch = chooseBranch(puzzle, grid, ledger);
    if (ledger.used >= ledger.limit) return null;
    const pr = probeLine(puzzle, grid, ledger, branch.kind, branch.idx);
    if (pr.status === 'solved') return grid;
    if (pr.status === 'contradiction') return null;
    if (!pr.moved) break;
  }
  branch = chooseBranch(puzzle, grid, ledger);
  if (ledger.used >= ledger.limit) return null;
  const { kind: bestKind, idx: bestIdx, ways } = branch;
  const L = bestKind === 0 ? W : H;
  const line = new Int8Array(L);
  if (bestKind === 0) {
    for (let x = 0; x < W; x++) line[x] = grid[bestIdx * W + x];
  } else {
    for (let y = 0; y < H; y++) line[y] = grid[y * W + bestIdx];
  }
  const clue = bestKind === 0 ? puzzle.rows[bestIdx] : puzzle.cols[bestIdx];
  if (ways >= 1 && ways <= 24) {
    const placements: Int8Array[] = [];
    enumPlacements(line, clue, placements);
    for (const p of placements) {
      const child = grid.slice();
      if (bestKind === 0) {
        for (let x = 0; x < W; x++) child[bestIdx * W + x] = p[x];
      } else {
        for (let y = 0; y < H; y++) child[y * W + bestIdx] = p[y];
      }
      const solved = search(puzzle, child, ledger);
      if (solved) return solved;
      if (ledger.used >= ledger.limit) return null;
    }
    return null;
  }
  if (ways === 0) return null;
  let cell = -1;
  if (bestKind === 0) {
    for (let x = 0; x < W; x++) {
      if (grid[bestIdx * W + x] === UNKNOWN) {
        cell = bestIdx * W + x;
        break;
      }
    }
  } else {
    for (let y = 0; y < H; y++) {
      if (grid[y * W + bestIdx] === UNKNOWN) {
        cell = y * W + bestIdx;
        break;
      }
    }
  }
  for (const v of [FILLED, EMPTY]) {
    const child = grid.slice();
    child[cell] = v;
    const solved = search(puzzle, child, ledger);
    if (solved) return solved;
    if (ledger.used >= ledger.limit) return null;
  }
  return null;
}

// The whole set's work budget, in ledger units. Tuned after measuring the
// practice run: the slowest execution should stay near a third of the
// sixty-second wall, which leaves room for a harder scored set and a
// slower machine.
const TOTAL_WORK = 600000;

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
let remaining = TOTAL_WORK;
for (let n = 0; n < ids.length; n++) {
  const id = ids[n];
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const share = Math.max(1, Math.floor(remaining / (ids.length - n)));
  const ledger: Ledger = { used: 0, limit: share, nodes: 0 };
  const grid = new Int8Array(puzzle.width * puzzle.height);
  const solved = search(puzzle, grid, ledger);
  remaining -= ledger.used;
  if (remaining < 0) remaining = 0;
  const out = solved ?? grid;
  const lines: string[] = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += out[y * puzzle.width + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
  if (DEBUG) console.error(`${id}: ${solved ? 'solved' : 'unsolved'} work=${ledger.used} nodes=${ledger.nodes} remaining=${remaining}`);
}
