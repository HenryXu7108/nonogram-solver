// Nonogram solver: exact line solving (forward/backward DP) to a fixed point,
// probing (each unknown cell tried both ways, contradictions and agreements
// used to fix cells), then depth-first search over single cells with probing
// at every node. Deterministic: no clock, no randomness, fixed order, work
// budgeted by line solves and search nodes, never by time.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Puzzle input
// ---------------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + H).map(clue);
  const cols = lines.slice(1 + H, 1 + H + W).map(clue);
  return { W, H, rows, cols };
}

// ---------------------------------------------------------------------------
// One line solved exactly.
// line: array of UNKNOWN/FILLED/EMPTY, clue: block lengths.
// Writes the forced value of every cell into out and returns true,
// or returns false when no placement fits (a contradiction).
// ---------------------------------------------------------------------------
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const emptyBefore = new Int32Array(L + 1);
  const filledBefore = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;

  // fwd[j][i]: blocks 0..j-1 fit in [0, i).
  const W1 = L + 1;
  const fwd = new Uint8Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (line[i - 1] !== FILLED && fwd[j * W1 + i - 1]) ok = 1;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) {
          if (fwd[s]) ok = 1;
        } else if (s >= 1 && line[s - 1] !== FILLED && fwd[(j - 1) * W1 + s - 1]) {
          ok = 1;
        }
      }
      fwd[j * W1 + i] = ok;
    }
  }
  if (!fwd[k * W1 + L]) return false;

  // bwd[j][i]: blocks j..k-1 fit in [i, L).
  const W2 = L + 2;
  const bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[j * W2 + i + 1]) ok = 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) {
          if (bwd[k * W2 + e]) ok = 1;
        } else if (e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1]) {
          ok = 1;
        }
      }
      bwd[j * W2 + i] = ok;
    }
  }

  // canEmpty[c]: some split leaves cell c a gap.
  const canEmpty = new Uint8Array(L);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] && bwd[j * W2 + c + 1]) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  // canFill via a difference array over every valid block placement.
  const fillMark = new Int32Array(L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      let left;
      if (j === 0) left = fwd[s] === 1;
      else left = s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      let right;
      if (j === k - 1) right = bwd[k * W2 + e] === 1;
      else right = e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    if (line[c] === FILLED) {
      out[c] = FILLED;
      continue;
    }
    if (line[c] === EMPTY) {
      out[c] = EMPTY;
      continue;
    }
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Verify a full grid against every clue.
// ---------------------------------------------------------------------------
function lineClueOf(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}
function verify(puzzle, grid) {
  const { W, H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClueOf(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(lineClueOf(col), cols[x])) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Line solving to a fixed point, in place. rowDirty/colDirty optionally give
// the lines to start from (all of them by default). Returns { status, work }
// where work counts the line solves spent; it stops at the budget with
// status 'stuck'.
// ---------------------------------------------------------------------------
function propagate(puzzle, grid, budget, rowDirtyIn, colDirtyIn) {
  const { W, H, rows, cols } = puzzle;
  const rowDirty = rowDirtyIn ? rowDirtyIn.slice() : new Uint8Array(H).fill(1);
  const colDirty = colDirtyIn ? colDirtyIn.slice() : new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  let work = 0;
  for (let changed = true; changed; ) {
    changed = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(rowBuf, rows[y], rowOut)) return { status: 'contradiction', work };
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          changed = true;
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
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(colBuf, cols[x], colOut)) return { status: 'contradiction', work };
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          changed = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return { status: 'stuck', work };
  return { status: verify(puzzle, grid) ? 'solved' : 'contradiction', work };
}

// ---------------------------------------------------------------------------
// One trial: set one cell on a copy and propagate from its row and column.
// Returns { grid, status, work }.
// ---------------------------------------------------------------------------
function trial(puzzle, grid, cell, value, budget) {
  const g = grid.slice();
  g[cell] = value;
  const { W, H } = puzzle;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const r = propagate(puzzle, g, budget, dr, dc);
  return { grid: g, status: r.status, work: r.work };
}

// ---------------------------------------------------------------------------
// Probing, in place: line solving, then each unknown cell tried filled and
// empty. A value that contradicts is ruled out (the other is set); the cells
// both trials agree on are set. Repeats until a full pass moves nothing.
// Returns { status, work }. Budget caps the line solves, never the clock.
// ---------------------------------------------------------------------------
function probe(puzzle, grid, budget) {
  let work = 0;
  let r = propagate(puzzle, grid, budget);
  work += r.work;
  if (r.status !== 'stuck' || work > budget) return { status: r.status, work };
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const a = trial(puzzle, grid, cell, FILLED, budget - work);
      work += a.work;
      if (a.status === 'solved') {
        grid.set(a.grid);
        return { status: 'solved', work };
      }
      const b = trial(puzzle, grid, cell, EMPTY, budget - work);
      work += b.work;
      if (work > budget) return { status: 'stuck', work };
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return { status: 'solved', work };
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') {
        return { status: 'contradiction', work };
      }
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          r = propagate(puzzle, grid, budget - work);
          work += r.work;
          if (r.status !== 'stuck') return { status: r.status, work };
        }
      }
      if (changed) moved = true;
    }
  }
  return { status: 'stuck', work };
}

// ---------------------------------------------------------------------------
// The unknown cell to branch on: the first unknown cell of the line (row or
// column) with the fewest unknown cells.
// ---------------------------------------------------------------------------
function branchCell(puzzle, grid) {
  const { W, H } = puzzle;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Depth-first search: probing at every node, then branching on one cell.
// Mutates grid to a solution on success. state: { nodes, nodeBudget,
// workBudget, over } — budgets are counts of work, never the clock.
// ---------------------------------------------------------------------------
function search(puzzle, grid, state) {
  if (++state.nodes > state.nodeBudget) {
    state.over = true;
    return false;
  }
  const r = probe(puzzle, grid, state.workBudget - state.work);
  state.work += r.work;
  if (state.work > state.workBudget) {
    state.over = true;
    return false;
  }
  if (r.status === 'solved') return true;
  if (r.status === 'contradiction') return false;
  const cell = branchCell(puzzle, grid);
  if (cell < 0) return false;
  for (const v of [FILLED, EMPTY]) {
    const g = grid.slice();
    g[cell] = v;
    if (search(puzzle, g, state)) {
      grid.set(g);
      return true;
    }
    if (state.over) return false;
  }
  return false;
}

// ---------------------------------------------------------------------------
// Solve one puzzle. Budgets scale with area so large puzzles get room, but
// stay bounded so one hard puzzle cannot eat the whole run.
// ---------------------------------------------------------------------------
function solveOne(puzzle) {
  const grid = new Int8Array(puzzle.W * puzzle.H);
  const area = puzzle.W * puzzle.H;
  // Small and medium puzzles get room to finish; large ones (60-70 a side,
  // lines with astronomically many placements) are capped tight so one hard
  // puzzle cannot eat the whole run — they output their partial grid instead.
  const large = area > 2500;
  const state = {
    nodes: 0,
    work: 0,
    nodeBudget: large ? 200 : Math.max(5000, area * 10),
    workBudget: large ? 60000 : Math.max(400000, area * 400),
    over: false,
  };
  const ok = search(puzzle, grid, state);
  return { grid, solved: ok, nodes: state.nodes, work: state.work, over: state.over };
}

// ---------------------------------------------------------------------------
// Driver: read every instance, solve it, write its solution.
// ---------------------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const { grid } = solveOne(puzzle);
  const lines = [];
  for (let y = 0; y < puzzle.H; y++) {
    let row = '';
    for (let x = 0; x < puzzle.W; x++) row += grid[y * puzzle.W + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
