// Nonogram solver.
//
// Method, in layers:
//   1. Exact line deduction. The placements of a line's clue blocks form a
//      regular language, recognised by an automaton whose states are
//      (j, t): j blocks complete and t cells of block j filled so far. A
//      forward/backward reachability pass over that automaton says, for
//      every cell, whether some placement consistent with the known cells
//      fills it and whether some placement leaves it empty -- the strongest
//      deduction the line alone supports. Deductions propagate across rows
//      and columns to a fixed point.
//   2. Probing. For each unknown cell, both values are tried on a copy and
//      propagated: a value that contradicts itself is excluded, and any
//      cell both trials settle the same way is settled for good. Repeated
//      to a fixed point.
//   3. Depth-first search over what is left, branching on a cell of the
//      line with the fewest placements remaining (counted exactly by the
//      same automaton), trying the value more placements agree on first.
//
// Determinism: every budget below is a count of line analyses or branch
// nodes, never a reading of the clock, and nothing here uses randomness,
// so two runs on the same input write byte-identical outputs. When a
// budget runs out the solver falls back to the line-solved grid with its
// unknown cells emptied -- a complete grid in the stated format either way.
//
// Input:  /input/<id>/puzzle.txt -- "<width> <height>", then one line of
//         block lengths a row (top to bottom), then one a column (left to
//         right); an empty line's clue is "0".
// Output: /output/<id>/solution.txt -- one line a row, '#' filled, '.'
//         empty, a newline after each line.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;
const COUNT_CAP = 1e15;
// Search budgets, all counted in work units (line analyses, enumerated
// steps, sweeps) -- never in time and never from the environment, so two
// runs on the same input are byte-identical.
const PROBE_DEPTH = 0; // the cell search probes only at its root
const HYBRID_STEP_CAP = 25000;
const LOCAL_SWEEP_CAP = 40;
const LOCAL_MIN_UNKNOWNS = 400;
const SEARCH_WORK_ALLOWANCE = 50000;

// Thrown inside a puzzle when its line-analysis budget is spent; caught by
// solvePuzzle, which then falls back to the line-solved grid.
const EXHAUSTED = { exhausted: true };
const PROFILE_EXHAUSTED = { profileExhausted: true };

// ---------------------------------------------------------------------------
// The line automaton for one clue, as plain tables: states (j, t) as in
// lineAnalyse, the transition after an empty / a filled cell (-1 when the
// transition does not exist), and the accepting states.
// ---------------------------------------------------------------------------
function buildAutomaton(blocks) {
  const k = blocks.length;
  const off = new Int32Array(k + 1);
  off[0] = 0;
  for (let j = 0; j < k; j++) off[j + 1] = off[j] + blocks[j] + 1;
  const S = off[k] + 1;
  const next0 = new Int32Array(S).fill(-1);
  const next1 = new Int32Array(S).fill(-1);
  for (let j = 0; j < k; j++) {
    const b = blocks[j];
    for (let t = 0; t <= b; t++) {
      const s = off[j] + t;
      if (t < b) next1[s] = off[j] + t + 1;
      if (t === 0) next0[s] = s;
      else if (t === b) next0[s] = off[j + 1];
    }
  }
  next0[off[k]] = off[k];
  const accept = new Uint8Array(S);
  accept[off[k]] = 1;
  if (k > 0) accept[off[k - 1] + blocks[k - 1]] = 1;
  return { S, next0, next1, accept };
}

// feas[i * S + s] = 1 when, standing in state s before cell i, the rest of
// the line (cells i..end, with fixedCells respected) can still complete to
// an accepting state. fixedCells holds UNKNOWN / EMPTY / FILLED per cell.
function lineFeas(auto, fixedCells) {
  const n = fixedCells.length;
  const { S, next0, next1, accept } = auto;
  const feas = new Uint8Array((n + 1) * S);
  for (let s = 0; s < S; s++) feas[n * S + s] = accept[s];
  for (let i = n - 1; i >= 0; i--) {
    const c = fixedCells[i];
    const rI = i * S;
    const rN = (i + 1) * S;
    for (let s = 0; s < S; s++) {
      feas[rI + s] =
        (c !== EMPTY && next1[s] >= 0 && feas[rN + next1[s]]) ||
        (c !== FILLED && next0[s] >= 0 && feas[rN + next0[s]])
          ? 1
          : 0;
    }
  }
  return feas;
}

// ---------------------------------------------------------------------------
// One puzzle's solver. All state (scratch buffers, budgets, the placement
// count cache) lives in this closure; the grid is a flat Int8Array of
// width*height holding UNKNOWN / EMPTY / FILLED.
// ---------------------------------------------------------------------------
function solvePuzzle(width, height, rowClues, colClues, budget) {
  const W = width;
  const H = height;
  const maxN = Math.max(W, H);
  let maxS = 1;
  for (const clue of rowClues.concat(colClues)) {
    let s = 1;
    for (const b of clue) s += b + 1;
    if (s > maxS) maxS = s;
  }
  // Scratch for the line automaton, reused by every analysis (analyses
  // never nest, so one set of buffers serves the whole puzzle).
  const sc = {
    off: new Int32Array(maxN + 2),
    next0: new Int32Array(maxS),
    next1: new Int32Array(maxS),
    fwd: new Uint8Array((maxN + 1) * maxS),
    bwd: new Uint8Array((maxN + 1) * maxS),
    reach: new Float64Array((maxN + 1) * maxS),
    ways: new Float64Array((maxN + 1) * maxS),
    canFill: new Uint8Array(maxN),
    canEmpty: new Uint8Array(maxN),
    fillWays: new Float64Array(maxN),
    emptyWays: new Float64Array(maxN),
  };
  const work = { left: budget.work };

  // -- Line analysis -------------------------------------------------------
  // mode 'reach': fill sc.canFill / sc.canEmpty; returns false on a
  //   contradiction (no placement fits the known cells).
  // mode 'ways':  returns the number of placements (capped), 0 on a
  //   contradiction.
  // mode 'full':  like 'ways', and also fills sc.fillWays / sc.emptyWays
  //   with the per-cell placement counts.
  function lineAnalyse(cells, blocks, mode) {
    if (--work.left < 0) throw EXHAUSTED;
    const n = cells.length;
    const k = blocks.length;
    const { off, next0, next1 } = sc;
    off[0] = 0;
    for (let j = 0; j < k; j++) off[j + 1] = off[j] + blocks[j] + 1;
    const S = off[k] + 1;
    next0.fill(-1, 0, S);
    next1.fill(-1, 0, S);
    for (let j = 0; j < k; j++) {
      const b = blocks[j];
      for (let t = 0; t <= b; t++) {
        const s = off[j] + t;
        if (t < b) next1[s] = off[j] + t + 1;
        if (t === 0) next0[s] = s; // stay in the gap before block j
        else if (t === b) next0[s] = off[j + 1]; // separator: block j done
      }
    }
    next0[off[k]] = off[k]; // trailing gap after the last block
    const start = 0; // off[0]
    // Accepting: (k, 0), or the last block ending exactly at the edge.
    const accA = off[k];
    const accB = k > 0 ? off[k - 1] + blocks[k - 1] : -1;

    if (mode !== 'reach') {
      // Backward placement counts: ways[i*S + s].
      const ways = sc.ways;
      for (let s = 0; s < S; s++) ways[n * S + s] = s === accA || s === accB ? 1 : 0;
      for (let i = n - 1; i >= 0; i--) {
        const c = cells[i];
        const rowI = i * S;
        const rowN = (i + 1) * S;
        for (let s = 0; s < S; s++) {
          let v = 0;
          if (c !== EMPTY && next1[s] >= 0) v += ways[rowN + next1[s]];
          if (c !== FILLED && next0[s] >= 0) v += ways[rowN + next0[s]];
          ways[rowI + s] = v < COUNT_CAP ? v : COUNT_CAP;
        }
      }
      const total = ways[start];
      if (mode === 'ways' || total === 0) return total;
      // Forward counts, then combine around each cell.
      const reach = sc.reach;
      for (let s = 0; s < S; s++) reach[s] = 0;
      reach[start] = 1;
      for (let i = 0; i < n; i++) {
        const c = cells[i];
        const rowI = i * S;
        const rowN = (i + 1) * S;
        for (let s = 0; s < S; s++) reach[rowN + s] = 0;
        for (let s = 0; s < S; s++) {
          const v = reach[rowI + s];
          if (v === 0) continue;
          if (c !== EMPTY && next1[s] >= 0) {
            const t = rowN + next1[s];
            reach[t] = Math.min(COUNT_CAP, reach[t] + v);
          }
          if (c !== FILLED && next0[s] >= 0) {
            const t = rowN + next0[s];
            reach[t] = Math.min(COUNT_CAP, reach[t] + v);
          }
        }
      }
      for (let i = 0; i < n; i++) {
        const rowI = i * S;
        const rowN = (i + 1) * S;
        let f = 0;
        let e = 0;
        for (let s = 0; s < S; s++) {
          const v = reach[rowI + s];
          if (v === 0) continue;
          if (next1[s] >= 0) f += v * ways[rowN + next1[s]];
          if (next0[s] >= 0) e += v * ways[rowN + next0[s]];
        }
        sc.fillWays[i] = f < COUNT_CAP ? f : COUNT_CAP;
        sc.emptyWays[i] = e < COUNT_CAP ? e : COUNT_CAP;
      }
      return total;
    }

    // 'reach': forward and backward reachability over the automaton.
    const { fwd, bwd } = sc;
    for (let s = 0; s < S; s++) fwd[s] = 0;
    fwd[start] = 1;
    for (let i = 0; i < n; i++) {
      const c = cells[i];
      const rowI = i * S;
      const rowN = (i + 1) * S;
      for (let s = 0; s < S; s++) fwd[rowN + s] = 0;
      for (let s = 0; s < S; s++) {
        if (!fwd[rowI + s]) continue;
        if (c !== EMPTY && next1[s] >= 0) fwd[rowN + next1[s]] = 1;
        if (c !== FILLED && next0[s] >= 0) fwd[rowN + next0[s]] = 1;
      }
    }
    for (let s = 0; s < S; s++) bwd[n * S + s] = s === accA || s === accB ? 1 : 0;
    for (let i = n - 1; i >= 0; i--) {
      const c = cells[i];
      const rowI = i * S;
      const rowN = (i + 1) * S;
      for (let s = 0; s < S; s++) {
        bwd[rowI + s] =
          (c !== EMPTY && next1[s] >= 0 && bwd[rowN + next1[s]]) ||
          (c !== FILLED && next0[s] >= 0 && bwd[rowN + next0[s]])
            ? 1
            : 0;
      }
    }
    if (!bwd[start]) return false;
    for (let i = 0; i < n; i++) {
      const c = cells[i];
      if (c === FILLED) { sc.canFill[i] = 1; sc.canEmpty[i] = 0; continue; }
      if (c === EMPTY) { sc.canFill[i] = 0; sc.canEmpty[i] = 1; continue; }
      const rowI = i * S;
      const rowN = (i + 1) * S;
      let f = 0;
      let e = 0;
      for (let s = 0; s < S; s++) {
        if (!fwd[rowI + s]) continue;
        if (next1[s] >= 0 && bwd[rowN + next1[s]]) f = 1;
        if (next0[s] >= 0 && bwd[rowN + next0[s]]) e = 1;
        if (f && e) break;
      }
      sc.canFill[i] = f;
      sc.canEmpty[i] = e;
    }
    return true;
  }

  // -- Propagation ----------------------------------------------------------
  // Apply line deductions until no line changes. rowDirty / colDirty say
  // which lines may have gained deductions (at the root: all; in a child:
  // only the lines through the changed cell -- the parent grid was already
  // at a fixed point). Every line analysed is marked in `touched` so the
  // caller can refresh its cached placement counts. False on contradiction.
  const lineBuf = new Int8Array(maxN);
  function propagate(grid, rowDirty, colDirty, touched, changedOut) {
    let workFlag = true;
    while (workFlag) {
      workFlag = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        touched.rows[y] = 1;
        const base = y * W;
        for (let x = 0; x < W; x++) lineBuf[x] = grid[base + x];
        if (!lineAnalyse(lineBuf.subarray(0, W), rowClues[y], 'reach')) return false;
        for (let x = 0; x < W; x++) {
          if (grid[base + x] !== UNKNOWN) continue;
          let v = UNKNOWN;
          if (!sc.canFill[x]) v = EMPTY;
          else if (!sc.canEmpty[x]) v = FILLED;
          if (v !== UNKNOWN) {
            grid[base + x] = v;
            if (changedOut) changedOut.push(base + x);
            colDirty[x] = 1;
            workFlag = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        touched.cols[x] = 1;
        for (let y = 0; y < H; y++) lineBuf[y] = grid[y * W + x];
        if (!lineAnalyse(lineBuf.subarray(0, H), colClues[x], 'reach')) return false;
        for (let y = 0; y < H; y++) {
          const idx = y * W + x;
          if (grid[idx] !== UNKNOWN) continue;
          let v = UNKNOWN;
          if (!sc.canFill[y]) v = EMPTY;
          else if (!sc.canEmpty[y]) v = FILLED;
          if (v !== UNKNOWN) {
            grid[idx] = v;
            if (changedOut) changedOut.push(idx);
            rowDirty[y] = 1;
            workFlag = true;
          }
        }
      }
    }
    return true;
  }

  const newTouched = () => ({ rows: new Uint8Array(H), cols: new Uint8Array(W) });
  const allDirty = () => ({
    rows: new Uint8Array(H).fill(1),
    cols: new Uint8Array(W).fill(1),
  });

  // -- Placement-count cache --------------------------------------------------
  // cache.rowInfo[y] / colInfo[x] hold { total, fillWays, emptyWays } for a
  // line as last counted. A line's counts stay exact until one of its cells
  // changes: applying a line's own deductions never changes its placement
  // set, and any change through a crossing line re-analyses it during
  // propagation, marking it touched so its counts are refreshed here.
  // fillWays / emptyWays are filled in lazily for the one branch line.
  function refreshCounts(grid, cache, touched) {
    for (let y = 0; y < H; y++) {
      if (!touched.rows[y] && cache.rowInfo[y] !== null) continue;
      const base = y * W;
      for (let x = 0; x < W; x++) lineBuf[x] = grid[base + x];
      const total = lineAnalyse(lineBuf.subarray(0, W), rowClues[y], 'ways');
      if (total === 0) return false;
      cache.rowInfo[y] = { total, fillWays: null, emptyWays: null };
    }
    for (let x = 0; x < W; x++) {
      if (!touched.cols[x] && cache.colInfo[x] !== null) continue;
      for (let y = 0; y < H; y++) lineBuf[y] = grid[y * W + x];
      const total = lineAnalyse(lineBuf.subarray(0, H), colClues[x], 'ways');
      if (total === 0) return false;
      cache.colInfo[x] = { total, fillWays: null, emptyWays: null };
    }
    return true;
  }

  function fullInfo(grid, isRow, index) {
    if (isRow) {
      const base = index * W;
      for (let x = 0; x < W; x++) lineBuf[x] = grid[base + x];
      lineAnalyse(lineBuf.subarray(0, W), rowClues[index], 'full');
    } else {
      for (let y = 0; y < H; y++) lineBuf[y] = grid[y * W + index];
      lineAnalyse(lineBuf.subarray(0, H), colClues[index], 'full');
    }
    return { fillWays: sc.fillWays, emptyWays: sc.emptyWays };
  }

  // -- Probing ------------------------------------------------------------------
  // For an unknown cell, propagate both of its values on copies of the
  // grid. A value that contradicts itself fixes the other; cells both
  // trials settle identically are settled for good. A worklist drives the
  // probing: a cell is (re)probed only when a line through it has changed
  // since, since otherwise its trials would repeat their earlier result.
  // The initial queue is seeded from `seed` (the lines the propagation
  // just before this call analysed): the parent grid was already probed
  // to a fixed point, so only cells in changed lines can probe any
  // differently. Skipping a probe can only weaken deduction, never make
  // it wrong -- every assignment probing fixes is proven on this grid.
  // Mutates `grid`; every line whose base-grid cells changed is marked in
  // the returned touched set. ok=false when the grid is contradictory.
  function probeAll(grid, seed) {
    const touched = newTouched();
    const inQueue = new Uint8Array(grid.length);
    const queue = [];
    const seedCell = (idx) => {
      if (grid[idx] === UNKNOWN && !inQueue[idx]) {
        queue.push(idx);
        inQueue[idx] = 1;
      }
    };
    for (let y = 0; y < H; y++) {
      if (!seed.rows[y]) continue;
      const base = y * W;
      for (let x = 0; x < W; x++) seedCell(base + x);
    }
    for (let x = 0; x < W; x++) {
      if (!seed.cols[x]) continue;
      for (let y = 0; y < H; y++) seedCell(y * W + x);
    }
    // After the base grid changes, the unknown cells of every analysed
    // line are worth probing again.
    const enqueueLines = (lines) => {
      for (let y = 0; y < H; y++) {
        if (!lines.rows[y]) continue;
        const base = y * W;
        for (let x = 0; x < W; x++) {
          const idx = base + x;
          if (grid[idx] === UNKNOWN && !inQueue[idx]) {
            queue.push(idx);
            inQueue[idx] = 1;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!lines.cols[x]) continue;
        for (let y = 0; y < H; y++) {
          const idx = y * W + x;
          if (grid[idx] === UNKNOWN && !inQueue[idx]) {
            queue.push(idx);
            inQueue[idx] = 1;
          }
        }
      }
    };
    const trialDr = new Uint8Array(H);
    const trialDc = new Uint8Array(W);
    const trialTouched = newTouched();
    let head = 0;
    while (head < queue.length) {
      const idx = queue[head++];
      inQueue[idx] = 0;
      if (grid[idx] !== UNKNOWN) continue;
      const x = idx % W;
      const y = (idx - x) / W;
      let contraValue = -1;
      let filledTrial = null;
      let emptyTrial = null;
      let filledChanged = null;
      let emptyChanged = null;
      for (const v of [FILLED, EMPTY]) {
        const trial = Int8Array.from(grid);
        trial[idx] = v;
        trialDr.fill(0);
        trialDc.fill(0);
        trialDr[y] = 1;
        trialDc[x] = 1;
        trialTouched.rows.fill(0);
        trialTouched.cols.fill(0);
        const changedCells = [];
        const ok = propagate(trial, trialDr, trialDc, trialTouched, changedCells);
        if (!ok) {
          contraValue = v;
          break;
        }
        if (v === FILLED) {
          filledTrial = trial;
          filledChanged = changedCells;
        } else {
          emptyTrial = trial;
          emptyChanged = changedCells;
        }
      }
      if (contraValue !== -1) {
        grid[idx] = contraValue === FILLED ? EMPTY : FILLED;
        const dr = new Uint8Array(H);
        const dc = new Uint8Array(W);
        dr[y] = 1;
        dc[x] = 1;
        const t = newTouched();
        if (!propagate(grid, dr, dc, t, null)) return { ok: false, touched };
        mergeTouched(touched, t);
        enqueueLines(t);
        continue;
      }
      // Both values are possible: anything they settle the same way is
      // true under either, so it can be fixed in the base grid. Only cells
      // a trial actually changed can be common ground.
      const inFilled = new Set(filledChanged);
      const forced = [];
      for (const j of emptyChanged) {
        if (inFilled.has(j) && filledTrial[j] === emptyTrial[j]) forced.push(j);
      }
      if (forced.length > 0) {
        const dr = new Uint8Array(H);
        const dc = new Uint8Array(W);
        for (const j of forced) {
          grid[j] = filledTrial[j];
          const fx = j % W;
          dr[(j - fx) / W] = 1;
          dc[fx] = 1;
        }
        const t = newTouched();
        if (!propagate(grid, dr, dc, t, null)) return { ok: false, touched };
        mergeTouched(touched, t);
        enqueueLines(t);
      }
    }
    return { ok: true, touched };
  }

  function mergeTouched(dst, src) {
    for (let y = 0; y < H; y++) if (src.rows[y]) dst.rows[y] = 1;
    for (let x = 0; x < W; x++) if (src.cols[x]) dst.cols[x] = 1;
  }

  // -- Hybrid row search ----------------------------------------------------
  // Assign whole rows, top to bottom, and run full line propagation after
  // every assigned row, so a wrong row is contradicted within a level or
  // two instead of deep in a cell-by-cell search. Inside a row, placements
  // are enumerated left to right under automaton discipline: the row's own
  // state set and suffix feasibility table (from the row's fixed cells),
  // and for every column its live prefix state set -- the states the
  // column's assigned rows can leave it in -- filtered by the column's
  // suffix feasibility table over the working grid's fixed cells. A column
  // whose state set empties prunes the placement at once. Bounded by a
  // step count (row levels plus enumerated cells), never the clock.
  function hybridSolve(grid0, stepCap) {
    const colAutos = colClues.map(buildAutomaton);
    const rowAutos = rowClues.map(buildAutomaton);
    const steps = { n: 0 };
    const rowAssign = new Int8Array(W);

    function dfsRow(G, y) {
      if (++steps.n > stepCap) throw PROFILE_EXHAUSTED;
      if (y === H) return G; // every row assigned and feasible: a solution
      // Propagate what the last assigned row changed (at the root: all).
      const dr = new Uint8Array(H);
      const dc = new Uint8Array(W).fill(1);
      if (y === 0) dr.fill(1);
      else dr[y - 1] = 1;
      if (!propagate(G, dr, dc, newTouched(), null)) return null;
      let open = false;
      for (let i = 0; i < G.length; i++) if (G[i] === UNKNOWN) { open = true; break; }
      if (!open) return G; // propagation finished the puzzle

      // Column machinery over the working grid's fixed cells.
      const colFeas = new Array(W);
      const colStates = new Array(W);
      const colFixed = new Int8Array(H);
      for (let x = 0; x < W; x++) {
        const a = colAutos[x];
        for (let r = 0; r < H; r++) colFixed[r] = G[r * W + x];
        colFeas[x] = lineFeas(a, colFixed);
        let set = new Uint8Array(a.S);
        set[0] = 1;
        for (let r = 0; r < y; r++) {
          const v = G[r * W + x];
          const next = v === FILLED ? a.next1 : a.next0;
          const ns = new Uint8Array(a.S);
          for (let s = 0; s < a.S; s++) {
            if (!set[s]) continue;
            const t = next[s];
            if (t >= 0) ns[t] = 1;
          }
          set = ns;
        }
        let any = false;
        for (let s = 0; s < a.S; s++) if (set[s] && colFeas[x][y * a.S + s]) { any = true; break; }
        if (!any) return null; // the assigned prefix kills this column
        colStates[x] = set;
      }

      const auto = rowAutos[y];
      const fixed = new Int8Array(W);
      for (let x = 0; x < W; x++) fixed[x] = G[y * W + x];
      const feas = lineFeas(auto, fixed);
      if (!feas[0]) return null;
      const rowSet = new Uint8Array(auto.S);
      rowSet[0] = 1;
      return dfsCell(G, y, 0, rowSet, feas, fixed, colFeas, colStates);
    }

    function dfsCell(G, y, x, rowSet, feas, fixed, colFeas, colStates) {
      if (++steps.n > stepCap) throw PROFILE_EXHAUSTED;
      if (x === W) {
        const G2 = Int8Array.from(G);
        for (let i = 0; i < W; i++) G2[y * W + i] = rowAssign[i];
        return dfsRow(G2, y + 1);
      }
      const auto = rowAutos[y];
      const S = auto.S;
      const cAuto = colAutos[x];
      const cFeas = colFeas[x];
      const fx = fixed[x];
      // Candidate values; with both open, try first the one that leaves
      // fewer column states alive (the more constraining choice).
      let first = FILLED;
      if (fx !== UNKNOWN) first = fx;
      else {
        const alive = (v) => {
          const next = v === FILLED ? cAuto.next1 : cAuto.next0;
          let c = 0;
          const set = colStates[x];
          for (let s = 0; s < cAuto.S; s++) {
            if (set[s] && next[s] >= 0 && cFeas[(y + 1) * cAuto.S + next[s]]) c++;
          }
          return c;
        };
        if (alive(EMPTY) < alive(FILLED)) first = EMPTY;
      }
      const tries = fx !== UNKNOWN ? [fx] : [first, first === FILLED ? EMPTY : FILLED];
      for (const v of tries) {
        const next = v === FILLED ? auto.next1 : auto.next0;
        const newRowSet = new Uint8Array(S);
        let any = false;
        for (let s = 0; s < S; s++) {
          if (!rowSet[s]) continue;
          const t = next[s];
          if (t >= 0 && feas[(x + 1) * S + t]) {
            newRowSet[t] = 1;
            any = true;
          }
        }
        if (!any) continue;
        const cNext = v === FILLED ? cAuto.next1 : cAuto.next0;
        const oldColSet = colStates[x];
        const newColSet = new Uint8Array(cAuto.S);
        let cAny = false;
        for (let s = 0; s < cAuto.S; s++) {
          if (!oldColSet[s]) continue;
          const t = cNext[s];
          if (t >= 0 && cFeas[(y + 1) * cAuto.S + t]) {
            newColSet[t] = 1;
            cAny = true;
          }
        }
        if (!cAny) continue;
        colStates[x] = newColSet;
        rowAssign[x] = v;
        const solved = dfsCell(G, y, x + 1, newRowSet, feas, fixed, colFeas, colStates);
        if (solved !== null) return solved;
        colStates[x] = oldColSet;
      }
      return null;
    }

    return dfsRow(Int8Array.from(grid0), 0);
  }

  // -- Search -------------------------------------------------------------------
  function search(grid, cache, rowDirty, colDirty, depth) {
    const touched = newTouched();
    if (!propagate(grid, rowDirty, colDirty, touched)) return null;
    if (!refreshCounts(grid, cache, touched)) return null;
    if (depth <= PROBE_DEPTH) {
      const probe = probeAll(grid, touched);
      if (!probe.ok) return null;
      if (!refreshCounts(grid, cache, probe.touched)) return null;
    }

    // The most constrained line that still has unknown cells.
    let best = null;
    for (let y = 0; y < H; y++) {
      const base = y * W;
      let open = false;
      for (let x = 0; x < W; x++) if (grid[base + x] === UNKNOWN) { open = true; break; }
      if (!open) continue;
      const info = cache.rowInfo[y];
      if (best === null || info.total < best.total) best = { total: info.total, isRow: true, index: y };
    }
    for (let x = 0; x < W; x++) {
      let open = false;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) { open = true; break; }
      if (!open) continue;
      const info = cache.colInfo[x];
      if (best === null || info.total < best.total) best = { total: info.total, isRow: false, index: x };
    }
    if (best === null) return grid; // no unknown cells: solved

    // Branch on the cell of that line whose two values are most balanced
    // (largest smaller side), trying the better-supported value first.
    const ways = fullInfo(grid, best.isRow, best.index);
    let cellPos = -1;
    let cellScore = -1;
    let firstValue = FILLED;
    const len = best.isRow ? W : H;
    for (let i = 0; i < len; i++) {
      const idx = best.isRow ? best.index * W + i : i * W + best.index;
      if (grid[idx] !== UNKNOWN) continue;
      const f = ways.fillWays[i];
      const e = ways.emptyWays[i];
      const score = Math.min(f, e);
      if (score > cellScore) {
        cellScore = score;
        cellPos = idx;
        firstValue = f >= e ? FILLED : EMPTY;
      }
    }
    if (cellPos < 0) return grid; // cannot happen: the line had unknown cells

    const cellX = cellPos % W;
    const cellY = (cellPos - cellX) / W;
    for (const value of [firstValue, firstValue === FILLED ? EMPTY : FILLED]) {
      if (budget.nodes <= 0) {
        budget.exhausted = true;
        return null;
      }
      budget.nodes--;
      const next = Int8Array.from(grid);
      next[cellPos] = value;
      const childCache = { rowInfo: cache.rowInfo.slice(), colInfo: cache.colInfo.slice() };
      const childRows = new Uint8Array(H);
      const childCols = new Uint8Array(W);
      childRows[cellY] = 1;
      childCols[cellX] = 1;
      const solved = search(next, childCache, childRows, childCols, depth + 1);
      if (solved !== null) return solved;
      if (budget.exhausted) return null;
    }
    return null;
  }

  // -- Local search ---------------------------------------------------------
  // Coordinate descent over row placements. Invariant: every row always
  // satisfies its clue (rows are only ever replaced by automaton paths),
  // and cells the closure proved fixed are never moved (infinite cost).
  // For each column, a forward/backward min-cost pass over its automaton
  // gives, for every cell, the cheapest way to complete that column with
  // the cell set to 0 or to 1; the column's own minimum is its flip
  // distance to validity, and the sum over columns is the energy (0 = a
  // full solution). Each sweep then re-places every row by a shortest-path
  // DP against the current per-cell column costs. Stalls are escaped by
  // deterministic "kicks" that temporarily force a few cells of the worst
  // column to their cheaper value. All randomness comes from a fixed-seed
  // PRNG seeded by a hash of the clues, so runs are byte-identical.
  function localSolve(grid0, sweepCap) {
    const INF = 1e9;
    const colAutos = colClues.map(buildAutomaton);
    const rowAutos = rowClues.map(buildAutomaton);
    let seed = 2166136261 >>> 0;
    for (let y = 0; y < H; y++) for (const b of rowClues[y]) { seed ^= b + 0x9e3779b9; seed = Math.imul(seed, 16777619) >>> 0; }
    for (let x = 0; x < W; x++) for (const b of colClues[x]) { seed ^= b + 0x85ebca6b; seed = Math.imul(seed, 16777619) >>> 0; }
    let rngState = seed;
    const rnd = () => {
      rngState = (Math.imul(rngState, 1664525) + 1013904223) >>> 0;
      return rngState / 4294967296;
    };

    const maxS = Math.max(...rowAutos.map((a) => a.S), ...colAutos.map((a) => a.S));
    const F = new Int32Array((Math.max(W, H) + 1) * maxS);
    const B = new Int32Array((Math.max(W, H) + 1) * maxS);
    const cellCost = new Int32Array(W * H * 2); // [.., 0]=EMPTY cost, 1=FILLED
    const colCost = new Int32Array(W);
    const G = new Int8Array(W * H);
    const kickVal = new Int8Array(W * H).fill(UNKNOWN); // temporary overrides

    // Shortest path through a line automaton with per-cell value costs;
    // writes the placement into out (length n, values EMPTY/FILLED) and
    // returns its cost, or INF when no placement exists.
    const prevS = new Int16Array(Math.max(W, H) * maxS);
    const prevV = new Uint8Array(Math.max(W, H) * maxS);
    function placeLine(auto, n, costAt, out) {
      const S = auto.S;
      let cur = new Int32Array(S).fill(INF);
      let nxt = new Int32Array(S).fill(INF);
      cur[0] = 0;
      for (let i = 0; i < n; i++) {
        nxt.fill(INF);
        for (let s = 0; s < S; s++) {
          if (cur[s] >= INF) continue;
          for (let v = 0; v <= 1; v++) {
            const t = v === 1 ? auto.next1[s] : auto.next0[s];
            if (t < 0) continue;
            const c = cur[s] + costAt(i, v);
            if (c < nxt[t]) {
              nxt[t] = c;
              prevS[i * S + t] = s;
              prevV[i * S + t] = v;
            }
          }
        }
        const tmp = cur; cur = nxt; nxt = tmp;
      }
      let best = INF;
      let bs = -1;
      for (let s = 0; s < S; s++) if (auto.accept[s] && cur[s] < best) { best = cur[s]; bs = s; }
      if (bs < 0) return INF;
      for (let i = n - 1; i >= 0; i--) {
        const v = prevV[i * S + bs];
        out[i] = v === 1 ? FILLED : EMPTY;
        bs = prevS[i * S + bs];
      }
      return best;
    }

    // Initial placements: closest to the closure grid, fixed cells forced.
    const rowOut = new Int8Array(Math.max(W, H));
    for (let y = 0; y < H; y++) {
      const c = placeLine(rowAutos[y], W, (i, v) => {
        const cell = grid0[y * W + i];
        const val = v === 1 ? FILLED : EMPTY;
        if (cell !== UNKNOWN) return val === cell ? 0 : INF;
        return v === 1 ? 1 : 0; // slight EMPTY bias on open cells
      }, rowOut);
      if (c >= INF) return null; // closure grid inconsistent (cannot happen)
      for (let i = 0; i < W; i++) G[y * W + i] = rowOut[i];
    }

    function columnCosts() {
      let energy = 0;
      for (let x = 0; x < W; x++) {
        const a = colAutos[x];
        const S = a.S;
        for (let i = 0; i <= H; i++) for (let s = 0; s < S; s++) { F[i * S + s] = INF; B[i * S + s] = INF; }
        F[0] = 0;
        for (let i = 0; i < H; i++) {
          const bit = G[i * W + x] === FILLED ? 1 : 0;
          for (let s = 0; s < S; s++) {
            const fs = F[i * S + s];
            if (fs >= INF) continue;
            for (let v = 0; v <= 1; v++) {
              const t = v === 1 ? a.next1[s] : a.next0[s];
              if (t < 0) continue;
              const c = fs + (bit === v ? 0 : 1);
              if (c < F[(i + 1) * S + t]) F[(i + 1) * S + t] = c;
            }
          }
        }
        for (let s = 0; s < S; s++) B[H * S + s] = a.accept[s] ? 0 : INF;
        for (let i = H - 1; i >= 0; i--) {
          const bit = G[i * W + x] === FILLED ? 1 : 0;
          for (let s = 0; s < S; s++) {
            let best = INF;
            for (let v = 0; v <= 1; v++) {
              const t = v === 1 ? a.next1[s] : a.next0[s];
              if (t < 0) continue;
              const c = (bit === v ? 0 : 1) + B[(i + 1) * S + t];
              if (c < best) best = c;
            }
            B[i * S + s] = best;
          }
        }
        let cc = INF;
        for (let s = 0; s < S; s++) if (a.accept[s] && F[H * S + s] < cc) cc = F[H * S + s];
        colCost[x] = cc;
        energy += cc;
        for (let y = 0; y < H; y++) {
          const bit = G[y * W + x] === FILLED ? 1 : 0;
          for (let v = 0; v <= 1; v++) {
            let best = INF;
            for (let s = 0; s < S; s++) {
              const fs = F[y * S + s];
              if (fs >= INF) continue;
              const t = v === 1 ? a.next1[s] : a.next0[s];
              if (t < 0) continue;
              const c = fs + (bit === v ? 0 : 1) + B[(y + 1) * S + t];
              if (c < best) best = c;
            }
            cellCost[(y * W + x) * 2 + v] = best;
          }
        }
      }
      return energy;
    }

    let energy = columnCosts();
    if (energy === 0) return G;
    let bestEnergy = energy;
    let stall = 0;
    let kicks = 0;
    for (let sweep = 0; sweep < sweepCap; sweep++) {
      for (let y = 0; y < H; y++) {
        placeLine(rowAutos[y], W, (i, v) => {
          const idx = y * W + i;
          const fixed = grid0[idx];
          const val = v === 1 ? FILLED : EMPTY;
          if (fixed !== UNKNOWN && val !== fixed) return INF;
          if (kickVal[idx] !== UNKNOWN && val !== kickVal[idx]) return INF;
          return cellCost[idx * 2 + v];
        }, rowOut);
        for (let i = 0; i < W; i++) G[y * W + i] = rowOut[i];
      }
      kickVal.fill(UNKNOWN);
      energy = columnCosts();
      if (energy === 0) return G;
      if (energy < bestEnergy) {
        bestEnergy = energy;
        stall = 0;
      } else if (++stall >= 10) {
        stall = 0;
        if (++kicks > 80) return null;
        // Kick: force a few improvable cells of the worst column.
        let wx = 0;
        for (let x = 1; x < W; x++) if (colCost[x] > colCost[wx]) wx = x;
        const cand = [];
        for (let y = 0; y < H; y++) {
          const idx = y * W + wx;
          if (grid0[idx] !== UNKNOWN) continue;
          const cur = G[idx] === FILLED ? 1 : 0;
          if (cellCost[idx * 2 + (1 - cur)] < cellCost[idx * 2 + cur]) cand.push(y);
        }
        for (let k = 0; k < 4 && cand.length > 0; k++) {
          const pick = cand.splice(Math.floor(rnd() * cand.length), 1)[0];
          kickVal[pick * W + wx] = G[pick * W + wx] === FILLED ? EMPTY : FILLED;
        }
      }
    }
    return null;
  }

  // -- Drive one puzzle ---------------------------------------------------------
  // Phase 1: propagation + probing closure. Phase 2: on wide-open grids,
  // the local search; then the hybrid row search over the cells the
  // closure fixed. Phase 3: the cell-branching search, kept as a fallback.
  // Any phase may spend the work budget; the catch below then produces
  // the line-solved fallback grid.
  const fresh = () => new Int8Array(W * H).fill(UNKNOWN);
  let closureUnknowns = -1; // -1: the closure never completed
  try {
    const grid = fresh();
    const d = allDirty();
    const rootTouched = newTouched();
    if (propagate(grid, d.rows, d.cols, rootTouched)) {
      const probe = probeAll(grid, rootTouched);
      if (probe.ok) {
        let unknowns = 0;
        for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknowns++;
        closureUnknowns = unknowns;
        if (unknowns === 0) return grid;
        // The local search only pays off on wide-open grids; when the
        // closure leaves few cells open, the row search is faster.
        if (unknowns >= LOCAL_MIN_UNKNOWNS) {
          const local = localSolve(grid, LOCAL_SWEEP_CAP);
          if (local !== null) return local;
        }
        // Refill the work pool so the closure's cost cannot starve the
        // search phases that follow.
        work.left = Math.max(work.left, SEARCH_WORK_ALLOWANCE);
        let profiled = null;
        try {
          profiled = hybridSolve(grid, HYBRID_STEP_CAP);
        } catch (e) {
          if (e !== PROFILE_EXHAUSTED) throw e;
        }
        if (profiled !== null) return profiled;
      }
    }
    // The cell search only runs when the closure left a manageable
    // residue; on a wide-open grid it has never finished within budget,
    // and its budget is better saved for the remaining instances.
    if (closureUnknowns >= 0 && closureUnknowns < LOCAL_MIN_UNKNOWNS) {
      const cache = { rowInfo: new Array(H).fill(null), colInfo: new Array(W).fill(null) };
      const d2 = allDirty();
      const solved = search(fresh(), cache, d2.rows, d2.cols, 0);
      if (solved !== null) return solved;
    }
  } catch (e) {
    if (e !== EXHAUSTED) throw e;
  }
  // Fallback: the line-solved grid with unknown cells emptied. The work
  // budget is refilled just enough for this one propagation.
  const grid = fresh();
  work.left = Math.max(work.left, 100000);
  const d = allDirty();
  propagate(grid, d.rows, d.cols, newTouched());
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) grid[i] = EMPTY;
  return grid;
}

// ---------------------------------------------------------------------------
// Instance I/O.
// ---------------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function gridText(grid, width, height) {
  const rows = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) row += grid[y * width + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  return rows.join('\n') + '\n';
}

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Budgets for the whole set, spent in instance order; each instance also
// has its own caps so one hard puzzle cannot starve the rest. All budgets
// count work (line analyses, branch nodes), never time.
const GLOBAL_NODE_BUDGET = 400000;
const PER_PUZZLE_NODE_CAP = 120000;
const PER_PUZZLE_WORK_CAP = 200000;
// On the largest grids the probing closure buys almost nothing (measured:
// single-digit cells fixed on 60x60+ instances) while costing the most
// line analyses, so those instances get a smaller phase-1 pool; the
// search phases refill their own allowance afterwards.
const BIG_GRID_CELLS = 2500;
const BIG_PUZZLE_WORK_CAP = 40000;

const budget = { nodes: GLOBAL_NODE_BUDGET, exhausted: false };
for (const id of readdirSync(INPUT_DIR).sort()) {
  const text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
  const { width, height, rows, cols } = parsePuzzle(text);
  const before = budget.nodes;
  const workCap = width * height > BIG_GRID_CELLS ? BIG_PUZZLE_WORK_CAP : PER_PUZZLE_WORK_CAP;
  const perPuzzle = { nodes: Math.min(PER_PUZZLE_NODE_CAP, before), work: workCap, exhausted: false };
  const grid = solvePuzzle(width, height, rows, cols, perPuzzle);
  budget.nodes = before - (Math.min(PER_PUZZLE_NODE_CAP, before) - perPuzzle.nodes);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridText(grid, width, height));
}
