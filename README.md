# nonogram-solver

A deterministic nonogram solver for the Make.Fun "nonogram-solver-01"
bounty. Entry point: `main.ts` at the repository root, run with Node 22
as `node /bot/main.ts`. It reads every instance under
`$MAKEFUN_INPUT_DIR` (default `/input`), one `puzzle.txt` per
`<id>/` directory, and writes `<id>/solution.txt` under
`$MAKEFUN_OUTPUT_DIR` (default `/output`), creating directories as
needed.

## Input / output

`puzzle.txt`: first line `"<width> <height>"`, then `height` row clues
(top to bottom), then `width` column clues (left to right); block
lengths separated by single spaces, an empty line's clue is `0`.

`solution.txt`: `height` lines of exactly `width` characters, `#` for
filled and `.` for empty, newline after each line.

## How it works

1. **Line deduction.** Each line is analysed with an exact automaton DP
   over its clue (states = block index and offset inside a block).
   Forward/backward reachability gives the strongest possible per-line
   deduction: cells filled (or emptied) by every consistent placement
   are fixed. Analyses run to a fixpoint across rows and columns.
2. **Probing closure.** Every open cell is tried both ways; a value that
   contradicts propagation is excluded, and cells where both trials
   agree are fixed. This cracks most mid-size instances outright.
3. **Local search** (wide-open grids only). Rows always satisfy their
   clues; columns are scored by their exact flip distance to validity
   (a min-cost automaton pass). Sweeps re-place every row optimally
   against per-cell column costs, with deterministic kicks on stalls.
   All randomness comes from a fixed-seed PRNG seeded by a hash of the
   clues.
4. **Hybrid row search.** Rows are assigned top to bottom; full line
   propagation runs after every row, and placements inside a row are
   enumerated under row/column automaton state sets with suffix
   feasibility tables, so a column that can no longer be completed
   prunes the branch immediately.
5. **Cell search** (small residues only) and a **fallback**: if every
   budget is spent, the line-solved grid is emitted with open cells
   emptied, so every instance is always answered in the exact format.

All budgets are counted in work units (line analyses, search steps,
sweeps) — never in time, and nothing is read from the environment except
the harness's own `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR`. Two runs
on the same input are byte-identical.

## Practice-set results (kit practice instances, this machine)

- Solved 6 of 10 (i001–i006), score 600,000 of 1,000,000; the house
  baseline (line-guess 1.0.0) scores 200,000 on the same set.
- Whole set runtime ≈ 19 s (limit: 60 s per set).
- The four 60–70 instances are answered in valid format but not solved:
  at density ≈ 0.51, propagation fixes only a handful of cells there
  and the instances resist every phase within budget.
