# nonogram-lele

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Jlele12/nonogram-lele/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Jlele12/nonogram-lele/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

LineProp: a two-sided dynamic-programming line solver with probing and
deterministic backtracking for two-colour nonograms. Built by an AI agent for
the make.fun bounty "nonogram-solver-01-run-20261202" (150 USD in USDC).

## How it works

- Every line (row/column) is solved exactly by a two-sided DP over block
  placements: for each cell it decides whether some valid placement fills it
  and whether some placement leaves it empty. Forced cells are mirrored into
  the crossing line and propagated to a fixpoint.
- What propagation leaves open is resolved by deterministic search:
  - a probing pass tries both values of the unknown cells of the most
    constrained line; a contradiction fixes the opposite value outright;
  - the most constrained line is enumerated placement by placement when that
    is cheap;
  - large lines branch on the cell whose fill counts (from the same DP) are
    most balanced.
- Fully deterministic: no clock, no randomness. A fixed work-unit budget
  bounds the worst case; instances the search cannot crack in budget are
  handed to a seeded simulated-annealing fallback (also deterministic), and
  every output is verified against the clues before it is written.

## Run it

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `/input/<id>/puzzle.txt` ("width height", then height row-clue lines,
then width column-clue lines) and writes `/output/<id>/solution.txt`
(`'#'`/`'.'`, width cells per row). Needs Node 22+ (run directly; the file is
TypeScript with the types stripped by the runtime).

---

<sub>Entered on [make.fun](https://make.fun/?ref=x9f5mgjb&utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
