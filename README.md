[![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261206)
[![Rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/mamad665/makefun-rubiks-solver-20261206/rank.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261206)
[![Reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/mamad665/makefun-rubiks-solver-20261206/reward.svg)](https://make.fun/c/rubiks-cube-solver-20261206)

# Rubik's Cube Solver

A two-phase (Kociemba) Rubik's Cube solver in TypeScript for the make.fun
"Build the best Rubik's Cube solver" bounty. It answers every cube of a
10-cube set in one run, aiming for the shortest solutions it can prove or
find inside a fixed, deterministic node budget.

## Method

Each cube is searched in six views (three whole-cube rotations, each also
inverted). In every view an iterative-deepening search over the total move
count enumerates phase-1 arrivals into the `<U,D,R2,L2,F2,B2>` subgroup by
exact depth, and finishes each fresh arrival with an optimal phase-2
search. Pruning uses exact BFS tables (twist/slice, flip/slice,
twist/flip, corner/slice-permutation, edge/slice-permutation), an exact
phase-1 distance ball around the subgroup, and a phase-2
meet-in-the-middle table of every subgroup state within six moves of
solved. Searches are resumable: a shared node budget is spent in ladder
rounds across all cubes and views, cheapest shortenings first, and no
clock or randomness is consulted, so two runs write identical answers.

The twist/flip pruning table ships precomputed (`tables-tf.br`, 4-bit
packed distances, brotli-compressed) because its BFS rebuild is the one
startup cost too large for the time wall; every other table is generated
at startup from the cubie move definitions in `main.ts`.

## Run

Node 22: `node main.ts` with `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR`
set (defaults `/input`, `/output`). Reads `cube.txt` per instance and
writes `solution.txt` per instance.
