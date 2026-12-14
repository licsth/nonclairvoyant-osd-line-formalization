# Lean formalization: nonclairvoyant online service with delay on the line

This repository formalizes, in Lean 4 + Mathlib, the two main theorems of the paper _Tight Bounds for Non-Clairvoyant Service with Delay on the Line_. On the uniform line with `n` points, the competitive ratio of nonclairvoyant algorithms for online service with delay is `Θ(log n / log log n)`:

- **upper bound**: there is a deterministic, nonclairvoyant, `O(log n / log log n)`-competitive algorithm (ReluctantSweeper), and
- **lower bound**: every randomized nonclairvoyant algorithm has competitive ratio `Ω(log n / log log n)` against an oblivious adversary.

The proofs use no axioms beyond the standard ones of Lean and Mathlib.

## The main theorems

Both theorems are in [`OSD.lean`](OSD.lean), in the namespace `ServiceWithDelay`.

`nonclairvoyant_line_upper_bound` states: there is a deterministic algorithm for the uniform lines that is

- **online**: its moves up to time `t` depend only on the requests that have arrived by time `t`,
- **nonclairvoyant**: its moves up to time `t` depend only on the positions and arrival times of these requests and on the delay they have accumulated by time `t`, and
- **`ratio`-competitive**: on the uniform line with `n` points, its cost is at most `ratio n` times the cost of any feasible schedule, plus a constant that depends only on `n`,

where `ratio n = O(log n / log log n)`.

```lean
theorem nonclairvoyant_line_upper_bound :
    ∃ (algorithm : Algorithm uniformLines) (ratio : ℕ → NNReal),
      algorithm.Online ∧ algorithm.Nonclairvoyant ∧ algorithm.Competitive ratio ∧
      ((ratio ·) : ℕ → ℝ) =O[atTop] fun n : ℕ => log n / log (log n)
```

`nonclairvoyant_line_lower_bound` states: if a randomized nonclairvoyant algorithm for the uniform lines is `ratio`-competitive, then `log n / log log n = O(ratio n)`.

```lean
theorem nonclairvoyant_line_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (algorithm : RandomizedAlgorithm uniformLines Ω)
    (nonclairvoyant : algorithm.Nonclairvoyant) {ratio : ℕ → NNReal}
    (competitive : algorithm.Competitive ratio) :
    (fun n : ℕ => log n / log (log n)) =O[atTop] ((ratio ·) : ℕ → ℝ)
```

The proof of the upper bound gives the explicit ratio `6 (4γ + 12 ⌈log_b n⌉ + 1)` with additive constant `0`, where `b = log₂ n / log₂ log₂ n` (for `n ≥ 16`) and `γ = 336 b`. The proof of the lower bound gives `ratio (n + 1) ≥ c / 32` on the line with `n + 1` points, where `c ≥ ln n / (4 ln ln n)` for `n ≥ 16`.

## How to check it

A reader has to check that the statements say what they should and that the proofs use no hidden assumptions. The Lean kernel checks the rest.

### 1. Read the trusted files (about 320 lines)

- [`OSD.lean`](OSD.lean): the two statements above.
- [`Model/MetricSpaces.lean`](Model/MetricSpaces.lean): finite metric spaces on the points `0, 1, …, n - 1`, path lengths, the uniform line, and the class of uniform lines.
- [`Model/ProblemDefinition.lean`](Model/ProblemDefinition.lean): requests and instances, moves and schedules, their cost and feasibility.
- [`Model/Algorithms.lean`](Model/Algorithms.lean): deterministic and randomized algorithms, online, nonclairvoyant, expected cost and competitive.

The files in `Model/` import only Mathlib. They use no custom notation. Everything else is proof. This includes the algorithm itself: the upper bound asserts that an algorithm _exists_, so its definition does not need to be checked. [`Algorithms/ReluctantSweeper.lean`](Algorithms/ReluctantSweeper.lean) defines it, for readers who want to see which algorithm the proof uses.

### 2. Build the proof

Install Lean via [elan](https://github.com/leanprover/elan); the toolchain (`lean-toolchain`, Lean `v4.36.0`) and Mathlib version (`lake-manifest.json`) are pinned. Then run

```sh
lake exe cache get   # download compiled Mathlib
lake build
```

The build succeeds without errors. The library contains no `sorry`, `native_decide` or `unsafe`.

### 3. Check the axioms

Create a file `Axioms.lean` containing

```lean
import OSD
#print axioms ServiceWithDelay.nonclairvoyant_line_upper_bound
#print axioms ServiceWithDelay.nonclairvoyant_line_lower_bound
```

and run `lake env lean Axioms.lean`. For both theorems, the output lists `propext`, `Classical.choice` and `Quot.sound` (the standard axioms of Lean and Mathlib) and nothing else.

## Modelling choices

The files in `Model/` transcribe the paper's problem definition. The following choices are not immediate from it:

- **Points** are `0, 1, …, n - 1` (`FiniteMetric n`); the paper uses `1, …, n`. Algorithms are written for a class of metric spaces, here the uniform lines (`uniformLines`), and are only judged on instances of that class.
- **Schedules** are a start point and a list of moves `(time, target)`; several moves at the same time form a walk. The server serves only the points it stops at, not those it passes. On the line this does not change the optimum, since a move can be split into unit steps at the same cost. Requests arriving at time `t` arrive before the moves at time `t`.
- **The comparator** is any feasible schedule, so the bounds hold for an optimal one.
- **Online and nonclairvoyant**: instances that agree up to time `t` get the same moves up to `t`. For nonclairvoyant, the arrived requests only need the same positions, arrival times and delay values up to `t` (`Instance.AgreeUpTo`).
- **Randomized algorithms** draw their bits from a probability space independently of the instance (oblivious adversary) and are nonclairvoyant if every outcome is.
- **Competitive** allows an additive constant that depends on `n`, unlike the paper. The upper bound holds with additive constant `0`, and the lower bound holds despite the constant.

## The proof

### Upper bound

The algorithm (`ReluctantSweeper.schedule` in [`Algorithms/ReluctantSweeper.lean`](Algorithms/ReluctantSweeper.lean)) is ReluctantSweeper, written as an event loop: it repeatedly performs the next arrival or service, whichever comes first. The proof under [`Proofs/Line/Upper`](Proofs/Line/Upper) follows the paper. With `M_end` the total movement of the virtual home:

```text
RS ≤ 2 (4γ + 12 ⌈log_b n⌉ + 1) · M_end        (ReluctantSweeper.cost_le)
M_end ≤ 3 OPT                                  (ReluctantSweeper.virtualMotion_le)
```

Together they give the ratio `6 (4γ + 12 ⌈log_b n⌉ + 1)` (`ReluctantSweeper.cost_le_ratio_mul`), which is `O(log n / log log n)` (`ReluctantSweeper.ratio_isBigO`). The algorithm is feasible (`ReluctantSweeper.feasible_schedule`) and nonclairvoyant (`ReluctantSweeper.schedule_upTo_eq`).

### Lower bound

The random instance (`LowerBound.randomInstance` in [`Proofs/Line/Lower/Instance.lean`](Proofs/Line/Lower/Instance.lean)) is the paper's construction, repeated in `m` phases with independent coins. On it, every deterministic nonclairvoyant algorithm pays at least `mcn/8` in expectation (`LowerBound.alg_cost_ge`), and a feasible schedule costs at most `4mn` in expectation (`LowerBound.opt_cost_le`). Yao's principle (`ServiceWithDelay.yao`, proved in [`Proofs/Basic/Yao.lean`](Proofs/Basic/Yao.lean)) turns this into `ratio (n + 1) ≥ c/32` (`LowerBound.classes_div_le_ratio_uniformLine`), as `m` grows.

[`CORRESPONDENCES.md`](CORRESPONDENCES.md) lists, for each result of the paper, the Lean declarations that prove it.

### Differences from the paper

The algorithm follows the paper's Algorithm 1. The differences, explained in the header of [`ReluctantSweeper.lean`](Algorithms/ReluctantSweeper.lean), are:

- **Ties.** If both sides are full, the service is on side `+1`. Arrivals come before services at the same time. A request that arrives at the home is served at once.
- **Walks** stop at points of the line: their ends are cut off at the ends of the line, and a sweep at scale `k` reaches `⌊3 b^(k+1)⌋`. The server walks in unit steps, so it stops at, and serves, every point it passes.

The proofs follow the paper's proofs and keep their constants, with these differences:

- **The reluctance** is fixed to `γ = 336 b` in all lemmas, where the paper assumes `γ ≥ 48 b` or `γ ≥ 336 b`.
- **Stronger bounds.** Some lemmas bound a quantity by a part of `OPT` only: the unvisited services by `4 OPT_delay`, the towards services by `OPT_move + M_away`, the downcrossings by `OPT_move + M_end`.
- **Deadlines become steep delays.** The model has only continuous delay functions, so in the lower bound a request with deadline `d` gets the delay function that is `0` up to `d` and then grows with slope `2n`. This is the reduction from deadlines to delays pointed out in the paper.
- **Index shift.** The lower bound is proved on the line with the points `0, …, n`: point `p`, step `t` and class `j` in Lean are point `p + 1`, step `t + 1` and class `j + 1` of the paper.
- **Phases.** The lower bound's instance is repeated `m` times to account for additive constants in the competitive ratio.

## AI disclosure

The Lean code and its documentation were written by Claude Opus 5.5.
The authors guided the design and independently verified the correctness of the Lean modelling of nonclairvoyant online service with delay.
