# Correspondence between the paper and the Lean proofs

Every theorem, lemma, proposition, corollary and observation of the paper _Tight Bounds for Non-Clairvoyant Service with Delay on the Line_, with the Lean declarations that prove it. Results are referred to by their labels in the LaTeX source of the paper. Paths are relative to the root of the repository, names are relative to the namespace `ServiceWithDelay`. Upper-bound declarations are in the namespace `ReluctantSweeper`, lower-bound declarations in `LowerBound`.

The comparator `OPT` is an arbitrary feasible schedule `S` (`S.Feasible input`). Then `OPT` reads `S.cost input`, `OPT_move` reads `S.moveCost input` and `OPT_delay` reads `S.delayCost input`. In the upper bound, the services of ReluctantSweeper's run are the list `allServices input` of pairs (state at the start of the service, time), or, by index, `ev input j`. The distance `d_λ` of a service is `serviceDist`, its virtual home move `d_λ/γ` is `virtualStep`, and `M_end = (1/γ) ∑_λ d_λ` is `totalVirtualMotion input`. The scale base `b` is `scaleBase n`, the reluctance `γ = 336 b` is `reluctance n`, and the number of scales `⌈log_b n⌉` is `scaleCount n` (`Algorithms/ReluctantSweeper.lean`).

## Section 1: Introduction

### `thm:ub`
* `nonclairvoyant_line_upper_bound` (`OSD.lean`): there is a deterministic, online, nonclairvoyant algorithm for the uniform lines with a ratio `O(log n / log log n)`.
* The algorithm is `ReluctantSweeper.algorithm` (`Proofs/Line/Upper/UniformLine.lean`), whose schedule is `ReluctantSweeper.schedule` (`Algorithms/ReluctantSweeper.lean`).
* The ratio is `ReluctantSweeper.ratio n = 6 (4γ + 12 ⌈log_b n⌉ + 1)` (`Proofs/Line/Upper/Ratio.lean`), with additive constant `0`: `ReluctantSweeper.cost_le_ratio_mul` (`Proofs/Line/Upper/Competitive.lean`) and `ReluctantSweeper.competitive`. It is `O(log n / log log n)` by `ReluctantSweeper.ratio_isBigO`.

### `thm:lb`
* `nonclairvoyant_line_lower_bound` (`OSD.lean`): every randomized, nonclairvoyant, `ratio`-competitive algorithm for the uniform lines has `log n / log log n = O(ratio n)`.
* Its proof: `LowerBound.isBigO_ratio` (`Proofs/Line/Lower/UniformLine.lean`).
* Difference: Lean proves the bound for delay, with the steep delay functions of the lower bound's instance (see `sec:construction`), and not for deadlines.

## Section 2: Model and preliminaries

* The model: `Model/MetricSpaces.lean`, `Model/ProblemDefinition.lean` and `Model/Algorithms.lean`. The modelling choices are explained in `README.md`.
* Non-clairvoyant algorithms are online: `Algorithm.Nonclairvoyant.online` (`Proofs/Basic/Online.lean`).

## Section 3: The algorithm

### `alg:ub`
* `ReluctantSweeper.schedule` (`Algorithms/ReluctantSweeper.lean`), with one service in `ReluctantSweeper.service`. The differences are explained in the header of `Algorithms/ReluctantSweeper.lean`: ties, walks cut off at the ends of the line, and walks in unit steps.

### `def:full`
* `ReluctantSweeper.delayWithin` is `Delay_σ(x)`, `ReluctantSweeper.Full` says that a side is full, and `ReluctantSweeper.criticalDistance` is the distance `d_λ` of the critical request (`Algorithms/ReluctantSweeper.lean`).

### Feasibility and non-clairvoyance (end of `sec:def`)
* Feasible: `ReluctantSweeper.feasible_schedule` (`Proofs/Line/Upper/EventLoop/Run.lean`).
* Non-clairvoyant: `ReluctantSweeper.schedule_upTo_eq` (`Proofs/Line/Upper/EventLoop/Nonclairvoyant.lean`), and `ReluctantSweeper.nonclairvoyant`, `ReluctantSweeper.online` (`Proofs/Line/Upper/UniformLine.lean`).

## Section 4: Proof overview

### `prop:cost`
* `ReluctantSweeper.cost_le` (`Proofs/Line/Upper/Cost/Reduction.lean`): `RS ≤ 2 (4γ + 12 ⌈log_b n⌉ + 1) M_end`.

### `prop:virtualHomeMove`
* `ReluctantSweeper.virtualMotion_le` (`Proofs/Line/Upper/Main/MainLemma.lean`): `M_end ≤ 3 OPT`.
* Difference: Lean fixes `γ = 336 b` instead of assuming `γ ≥ 336 b`.

### Proof of `thm:ub`
* `ReluctantSweeper.cost_le_ratio_mul` (`Proofs/Line/Upper/Competitive.lean`) combines `prop:cost` and `prop:virtualHomeMove`. The asymptotics are `ReluctantSweeper.ratio_isBigO` (`Proofs/Line/Upper/Ratio.lean`).
* `2 ≤ b` and `n ≤ b^⌈log_b n⌉`: `ReluctantSweeper.two_le_scaleBase` and `ReluctantSweeper.le_pow_scaleCount` (`Proofs/Line/Upper/Parameters.lean`).

## Section 5: Proof of `prop:cost`

### `lem:inv`
* `ReluctantSweeper.DelayBounded` (`Proofs/Line/Upper/Cost/WeightInvariant.lean`) is the invariant `Delay_σ(x) ≤ x`. It holds at the start of every service: `ReluctantSweeper.delayBounded_services`.
* Its steps: a service preserves it (`ReluctantSweeper.delayBounded_service`, the proof in `app:inv`), and by continuity it holds until the next service (`ReluctantSweeper.delayBounded_until`).

### `lem:delay`
* `ReluctantSweeper.delayCost_le_moveCost` (`Proofs/Line/Upper/Cost/Reduction.lean`): `RS_delay ≤ RS_move`.
* Its steps (`Proofs/Line/Upper/Cost/Delay.lean`): each service serves delay at most half the length of its excursion and sweeps (`ReluctantSweeper.servedDelay_le`), and the delay cost is at most the delay that the services serve (`ReluctantSweeper.delayCost_le`).

### `obs:exc`
* `ReluctantSweeper.excursions_le` (`Proofs/Line/Upper/Cost/Reduction.lean`): the excursions have total length at most `4γ M_end`.

### `obs:home`
* `ReluctantSweeper.homeMoves_le` (`Proofs/Line/Upper/Cost/Reduction.lean`): the home moves have total length at most `M_end`.

### `lem:sweep`
* `ReluctantSweeper.sweeps_le` (`Proofs/Line/Upper/Cost/Reduction.lean`): the sweeps have total length at most `12 ⌈log_b n⌉ M_end`.
* A single service: `ReluctantSweeper.sweepLength_le`, its sweeps have length at most `12 ∑ b^(k+1)` over its scales.

### Proof of `prop:cost`
* `ReluctantSweeper.cost_le` (`Proofs/Line/Upper/Cost/Reduction.lean`). The length of a service's walk is the sum of excursion, sweeps and home move: `ReluctantSweeper.serviceMoveCost_eq_add`.

## Section 6: Proof of `prop:virtualHomeMove`

The steps of the parallel execution of `RS` and `OPT` are the snapshots `snap input S k` of the timeline `tl input S`, and `pos input S j` is the snapshot just before the `j`-th service (`Proofs/Line/Upper/Main/Setting.lean`). The offset `o - h` at snapshot `k` is `off input S k`, and `OPT`'s position at time `t` is `optPos S t` (`Proofs/Line/Upper/Main/Comparator.lean`). At the same time, `OPT` moves before the services of `RS`.

### `def:types`
* `ReluctantSweeper.Towards` (`Proofs/Line/Upper/Main/Follow.lean`). `M_tow` is `ReluctantSweeper.towardsMotion`, `M_away` is `ReluctantSweeper.awayMotion`, and `M_end = M_tow + M_away` is `ReluctantSweeper.towardsMotion_add_awayMotion`.

### `lem:towards`
* `ReluctantSweeper.towardsMotion_le` (`Proofs/Line/Upper/Main/Follow.lean`): `M_tow ≤ OPT_move + M_away`. The proof (`app:towards`) uses the potential `ReluctantSweeper.followPotential`.
* Difference: Lean bounds `M_tow` by `OPT_move` instead of `OPT`.

### `def:core`
* `ReluctantSweeper.core` (`Proofs/Line/Upper/Main/Unvisited.lean`).
* The cores are disjoint: `ReluctantSweeper.cores_subperm`. Since the request list may contain copies, this says that all cores together form a sub-multiset of the requests.

### `def:witness`
* `ReluctantSweeper.Visited` (`Proofs/Line/Upper/Main/Unvisited.lean`): `OPT` visits the point of a request of the core between the request's arrival and the service, inclusive.
* The witness: `ReluctantSweeper.Witness` and `ReluctantSweeper.exists_witness` (`Proofs/Line/Upper/Main/Witness.lean`), chosen once for all services by `ReluctantSweeper.exists_witnesses` (`Proofs/Line/Upper/Main/Away.lean`).

### `lem:unvisited`
* `ReluctantSweeper.unvisitedDistance_le` (`Proofs/Line/Upper/Main/Unvisited.lean`): `∑_{λ ∈ Λ_unv} d_λ ≤ 4 OPT_delay`.
* Its steps: the core has delay at least `d_λ/4` (`ReluctantSweeper.serviceDist_le_four_coreDelay`), and `OPT` pays at least this delay for an unvisited service (`ReluctantSweeper.delayAt_le_delay`).
* Difference: Lean bounds the sum by `4 OPT_delay` instead of `4 OPT`.

### The level of a visited service
* `ReluctantSweeper.level` (`Proofs/Line/Upper/Main/Witness.lean`), the floor of `log₂` of the distance `ReluctantSweeper.witnessDist` of the witness at the visit.

### `cor:side`
* `ReluctantSweeper.side_run` (`Proofs/Line/Upper/Main/Pending.lean`): a pending request stays on the same side of the home.

### The set `Λ_exc`
* `ReluctantSweeper.Exceptional` (`Proofs/Line/Upper/Main/Level.lean`).

### `lem:level`
* The first inequality, at the visit: `ReluctantSweeper.witness_bounds` (`Proofs/Line/Upper/Main/Witness.lean`).
* The second inequality, at the service: `ReluctantSweeper.level_lemma` (`Proofs/Line/Upper/Main/Level.lean`).

### `lem:cover`
* `ReluctantSweeper.coverage` (`Proofs/Line/Upper/Main/Coverage.lean`): `dist_r(t) < 3b · dist_r(s)`.
* Its proof is an invariant along the run from `s`: `ReluctantSweeper.CoverInv`, preserved by `ReluctantSweeper.coverInv_step`.

### `cor:level`
* `ReluctantSweeper.serviceDist_lt_level` (`Proofs/Line/Upper/Main/Witness.lean`): `d_λ < 24b · 2^(i_λ)`.
* For `λ ∈ Λ_exc`, as used in `lem:away`: `ReluctantSweeper.exceptional_dist` (`Proofs/Line/Upper/Main/Level.lean`), `d_λ < 24b`.

### `lem:charged`
* `ReluctantSweeper.chargedDistance_le` (`Proofs/Line/Upper/Main/Away.lean`): the visited away services that are not in `Λ_exc` have `∑ d_λ ≤ 60b (OPT + M_end)`. The services in this sum are `ReluctantSweeper.IsCharged`.
* The proof (`app:charged`): `ReluctantSweeper.regular_bound` (`Proofs/Line/Upper/Main/Regular.lean`) proves the stronger bound `60b (OPT_move + M_end)`.

### `lem:away`
* `ReluctantSweeper.awayMotion_le` (`Proofs/Line/Upper/Main/Away.lean`): `M_away ≤ (84b/γ)(OPT + M_end)`.

### Proof of `prop:virtualHomeMove`
* `ReluctantSweeper.virtualMotion_le` (`Proofs/Line/Upper/Main/MainLemma.lean`).

## Section 7: The lower bound

### `sec:construction`
* The random instance: `LowerBound.randomInstance` (`Proofs/Line/Lower/Instance.lean`), with the class requests `LowerBound.ClassRequest`. The number of classes `c` is `LowerBound.classes` and the arrival gaps `g_j` are `LowerBound.gap` (`Proofs/Line/Lower/Parameters.lean`). The coins are `LowerBound.weight` (`Proofs/Line/Lower/Coins.lean`), with probability `1/c` (`LowerBound.urgentProb`).
* Difference: points, steps and classes are shifted by `1` (the paper's point `p` is point `p - 1` in Lean). A deadline `d` becomes the delay function that is `0` up to `d` and then grows with slope `2n` (`LowerBound.steepDelay`). The instance is repeated in `m` phases with independent coins, so that the additive constant allowed by the model does not matter.
* `c = Ω(log n / log log n)` (the footnote): `LowerBound.floor_log_div_le_classes` and `LowerBound.log_div_le_classes` (`Proofs/Line/Lower/Parameters.lean`), with natural logarithms and `n ≥ 16`.

### `lem:lb-opt`
* `LowerBound.opt_cost_le` (`Proofs/Line/Lower/OptCost.lean`): `E[OPT] ≤ 4mn` over `m` phases.
* The schedule of the proof: `LowerBound.comparator`, feasible by `LowerBound.comparator_feasible`, with no delay (`LowerBound.comparator_delayCost`) and the move cost `LowerBound.comparator_moveCost`. The number of class requests: `LowerBound.sum_gap_le`.

### `lem:lb-alg`
* `LowerBound.alg_cost_ge` (`Proofs/Line/Lower/AlgCost.lean`): `E[ALG] ≥ mcn/8` over `m` phases.
* The total arrival gap of the class requests: `LowerBound.le_two_mul_sum_gap`.

### Proof of `thm:lb`
* Yao's principle: `yao` (`Proofs/Basic/Yao.lean`), for a finite weighted family of instances, applied in `LowerBound.yao_uniformLine` (`Proofs/Line/Lower/UniformLine.lean`).
* `LowerBound.classes_div_le_ratio_uniformLine`: `ratio (n + 1) ≥ c/32`, letting `m` grow. With `LowerBound.isBigO_of_classes_pred_le`, this gives `LowerBound.isBigO_ratio`.

### `lem:reach`
* The reach `reach_t` is `LowerBound.reach` (`Proofs/Line/Lower/Reach.lean`).
* First part: `LowerBound.gapAt_le_reach`.
* Second part: `LowerBound.sum_reach_add_urgentDelay_le_cost`, `∑_t reach_t` plus the delay of the urgent class requests is at most the cost.
* Difference: with steep delays, an algorithm may skip the point `t` of the forced path in step `t`. Then the forced request pays delay at least `2n`, which is at least the reach (`LowerBound.reach_le_travel_add_forcedDelay`).

### Early and late requests
* `LowerBound.late` (`Proofs/Line/Lower/Reach.lean`).

### `lem:early`
* `LowerBound.early_service` (`Proofs/Line/Lower/Early.lean`): `g(L̄) ≤ 2 ∑_t reach_t`.
* Its steps: one class in one step (`LowerBound.early_class_step_le`), and the geometric sum over the classes (`LowerBound.sum_classes_le_two_mul`).

### `lem:late`
* `LowerBound.late_service` (`Proofs/Line/Lower/Late.lean`): `E[g(L)] ≤ E[∑_t reach_t + D_U]`, where `D_U` is the delay of the urgent class requests (`LowerBound.urgentDelay`).
* First part (`app:service`): `LowerBound.late_urgent_le`, `c · g(L ∩ U) ≤ ∑_t reach_t + D_U` for every outcome of the coins.
* Second part: `LowerBound.expectation_lateUrgentGap`, `E[g(L ∩ U)] = E[g(L)]/c`. Being late does not depend on the request's own coin (`LowerBound.late_update`), because the instances with and without the request urgent agree up to the time it is due (`LowerBound.agreeUpTo_update`). The independence of the coins: `LowerBound.sum_weight_mul_ite_of_indep` (`Proofs/Line/Lower/Coins.lean`).
* Difference: with steep delays, a late urgent request need not be served when it is due; it may pay delay instead. This is why `D_U` appears on the right side, and also in `lem:reach`.

## Appendix B: Deferred proofs for the upper bound

### Proof of `lem:inv` (`app:inv`)
* `ReluctantSweeper.delayBounded_service` (`Proofs/Line/Upper/Cost/WeightInvariant.lean`).

### Proof of `lem:towards` (`app:towards`)
* `ReluctantSweeper.towardsMotion_le` (`Proofs/Line/Upper/Main/Follow.lean`).

### `def:down`
* `ReluctantSweeper.IsDownEnd` (`Proofs/Line/Upper/Main/Downcrossings.lean`): `K` is the end of a downcrossing of the band `[L, U]`. Lean identifies a downcrossing with its end. The bands of the pairs `(i, σ)`, as sets of values of `o - h`, are `ReluctantSweeper.bandLow` and `ReluctantSweeper.bandHigh` (`Proofs/Line/Upper/Main/Regular.lean`).
* Charging a service to a downcrossing: `ReluctantSweeper.Charged` (`Proofs/Line/Upper/Main/Group.lean`).

### `lem:down`
* Inside `ReluctantSweeper.regular_bound` (`Proofs/Line/Upper/Main/Regular.lean`), from:
  * `ReluctantSweeper.card_mul_le_sum_bandLength` (`Proofs/Line/Upper/Main/Downcrossings.lean`): for one band, the downcrossings travel at least `U - L` each inside the band, and are disjoint;
  * `ReluctantSweeper.sum_bandLength_le` and `ReluctantSweeper.bands_disjoint`: the bands of different `(i, σ)` are disjoint, so the lengths inside them add up to at most the length of the path;
  * `ReluctantSweeper.pathLength_offsets_le` (`Proofs/Line/Upper/Main/Setting.lean`): `o - h` travels at most `OPT_move + M_end`.
* Difference: the length that `o - h` travels inside a band is measured with the Lebesgue measure (`ReluctantSweeper.bandLength`), and the bound is `OPT_move + M_end` instead of `OPT + M_end`.

### `lem:group`
* `ReluctantSweeper.group_bound` (`Proofs/Line/Upper/Main/Group.lean`): the services charged to one downcrossing have `∑ d_λ < 30b · 2^(i_D)`.
* Its steps: consecutive witnesses are more than `d_λ` apart (`ReluctantSweeper.growth`), and the sum telescopes (`ReluctantSweeper.sum_le_last_add`).

### Proof of `lem:charged`
* `ReluctantSweeper.regular_bound` (`Proofs/Line/Upper/Main/Regular.lean`), used in `ReluctantSweeper.chargedDistance_le` (`Proofs/Line/Upper/Main/Away.lean`).

## Appendix C: Deferred proofs for the lower bound

### Proof of `lem:late` (`app:service`)
* `LowerBound.late_urgent_le` and `LowerBound.expectation_lateUrgentGap` (`Proofs/Line/Lower/Late.lean`), see `lem:late`.

## Definitions

| paper | Lean |
| --- | --- |
| `sec:model` (instances, schedules, cost, non-clairvoyance, competitiveness) | `Model/` |
| uniform line | `uniformLine` (`Model/MetricSpaces.lean`) |
| `alg:ub` | `ReluctantSweeper.schedule` (`Algorithms/ReluctantSweeper.lean`) |
| `Delay_σ(x)`, full (`def:full`) | `ReluctantSweeper.delayWithin`, `ReluctantSweeper.Full` (`Algorithms/ReluctantSweeper.lean`) |
| critical request distance `d_λ` | `ReluctantSweeper.criticalDistance` (`Algorithms/ReluctantSweeper.lean`), `ReluctantSweeper.serviceDist` (`Proofs/Line/Upper/Main/Follow.lean`) |
| `M_end` | `ReluctantSweeper.totalVirtualMotion` (`Proofs/Line/Upper/Cost/Reduction.lean`) |
| towards and away services (`def:types`) | `ReluctantSweeper.Towards` (`Proofs/Line/Upper/Main/Follow.lean`) |
| core (`def:core`) | `ReluctantSweeper.core` (`Proofs/Line/Upper/Main/Unvisited.lean`) |
| visited services, witness (`def:witness`) | `ReluctantSweeper.Visited` (`Proofs/Line/Upper/Main/Unvisited.lean`), `ReluctantSweeper.Witness` (`Proofs/Line/Upper/Main/Witness.lean`) |
| level `i_λ` | `ReluctantSweeper.level` (`Proofs/Line/Upper/Main/Witness.lean`) |
| `Λ_exc` | `ReluctantSweeper.Exceptional` (`Proofs/Line/Upper/Main/Level.lean`) |
| downcrossing (`def:down`) | `ReluctantSweeper.IsDownEnd` (`Proofs/Line/Upper/Main/Downcrossings.lean`) |
| steps of the parallel execution | `ReluctantSweeper.snap` (`Proofs/Line/Upper/Main/Setting.lean`) |
| the random instance (`sec:construction`) | `LowerBound.randomInstance` (`Proofs/Line/Lower/Instance.lean`) |
| class requests, gap `gap_r(t)` | `LowerBound.ClassRequest`, `LowerBound.ClassRequest.gapAt` (`Proofs/Line/Lower/Instance.lean`) |
| reach `reach_t` | `LowerBound.reach` (`Proofs/Line/Lower/Reach.lean`) |
| late and early requests | `LowerBound.late` (`Proofs/Line/Lower/Reach.lean`) |
