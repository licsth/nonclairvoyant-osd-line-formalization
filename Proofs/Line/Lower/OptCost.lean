import Proofs.Line.Lower.Instance
import Proofs.Basic.Schedule

/-!
# The optimum's cost

`E[OPT] ≤ 4n` per phase (`opt_cost_le`): a schedule that, in each phase,
* follows the forced path: in step `t ≤ n` it moves to `t`;
* serves every urgent request on arrival, by a detour from `t` to the request and back;
* in step `n + 1`, moves back from `n` to `0`, which serves all other class requests.
It serves every request by its deadline, so it pays no delay. It moves `2n` per phase for the
forced path and the move back, plus `2 g_j` per urgent class-`j` request.

The server serves only the points it stops at, so the move back stops at every point: it is the
walk `n → n-1 → ⋯ → 0` in unit steps.
-/

namespace ServiceWithDelay.LowerBound

open scoped NNReal

/-! ## Path lengths -/

section PathLength

variable {N : ℕ} (metric : FiniteMetric N)

/-- Blocks that each start and end at `x`: the path through all of them is as long as the paths
through each of them, from `x`. -/
theorem pathLength_flatMap_of_loop {α : Type*} (x : Fin N) (L : List α) (f : α → List (Fin N))
    (loop : ∀ a ∈ L, (f a).getLastD x = x) :
    metric.pathLength (x :: L.flatMap f) = (L.map fun a => metric.pathLength (x :: f a)).sum ∧
      (L.flatMap f).getLastD x = x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun b hb => loop b (List.mem_cons_of_mem a hb)
    have ha := loop a List.mem_cons_self
    rw [List.flatMap_cons, metric.pathLength_cons_append, ha, ih₁, getLastD_append, ha, ih₂]
    simp

/-- Blocks `f 0, f 1, …, f (K-1)`, where block `i` is walked from `p i` and ends at `p (i+1)`. -/
theorem pathLength_flatMap_range (K : ℕ) (f : ℕ → List (Fin N)) (p : ℕ → Fin N)
    (chain : ∀ i < K, (f i).getLastD (p i) = p (i + 1)) :
    metric.pathLength (p 0 :: (List.range K).flatMap f) =
        ∑ i ∈ Finset.range K, metric.pathLength (p i :: f i) ∧
      ((List.range K).flatMap f).getLastD (p 0) = p K := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun i hi => chain i (by omega)
    rw [List.range_succ, List.flatMap_append, metric.pathLength_cons_append, ih₁, ih₂,
      getLastD_append, ih₂, Finset.sum_range_succ]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ⟨by simp, chain K (by omega)⟩

end PathLength

/-- The walk `n → n-1 → ⋯ → n-k` in unit steps. -/
def sweepBack (n k : ℕ) : List (Fin (n + 1)) := (List.range (k + 1)).map fun i => point n (n - i)

theorem getLastD_sweepBack (n k : ℕ) (x : Fin (n + 1)) :
    (sweepBack n k).getLastD x = point n (n - k) := by
  rw [sweepBack, List.range_succ, List.map_append, getLastD_append]; rfl

/-- The walk `n → n → n-1 → ⋯ → n-k` in unit steps on the uniform line has length `k`. -/
theorem pathLength_sweepBack {n : ℕ} : ∀ k ≤ n,
    (uniformLine (n + 1)).pathLength (point n n :: sweepBack n k) = k
  | 0, _ => by simp [sweepBack, (uniformLine (n + 1)).dist_self]
  | k + 1, hk => by
    rw [sweepBack, List.range_succ, List.map_append, FiniteMetric.pathLength_cons_append,
      ← sweepBack, pathLength_sweepBack (n := n) k (by omega), getLastD_sweepBack]
    have := dist_point_add (n := n) (a := n - (k + 1)) (d := 1) (by omega)
    rw [show n - (k + 1) + 1 = n - k by omega] at this
    simp [(uniformLine (n + 1)).dist_comm (point n (n - k)), this]

/-- A request visited at time `τ` after its arrival, with no delay accumulated by `τ`, costs no
delay. -/
theorem delay_eq_zero_of_visits {N : ℕ} {S : Schedule N} {r : Request N} {τ : Time}
    (arrival : r.arrival ≤ τ) (visits : S.Visits τ r.position)
    (noDelay : r.delay (τ - r.arrival) = 0) : r.delay (S.serviceTime r - r.arrival) = 0 :=
  le_antisymm (noDelay ▸ r.delay_mono (tsub_le_tsub_right (S.serviceTime_le arrival visits) _))
    zero_le

noncomputable section

variable {n m : ℕ}

/-! ## The schedule -/

/-- The urgent requests arriving in step `t` of phase `k`, in any fixed order. -/
def urgentAt (n m : ℕ) (ω : ClassRequest n m → Bool) (k : Fin m) (t : ℕ) :
    List (ClassRequest n m) :=
  (Finset.univ.filter fun q : ClassRequest n m =>
    q.phase = k ∧ q.arrivalStep = t ∧ ω q = true).toList

/-- The points the comparator walks through in step `t` of a phase: for `t ≤ n`, the point `t` of
the forced path and a detour from there to each urgent request arriving in step `t`; in step
`n + 1`, the walk back `n → n-1 → ⋯ → 0`. -/
def stepTargets (n m : ℕ) (ω : ClassRequest n m → Bool) (k : Fin m) (t : ℕ) :
    List (Fin (n + 1)) :=
  if t ≤ n then
    point n t :: (urgentAt n m ω k t).flatMap fun q => [point n q.position, point n t]
  else sweepBack n n

/-- The comparator's moves in phase `k`: in step `t`, at time `stepTime n k t`, it walks through
`stepTargets`. -/
def phaseMoves (n m : ℕ) (ω : ClassRequest n m → Bool) (k : Fin m) : List (Move (n + 1)) :=
  (List.range (n + 2)).flatMap fun t =>
    (stepTargets n m ω k t).map fun x => ⟨stepTime n k t, x⟩

/-- **The comparator**, phase after phase. -/
def comparator (n m : ℕ) (ω : ClassRequest n m → Bool) : Schedule (n + 1) where
  start := point n 0
  moves := (List.finRange m).flatMap (phaseMoves n m ω)

theorem mem_comparator_moves {ω : ClassRequest n m → Bool} {k : Fin m} {t : ℕ} {x : Fin (n + 1)}
    (ht : t < n + 2) (hx : x ∈ stepTargets n m ω k t) :
    (⟨stepTime n k t, x⟩ : Move (n + 1)) ∈ (comparator n m ω).moves := by
  simp only [comparator, phaseMoves, List.mem_flatMap, List.mem_finRange, List.mem_range,
    List.mem_map, true_and]
  exact ⟨k, t, ht, x, hx, rfl⟩

/-- The server visits each point of `stepTargets` at the time of its step. -/
theorem comparator_visits {ω : ClassRequest n m → Bool} {k : Fin m} {t : ℕ} {x : Fin (n + 1)}
    (ht : t < n + 2) (hx : x ∈ stepTargets n m ω k t) :
    (comparator n m ω).Visits (stepTime n k t) x :=
  Schedule.visits_of_mem (mem_comparator_moves ht hx)

/-! ## Feasibility -/

theorem comparator_chronological (ω : ClassRequest n m → Bool) :
    (comparator n m ω).moves.Pairwise fun earlier later => earlier.time ≤ later.time :=
  pairwise_flatMap_steps Move.time _ fun _ _ _ h => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp h; rfl

/-- How the comparator serves each request, without delay: the time `τ` at which it visits the
request. -/
theorem comparator_serves (hn : 0 < n) (ω : ClassRequest n m → Bool) {r : Request (n + 1)}
    (hr : r ∈ requests n m hn ω) :
    ∃ τ, r.arrival ≤ τ ∧ (comparator n m ω).Visits τ r.position ∧ r.delay (τ - r.arrival) = 0 := by
  rcases mem_requests.mp hr with ⟨k, t, ht, rfl⟩ | ⟨q, rfl⟩
  · -- a forced request: the comparator is at point `t` in step `t`
    refine ⟨stepTime n k t, le_rfl, ?_, by simp [forcedRequest, steepRequest, steepDelay]⟩
    exact comparator_visits (ω := ω) (by omega) (by simp [stepTargets, ht, forcedRequest,
      steepRequest])
  have ha := q.arrivalStep_le
  by_cases hq : ω q = true
  · -- an urgent request: served on arrival by the detour
    refine ⟨q.arrival, le_rfl, ?_, by simp [ClassRequest.request, steepRequest, steepDelay]⟩
    have hmem : q ∈ urgentAt n m ω q.phase q.arrivalStep := by simp [urgentAt, hq]
    exact comparator_visits (ω := ω) (k := q.phase) (t := q.arrivalStep) (by omega)
      (by simpa [stepTargets, ha, ClassRequest.request, steepRequest] using
        Or.inr ⟨q, hmem, by simp⟩)
  · -- any other class request: served by the move back, at its deadline
    refine ⟨stepTime n q.phase (n + 1), stepTime_le_stepTime (by omega), ?_, ?_⟩
    · refine comparator_visits (ω := ω) (k := q.phase) (t := n + 1) (by omega) ?_
      simp only [stepTargets, show ¬ n + 1 ≤ n by omega, ite_false, sweepBack, List.mem_map,
        List.mem_range]
      have := q.position_le
      exact ⟨n - q.position, by omega, by simp [ClassRequest.request, steepRequest,
        show n - (n - q.position) = q.position by omega]⟩
    · show steepDelay n (ClassRequest.slack ω q)
        (stepTime n q.phase (n + 1) - stepTime n q.phase q.arrivalStep) = 0
      apply steepDelay_eq_zero
      simp only [ClassRequest.slack, hq, stepTime, Bool.false_eq_true, ite_false]
      rw [← Nat.cast_tsub]
      exact_mod_cast le_of_eq (by omega)

/-- **The comparator is feasible.** -/
theorem comparator_feasible (hn : 0 < n) (ω : ClassRequest n m → Bool) :
    (comparator n m ω).Feasible (randomInstance n m hn ω) where
  start := rfl
  chronological := comparator_chronological ω
  served := fun _ hr => by
    obtain ⟨τ, h₁, h₂, -⟩ := comparator_serves hn ω hr
    exact ⟨τ, h₁, h₂⟩

/-- The comparator pays no delay: it serves every request by its deadline. -/
theorem comparator_delayCost (hn : 0 < n) (ω : ClassRequest n m → Bool) :
    (comparator n m ω).delayCost (randomInstance n m hn ω) = 0 := by
  unfold Schedule.delayCost
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  obtain ⟨τ, h₁, h₂, h₃⟩ := comparator_serves hn ω hr
  exact delay_eq_zero_of_visits h₁ h₂ h₃

/-! ## The distance travelled -/

/-- Where the comparator is before step `t` of a phase: at `0` before step `0` and after the
phase, and at the point `t - 1` of the forced path otherwise. -/
def startOfStep (n t : ℕ) : Fin (n + 1) :=
  point n (if t = 0 ∨ t = n + 2 then 0 else t - 1)

/-- The detours of step `t`: from `t` to each urgent request and back, `2 g_j` each. -/
theorem pathLength_detours (ω : ClassRequest n m → Bool) (k : Fin m) {t : ℕ} :
    (uniformLine (n + 1)).pathLength (point n t :: (urgentAt n m ω k t).flatMap
        fun q => [point n q.position, point n t]) =
      ∑ q ∈ Finset.univ.filter (fun q : ClassRequest n m =>
        q.phase = k ∧ q.arrivalStep = t ∧ ω q = true), 2 * (q.gap : ℝ≥0) ∧
    ((urgentAt n m ω k t).flatMap fun q => [point n q.position, point n t]).getLastD
      (point n t) = point n t := by
  obtain ⟨h₁, h₂⟩ := pathLength_flatMap_of_loop (uniformLine (n + 1)) (point n t)
    (urgentAt n m ω k t) (fun q => [point n q.position, point n t]) (fun _ _ => rfl)
  refine ⟨?_, h₂⟩
  rw [h₁, urgentAt, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨-, ht, -⟩ := (Finset.mem_filter.mp hq).2
  have hpos : t = q.position + q.gap := by rw [q.position_add_gap, ht]
  have hle : q.position + q.gap ≤ n := by have := q.arrivalStep_le; omega
  rw [FiniteMetric.pathLength_cons_cons, FiniteMetric.pathLength_cons_cons,
    FiniteMetric.pathLength_singleton, hpos, FiniteMetric.dist_comm, dist_point_add hle]
  ring

/-- The comparator's path in one phase: `2n` for the forced path and the move back, and `2 g_j`
per urgent class-`j` request. -/
theorem pathLength_phase (ω : ClassRequest n m → Bool) (k : Fin m) :
    (uniformLine (n + 1)).pathLength (point n 0 :: (phaseMoves n m ω k).map Move.target) =
        2 * n + ∑ q ∈ Finset.univ.filter (fun q : ClassRequest n m => q.phase = k ∧ ω q = true),
          2 * (q.gap : ℝ≥0) ∧
      ((phaseMoves n m ω k).map Move.target).getLastD (point n 0) = point n 0 := by
  have hmap : (phaseMoves n m ω k).map Move.target =
      (List.range (n + 2)).flatMap (stepTargets n m ω k) := by
    simp [phaseMoves, List.map_flatMap, Function.comp_def]
  rw [hmap]
  have hstart : startOfStep n 0 = point n 0 := by simp [startOfStep]
  have hchain : ∀ t < n + 2, (stepTargets n m ω k t).getLastD (startOfStep n t) =
      startOfStep n (t + 1) := by
    intro t ht
    by_cases htn : t ≤ n
    · simp only [stepTargets, htn, ite_true, List.getLastD_cons, (pathLength_detours ω k).2,
        startOfStep, show ¬(t + 1 = 0 ∨ t + 1 = n + 2) by omega, ite_false, Nat.add_sub_cancel]
    · simp only [stepTargets, htn, ite_false, getLastD_sweepBack, startOfStep,
        show t + 1 = n + 2 by omega, or_true, ite_true, Nat.sub_self]
  obtain ⟨h₁, h₂⟩ := pathLength_flatMap_range (uniformLine (n + 1)) (n + 2) (stepTargets n m ω k)
    (startOfStep n) hchain
  rw [hstart] at h₁ h₂
  refine ⟨?_, by rw [h₂]; simp [startOfStep]⟩
  rw [h₁]
  -- each step: the move along the forced path (or back), plus the detours
  have hstep : ∀ t ∈ Finset.range (n + 2),
      (uniformLine (n + 1)).pathLength (startOfStep n t :: stepTargets n m ω k t) =
      ((if t = 0 then 0 else if t ≤ n then 1 else n : ℕ) : ℝ≥0) +
        ∑ q ∈ Finset.univ.filter (fun q : ClassRequest n m =>
          q.phase = k ∧ q.arrivalStep = t ∧ ω q = true), 2 * (q.gap : ℝ≥0) := by
    intro t ht
    simp only [Finset.mem_range] at ht
    unfold stepTargets
    split_ifs with htn h0 h0
    · subst h0
      rw [FiniteMetric.pathLength_cons_cons, (pathLength_detours ω k).1]
      simp [startOfStep, (uniformLine (n + 1)).dist_self]
    · rw [FiniteMetric.pathLength_cons_cons, (pathLength_detours ω k).1]
      congr 1
      have : startOfStep n t = point n (t - 1) := by
        simp only [startOfStep, h0, show t ≠ n + 2 by omega, or_self, ite_false]
      have hd := dist_point_add (n := n) (a := t - 1) (d := 1) (by omega)
      rw [show t - 1 + 1 = t by omega] at hd
      rw [this, hd]
    · omega
    · have htn1 : t = n + 1 := by omega
      have hempty : Finset.univ.filter (fun q : ClassRequest n m =>
          q.phase = k ∧ q.arrivalStep = t ∧ ω q = true) = ∅ := by
        apply Finset.filter_false_of_mem
        intro q _ ⟨_, hq, _⟩
        have := q.arrivalStep_le; omega
      rw [hempty, Finset.sum_empty, add_zero]
      have : startOfStep n t = point n n := by simp [startOfStep, htn1]
      rw [this, pathLength_sweepBack (n := n) n le_rfl]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  congr 1
  · -- the forced path and the move back: `0`, then `1` per step `1, …, n`, then `n`
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_congr rfl
      (g := fun _ => (1 : ℝ≥0)) (fun t ht => by simp at ht; simp; omega)]
    simp; ring
  · -- the detours, step by step
    rw [Finset.sum_comm' (t' := Finset.univ.filter fun q : ClassRequest n m =>
      q.phase = k ∧ ω q = true) (s' := fun q => {q.arrivalStep})]
    · simp
    · intro t q
      simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hk, rfl, hω⟩; exact ⟨rfl, hk, hω⟩
      · rintro ⟨rfl, hk, hω⟩; exact ⟨by have := q.arrivalStep_le; omega, hk, rfl, hω⟩

/-- The comparator travels `2n` per phase plus `2 g_j` per urgent class-`j` request. -/
theorem comparator_moveCost (hn : 0 < n) (ω : ClassRequest n m → Bool) :
    (comparator n m ω).moveCost (randomInstance n m hn ω) =
      2 * m * n + ∑ q : ClassRequest n m, if ω q then 2 * (q.gap : ℝ≥0) else 0 := by
  show (uniformLine (n + 1)).pathLength (point n 0 :: _) = _
  simp only [comparator, List.map_flatMap]
  obtain ⟨h, -⟩ := pathLength_flatMap_of_loop (uniformLine (n + 1)) (point n 0) (List.finRange m)
    (fun k => (phaseMoves n m ω k).map Move.target) (fun k _ => (pathLength_phase ω k).2)
  rw [h, ← List.ofFn_eq_map, List.sum_ofFn]
  simp_rw [fun k => (pathLength_phase (n := n) ω k).1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  · ring
  · rw [← Finset.sum_filter, ← Finset.sum_fiberwise (Finset.univ.filter fun q => ω q = true)
      ClassRequest.phase]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp [and_comm]

/-! ## The expected cost -/

/-- Class `j` has at most `n/g_j` requests per phase, so all class requests together have total
arrival gap at most `mcn`. -/
theorem sum_gap_le : ∑ q : ClassRequest n m, (q.gap : ℝ≥0) ≤ m * (classes n * n) := by
  rw [← ClassRequest.equivSigma.symm.sum_comp, Fintype.sum_sigma]
  simp only [Fintype.sum_sigma]
  calc ∑ k : Fin m, ∑ j : Fin (classes n), ∑ i : Fin (count (classes n) n j),
        ((ClassRequest.equivSigma.symm ⟨k, j, i⟩ : ClassRequest n m).gap : ℝ≥0)
      = ∑ _k : Fin m, ∑ j : Fin (classes n),
          ((LowerBound.gap (classes n) j * count (classes n) n j : ℕ) : ℝ≥0) := by
        simp [ClassRequest.equivSigma, ClassRequest.gap, mul_comm]
    _ ≤ ∑ _k : Fin m, ∑ _j : Fin (classes n), (n : ℝ≥0) := by
        gcongr with k _ j _
        exact_mod_cast gap_mul_count_le (classes n) n j
    _ = m * (classes n * n) := by simp

/-- **`E[OPT] = O(n)`**: per phase, the comparator pays `2n` for the forced path and the move
back, and `2 g_j` for each urgent class-`j` request, which is `2n` in expectation over all
classes; so its expected cost over `m` phases is at most `4mn`. -/
theorem opt_cost_le (hn : 4 ≤ n) :
    expectation (fun ω : ClassRequest n m → Bool =>
      (comparator n m ω).cost (randomInstance n m (by omega) ω)) ≤ 4 * m * n := by
  have hp := urgentProb_le_one n
  have hc : (1 : ℝ≥0) ≤ classes n := by exact_mod_cast one_le_classes hn
  have hcost : ∀ ω, (comparator n m ω).cost (randomInstance n m (by omega) ω) =
      2 * m * n + ∑ q : ClassRequest n m, if ω q then 2 * (q.gap : ℝ≥0) else 0 := fun ω => by
    rw [Schedule.cost, comparator_delayCost, add_zero, comparator_moveCost]
  unfold expectation
  simp_rw [hcost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_weight hp, one_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ClassRequest n m → Bool))]
  simp_rw [sum_weight_mul_ite hp]
  -- `∑_q (1/c) 2 g_q ≤ (2/c) mcn = 2mn`
  have : ∑ q : ClassRequest n m, urgentProb n * (2 * (q.gap : ℝ≥0)) ≤ 2 * m * n := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    calc urgentProb n * (2 * ∑ q : ClassRequest n m, (q.gap : ℝ≥0))
        ≤ urgentProb n * (2 * (m * (classes n * n))) := by gcongr; exact sum_gap_le
      _ = 2 * m * n := by
        unfold urgentProb
        field_simp
  calc 2 * m * n + ∑ q : ClassRequest n m, urgentProb n * (2 * (q.gap : ℝ≥0))
      ≤ 2 * m * n + 2 * m * n := by gcongr
    _ = 4 * m * n := by ring

end



end ServiceWithDelay.LowerBound
