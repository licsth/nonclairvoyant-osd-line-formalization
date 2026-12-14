import Proofs.Line.Lower.Reach

/-!
# Late service

**Lemma late**: in expectation, the reaches plus the delay of the urgent class requests are at
least the total arrival gap of the late class requests (`late_service`). It has two parts:
* for every outcome of the coins, `c · g(L ∩ U) ≤ ∑_t reach_t + D_U`, where `L` are the late
  requests, `U` the urgent ones and `D_U` the delay of the urgent ones (`late_urgent_le`):
  in a step `t` in which late urgent requests are due, at most one per class, take the one `Q`
  of the largest class `j`. If the server visits it in step `t`, then `reach_t ≥ g_{j+1}` by
  Lemma reach; otherwise `Q` pays delay at least `2n ≥ g_{j+1}`. By the geometric sum, `g_{j+1}`
  is more than `c` times the total arrival gap of the late urgent requests due in step `t`;
* `E[g(L ∩ U)] = E[g(L)]/c` (`expectation_lateUrgentGap`): whether a request is late is decided
  before it is due, and up to then a nonclairvoyant algorithm cannot tell whether it is urgent
  (`late_update`).

With deadlines, the first part would hold without `D_U`, since a late urgent request would have
to be served in the step in which it is due. With steep delays, the algorithm may instead pay its
delay.
-/

namespace ServiceWithDelay.LowerBound

open scoped NNReal
open Classical

noncomputable section

variable {n m : ℕ}

/-! ## Late urgent requests: reach or delay -/

/-- In step `t` of phase `k`, the late urgent requests due in that step have total arrival gap
less than `1/c` of the reach of the step plus their delay. -/
theorem late_urgent_step_le (hn : 4 ≤ n) {S : Schedule (n + 1)} {ω : ClassRequest n m → Bool}
    (hS : S.Feasible (randomInstance n m (by omega) ω)) (k : Fin m) (t : ℕ) :
    let U := Finset.univ.filter fun q : ClassRequest n m =>
      late S q = true ∧ ω q = true ∧ q.phase = k ∧ q.dueStep = t
    (classes n : ℝ≥0) * ∑ q ∈ U, (q.gap : ℝ≥0) ≤
      reach S k t + ∑ q ∈ U, paidDelay S (q.request (by omega) ω) := by
  intro U
  rcases U.eq_empty_or_nonempty with hU | hU
  · simp [hU]
  have mem : ∀ q ∈ U, late S q = true ∧ ω q = true ∧ q.phase = k ∧ q.dueStep = t :=
    fun q hq => (Finset.mem_filter.mp hq).2
  -- at most one late urgent request per class is due in step `t`
  have hinj : Set.InjOn (fun q : ClassRequest n m => (q.cls : ℕ)) U := by
    intro q hq q' hq' hc
    have hc' : q.cls = q'.cls := Fin.ext hc
    have hg : q.gap = q'.gap := by unfold ClassRequest.gap; rw [hc']
    have e1 := (mem q hq).2.2.2
    have e2 := (mem q' hq').2.2.2
    refine ClassRequest.ext' ((mem q hq).2.2.1.trans (mem q' hq').2.2.1.symm) hc' ?_
    simp only [ClassRequest.dueStep, ClassRequest.arrivalStep, hg] at e1 e2
    have := Nat.eq_of_mul_eq_mul_right (gap_pos _ _) (show (q.index + 1) * q'.gap =
      (q'.index + 1) * q'.gap by unfold ClassRequest.gap at *; omega)
    omega
  -- take the one of the largest class: `c` times their total arrival gap is below `g_{j+1}`
  obtain ⟨Q, hQ, hmax⟩ := U.exists_max_image (fun q => (q.cls : ℕ)) hU
  have hlt := mul_sum_gap_lt (classes n) ((Q.cls : ℕ) + 1) U (fun q => (q.cls : ℕ)) hinj
    (fun q hq => Nat.lt_succ_of_le (hmax q hq))
  have hsum : ∑ q ∈ U, (q.gap : ℝ≥0) = ((∑ q ∈ U, gap (classes n) (q.cls : ℕ) : ℕ) : ℝ≥0) := by
    push_cast; rfl
  rw [hsum]
  obtain ⟨hl, hω, hk, ht⟩ := mem Q hQ
  by_cases hv : VisitedInStep S Q.position k t
  · -- `Q` is visited in step `t`: its gap `g_{j+1}` is at most the reach
    have hr := gapAt_le_reach (hk ▸ ht ▸ hv)
    rw [ClassRequest.gapAt_dueStep, hk, ht] at hr
    refine le_add_right ?_
    exact_mod_cast (Nat.mul_le_mul_left _ le_rfl).trans (hlt.le.trans hr)
  · -- otherwise `Q` pays delay at least `2n ≥ g_{j+1}`
    refine le_add_left (le_trans ?_ (Finset.single_le_sum (f := fun q =>
      paidDelay S (q.request (by omega) ω)) (fun _ _ => zero_le) hQ))
    have hgc : 2 * gap (classes n) ((Q.cls : ℕ) + 1) ≤ n := two_mul_gap_le hn Q.cls.2
    have hmem : Q.request (by omega) ω ∈ (randomInstance n m (by omega) ω).requests :=
      mem_requests.mpr (Or.inr ⟨Q, rfl⟩)
    refine le_trans ?_ (two_mul_le_delay (n := n) (σ := ((classes n * Q.gap : ℕ) : Time))
      (by simp [ClassRequest.request, steepRequest, ClassRequest.slack, hω])
      (hS.served _ hmem) ?_)
    · exact_mod_cast (by omega : classes n * ∑ q ∈ U, gap (classes n) (q.cls : ℕ) ≤ 2 * n)
    · -- `Q` is not visited before it is due (it is late), nor in step `t`
      intro τ h1 h2 hvis
      have harr : (Q.request (by omega) ω).arrival = Q.arrival := rfl
      have hdue : Q.arrival + ((classes n * Q.gap : ℕ) : Time) = Q.due := by
        simp [ClassRequest.arrival, ClassRequest.due, ClassRequest.dueStep, stepTime]; ring
      rw [harr, hdue] at h2
      rw [harr] at h1
      rcases lt_or_ge τ Q.due with hlt' | hge
      · simpa [hl] using late_eq_false_iff.mpr ⟨τ, h1, hlt', hvis⟩
      · refine hv ⟨τ, ?_, ?_, hvis⟩
        · simpa [ClassRequest.due, hk, ht] using hge
        · simpa [ClassRequest.due, hk, ht] using h2

/-- For every outcome of the coins, `c · g(L ∩ U) ≤ ∑_t reach_t + D_U`: the late urgent class
requests have total arrival gap at most `1/c` of the reaches of all steps plus the delay of the
urgent class requests. -/
theorem late_urgent_le (hn : 4 ≤ n) {S : Schedule (n + 1)} {ω : ClassRequest n m → Bool}
    (hS : S.Feasible (randomInstance n m (by omega) ω)) :
    (classes n : ℝ≥0) *
        ∑ q ∈ Finset.univ.filter (fun q : ClassRequest n m => late S q = true ∧ ω q = true),
          (q.gap : ℝ≥0) ≤
      ((∑ k : Fin m, ∑ t ∈ Finset.range (n + 1), reach S k t : ℕ) : ℝ≥0) +
        urgentDelay (by omega) S ω := by
  set D := fun q : ClassRequest n m => paidDelay S (q.request (by omega) ω)
  -- the delay of the late urgent requests is part of the delay of the urgent ones
  have hD : ∑ q ∈ Finset.univ.filter (fun q : ClassRequest n m => late S q = true ∧ ω q = true),
      D q ≤ urgentDelay (by omega) S ω := by
    rw [urgentDelay, ← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset (fun q hq => by simp at hq ⊢; exact hq.2)
  refine le_trans ?_ (add_le_add le_rfl hD)
  -- group the late urgent requests by phase and by the step in which they are due
  have group : ∀ f : ClassRequest n m → ℝ≥0,
      ∑ q ∈ Finset.univ.filter (fun q : ClassRequest n m => late S q = true ∧ ω q = true), f q =
        ∑ k : Fin m, ∑ t ∈ Finset.range (n + 1), ∑ q ∈ Finset.univ.filter (fun q :
          ClassRequest n m => late S q = true ∧ ω q = true ∧ q.phase = k ∧ q.dueStep = t), f q := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := ClassRequest.phase) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := ClassRequest.dueStep) (t := Finset.range (n + 1))
      (fun q _ => Finset.mem_range.mpr (Nat.lt_succ_of_le q.dueStep_le))]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Finset.filter_filter, and_assoc]
  rw [group, group, Finset.mul_sum]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => late_urgent_step_le hn hS k t

/-! ## Lateness does not depend on the request's own coin -/

/-- The deadline of a class request, urgent or not, is no earlier than the step in which it is due
if urgent. -/
theorem due_le_slack (ω : ClassRequest n m → Bool) (q : ClassRequest n m) :
    ((classes n * q.gap : ℕ) : Time) ≤ ClassRequest.slack ω q := by
  unfold ClassRequest.slack
  split_ifs
  · exact le_rfl
  · have := q.dueStep_le
    unfold ClassRequest.dueStep at this
    exact_mod_cast (by omega : classes n * q.gap ≤ n + 1 - q.arrivalStep)

/-- Up to the time at which `q` is due if urgent, flipping the coin of `q` changes nothing that
has been revealed about any class request. -/
theorem agreeUpTo_request (hn : 0 < n) (ω : ClassRequest n m → Bool) (q : ClassRequest n m)
    (b : Bool) {τ : Time} (hτ : τ ≤ q.due) (q' : ClassRequest n m) :
    Request.AgreeUpTo τ (q'.request hn ω) (q'.request hn (Function.update ω q b)) where
  position := rfl
  arrival := rfl
  delay := by
    intro w hw
    by_cases hq : q' = q
    · subst hq
      have hdue : q'.due = q'.arrival + ((classes n * q'.gap : ℕ) : Time) := by
        simp [ClassRequest.arrival, ClassRequest.due, ClassRequest.dueStep, stepTime]; ring
      have hwin : w ≤ ((classes n * q'.gap : ℕ) : Time) :=
        hw.trans (tsub_le_iff_left.mpr (hτ.trans_eq hdue))
      simp only [ClassRequest.request, steepRequest]
      rw [steepDelay_eq_zero (hwin.trans (due_le_slack _ _)),
        steepDelay_eq_zero (hwin.trans (due_le_slack _ _))]
    · simp [ClassRequest.request, steepRequest, ClassRequest.slack, Function.update_of_ne hq]

/-- **Indistinguishability**: up to the time at which `q` is due if urgent, the instance with `q`
urgent and the instance with `q` not urgent agree in all they have revealed. -/
theorem agreeUpTo_update (hn : 0 < n) (ω : ClassRequest n m → Bool) (q : ClassRequest n m)
    (b : Bool) {τ : Time} (hτ : τ ≤ q.due) :
    (randomInstance n m hn ω).AgreeUpTo (randomInstance n m hn (Function.update ω q b)) τ where
  metric := rfl
  start := rfl
  requests := by
    show List.Forall₂ _ ((requests n m hn ω).filter _)
      ((requests n m hn (Function.update ω q b)).filter _)
    -- filtering by arrival keeps agreeing lists agreeing; compare phase by phase, step by step
    refine List.rel_filter (fun r r' h => by simp only [h.arrival]) ?_
    refine List.rel_flatMap (List.forall₂_refl (Rₐ := Eq) _) ?_
    rintro k _ rfl
    refine List.rel_flatMap (List.forall₂_refl (Rₐ := Eq) _) ?_
    rintro t _ rfl
    unfold requestsAt
    refine List.rel_append ?_ ?_
    · exact List.forall₂_same.mpr fun r _ => ⟨rfl, rfl, fun _ _ => rfl⟩
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun q' _ => agreeUpTo_request hn ω q b hτ q'

/-- **Lateness does not depend on the request's own coin**: it is decided by the moves before the
request is due if urgent, and up to then a nonclairvoyant algorithm cannot tell whether the
request is urgent. -/
theorem late_update {algorithm : Algorithm uniformLines}
    (nonclairvoyant : algorithm.Nonclairvoyant)
    (hn : 0 < n) (ω : ClassRequest n m → Bool) (q : ClassRequest n m) (b : Bool) :
    late (algorithm (randomInstance n m hn (Function.update ω q b))) q =
      late (algorithm (randomInstance n m hn ω)) q := by
  have key : ∀ τ : Time, τ < q.due → ∀ x : Fin (n + 1),
      (algorithm (randomInstance n m hn (Function.update ω q b))).Visits τ x ↔
        (algorithm (randomInstance n m hn ω)).Visits τ x := by
    intro τ hτ x
    have hsame := nonclairvoyant.observationDetermined _ _ τ (Set.mem_singleton _)
      (agreeUpTo_update hn ω q b hτ.le)
    rw [← Schedule.visits_upTo le_rfl, ← hsame, Schedule.visits_upTo le_rfl]
  simp only [late, VisitedIn]
  congr 2
  exact propext <| exists_congr fun τ => and_congr_right fun _ => and_congr_right fun h => key τ h _

/-- `E[g(L ∩ U)] = E[g(L)]/c`: each late request is urgent with probability `1/c`, independently
of being late. -/
theorem expectation_lateUrgentGap (late' : (ClassRequest n m → Bool) → ClassRequest n m → Bool)
    (indep : ∀ ω q b, late' (Function.update ω q b) q = late' ω q) :
    expectation (fun ω => ∑ q ∈ Finset.univ.filter (fun q => late' ω q = true ∧ ω q = true),
      (q.gap : ℝ≥0)) =
      urgentProb n * expectation (fun ω => ∑ q ∈ Finset.univ.filter (fun q => late' ω q = true),
        (q.gap : ℝ≥0)) := by
  have hp := urgentProb_le_one n
  simp only [expectation, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := ClassRequest n m → Bool))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum]
  have := sum_weight_mul_ite_of_indep hp q
    (fun ω => if late' ω q = true then (q.gap : ℝ≥0) else 0) (fun ω b => by simp only [indep])
  rw [← this]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h1 : late' ω q = true <;> by_cases h2 : ω q = true <;> simp [h1, h2]

/-- **Lemma late**: in expectation, the reaches of all steps plus the delay of the urgent class
requests are at least the total arrival gap of the late class requests. -/
theorem late_service (hn : 4 ≤ n) {algorithm : Algorithm uniformLines}
    (nonclairvoyant : algorithm.Nonclairvoyant) :
    expectation (fun ω : ClassRequest n m → Bool =>
      ∑ q ∈ Finset.univ.filter (fun q : ClassRequest n m =>
        late (algorithm (randomInstance n m (by omega) ω)) q = true), (q.gap : ℝ≥0)) ≤
    expectation (fun ω : ClassRequest n m → Bool =>
      ((∑ k : Fin m, ∑ t ∈ Finset.range (n + 1),
          reach (algorithm (randomInstance n m (by omega) ω)) k t : ℕ) : ℝ≥0) +
        urgentDelay (by omega) (algorithm (randomInstance n m (by omega) ω)) ω) := by
  have hc : (1 : ℝ≥0) ≤ classes n := by exact_mod_cast one_le_classes hn
  have hcp : (classes n : ℝ≥0) * urgentProb n = 1 := by
    unfold urgentProb; field_simp
  have hE := expectation_lateUrgentGap (n := n) (m := m)
    (fun ω => late (algorithm (randomInstance n m (by omega) ω)))
    (fun ω q b => late_update nonclairvoyant (by omega) ω q b)
  -- `E[g(L)] = c E[g(L ∩ U)] ≤ E[∑ reach + D_U]`
  calc _ = (classes n : ℝ≥0) * urgentProb n * expectation (fun ω : ClassRequest n m → Bool =>
        ∑ q ∈ Finset.univ.filter (fun q : ClassRequest n m =>
          late (algorithm (randomInstance n m (by omega) ω)) q = true), (q.gap : ℝ≥0)) := by
        rw [hcp, one_mul]
    _ = (classes n : ℝ≥0) * expectation (fun ω : ClassRequest n m → Bool =>
        ∑ q ∈ Finset.univ.filter (fun q : ClassRequest n m =>
          late (algorithm (randomInstance n m (by omega) ω)) q = true ∧ ω q = true),
          (q.gap : ℝ≥0)) := by rw [hE, mul_assoc]
    _ ≤ _ := by
        unfold expectation
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (late_urgent_le hn (algorithm.feasible _ (Set.mem_singleton _))) zero_le

end

end ServiceWithDelay.LowerBound
