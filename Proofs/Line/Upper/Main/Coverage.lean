import Proofs.Line.Upper.Main.Run
import Proofs.Line.Upper.Cost.WeightInvariant

/-!
# What the sweeps guarantee

A request pending at a state `s` of the run and still pending at a later state `t` is less than
`3b` times as far from the home at `t` as at `s` (`coverage`).

Let `b^k ≤ dist_r(s) < b^(k+1)`, with `k < ⌈log_b n⌉`. As long as no service has swept at
scale `k` since `s`, the interval `(M(s), M]` contains no multiple of `B = b^(k+1)`, so the
virtual home has moved less than `B` and the home less than `B + 2`. The first sweep at scale `k`
therefore comes within `3B` of `r` and serves it. Formally, this is an invariant along the run
from `s` (`CoverInv`). Its second alternative, `r` neither pending nor unseen, is needed because
the requests form a list, which may contain copies of `r`: a copy that arrives later would make
`r` pending again. It cannot arrive after the sweep, since it arrives at `r`'s arrival time,
before every service from `s` on.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

/-- The invariant of the proof of the coverage lemma, along the run from `s`, for a block length
`B = b^(k+1)`: the virtual home has moved at most the virtual movement since `s`, and either no
multiple of `B` lies in `(M(s), M]`, or `r` has been served for good. -/
structure CoverInv (s : State n) (r : Request n) (B : ℝ) (state : State n) : Prop where
  now_le : s.now ≤ state.now
  motion_le : s.virtualMotion ≤ state.virtualMotion
  virtual_near : |state.virtualHome - s.virtualHome| ≤ state.virtualMotion - s.virtualMotion
  block : (∀ z : ℤ, ¬ (s.virtualMotion < z * B ∧ z * B ≤ state.virtualMotion)) ∨
    (r ∉ state.pending ∧ r ∉ state.unseen)

/-- If no multiple of `B > 0` lies in `(x, y]` with `x ≤ y`, then `y - x < B`. -/
theorem sub_lt_of_no_multiple {x y B : ℝ} (hB : 0 < B) (hxy : x ≤ y)
    (h : ∀ z : ℤ, ¬ (x < z * B ∧ z * B ≤ y)) : y - x < B := by
  by_contra hcon
  push Not at hcon
  refine h (⌊x / B⌋ + 1) ⟨?_, ?_⟩
  · have := Int.lt_floor_add_one (x / B)
    push_cast
    rwa [div_lt_iff₀ hB] at this
  · have := Int.floor_le (x / B)
    push_cast
    rw [le_div_iff₀ hB] at this
    nlinarith

/-- Two homes are less than `2` farther apart than their virtual homes. -/
theorem abs_home_sub_lt {a b va vb : ℝ} (ha : |va - a| < 1) (hb : |vb - b| < 1) :
    |b - a| < |vb - va| + 2 := by
  rw [abs_lt] at ha hb
  have h1 := le_abs_self (vb - va)
  have h2 := neg_abs_le (vb - va)
  rw [abs_lt]; constructor <;> linarith

/-- A point is at most as far from `b` as from `a`, plus `|b - a|`. -/
theorem natAbs_sub_le (p a b : ℤ) :
    (((p - b).natAbs : ℕ) : ℝ) ≤ ((p - a).natAbs : ℝ) + |(b : ℝ) - a| := by
  rw [Nat.cast_natAbs, Nat.cast_natAbs]
  push_cast
  calc |(p : ℝ) - b| = |((p : ℝ) - a) - ((b : ℝ) - a)| := by ring_nf
    _ ≤ |(p : ℝ) - a| + |(b : ℝ) - a| := abs_sub _ _

/-- For `b > 1` and `1 ≤ D < b^K`, there is a scale `k < K` with `b^k ≤ D < b^(k+1)`. -/
theorem exists_scale {b D : ℝ} (hb : 1 < b) (hD : 1 ≤ D) :
    ∀ K : ℕ, D < b ^ K → ∃ k < K, b ^ k ≤ D ∧ D < b ^ (k + 1) := by
  intro K
  induction K with
  | zero => intro h; simp at h; linarith
  | succ K ih =>
      intro h
      by_cases hK : D < b ^ K
      · obtain ⟨k, hk, hk'⟩ := ih hK; exact ⟨k, by omega, hk'⟩
      · exact ⟨K, by omega, not_lt.1 hK, h⟩

/-- No unseen request has arrived by the time of a service. -/
theorem lt_arrival_of_service {input : Instance n} {state : State n} (inv : Inv input state)
    {time : Time} (h : nextAction? state = some (.service time)) :
    ∀ request ∈ state.unseen, time < request.arrival := by
  obtain ⟨-, hhead⟩ := nextAction?_eq_service h
  have hsorted := inv.unseen_pairwise
  intro request hmem
  cases hu : state.unseen with
  | nil => simp [hu] at hmem
  | cons first rest =>
      rw [hu] at hmem hsorted
      have hfirst : time < first.arrival := hhead first (by simp [hu])
      rcases List.mem_cons.1 hmem with rfl | hmem
      · exact hfirst
      · exact hfirst.trans_le ((List.pairwise_cons.1 hsorted).1 request hmem)

/-- At the start of a service, a request that arrived by the service's time is not unseen. -/
theorem not_unseen_of_service {input : Instance n} {state : State n} (inv : Inv input state)
    {time : Time} (h : nextAction? state = some (.service time)) {r : Request n}
    (harr : r.arrival ≤ time) : r ∉ state.unseen :=
  fun hmem => absurd harr (not_le.2 (lt_arrival_of_service inv h r hmem))

/-- An arrived request that is not pending stays so for one more action. -/
theorem not_pending_step {input : Instance n} {state : State n} {action : Action n}
    (h : nextAction? state = some action) {r : Request n} (hnp : r ∉ state.pending)
    (hnu : r ∉ state.unseen) :
    r ∉ (step input state action).pending ∧ r ∉ (step input state action).unseen := by
  cases action with
  | arrival request =>
      obtain ⟨rest, hunseen, -⟩ := nextAction?_eq_arrival h
      have hne : request ≠ r := fun heq => hnu (by simp [hunseen, heq])
      refine ⟨?_, ?_⟩
      · show r ∉ (if (request.position : ℤ) = state.home then state.pending
          else state.pending ++ [request])
        split_ifs <;> simp [hnp, Ne.symm hne]
      · show r ∉ state.unseen.tail
        rw [hunseen] at hnu ⊢
        exact fun hmem => hnu (List.mem_cons_of_mem _ hmem)
  | service time => exact ⟨fun hmem => hnp (List.mem_filter.1 hmem).1, hnu⟩

/-- Each action preserves the invariant of the coverage lemma, if `dist_r(s) < B = b^(k+1)` for a
scale `k < ⌈log_b n⌉`. -/
theorem coverInv_step {input : Instance n} {s : State n} (invs : Inv input s) {r : Request n}
    (hr : r ∈ s.pending) {k : ℕ} (hk : k < scaleCount n)
    (hD : (((r.position : ℤ) - s.home).natAbs : ℝ) < scaleBase n ^ (k + 1))
    {state : State n} {action : Action n} (inv : Inv input state)
    (hQ : CoverInv s r (scaleBase n ^ (k + 1)) state)
    (h : nextAction? state = some action) :
    CoverInv s r (scaleBase n ^ (k + 1)) (step input state action) := by
  set B := scaleBase n ^ (k + 1) with hBdef
  have hB2 : 2 ≤ B := two_le_pow_scaleBase n k
  cases action with
  | arrival request =>
      obtain ⟨rest, hunseen, -⟩ := nextAction?_eq_arrival h
      have hnow : state.now ≤ request.arrival := inv.unseen_late request (by simp [hunseen])
      exact ⟨hQ.now_le.trans hnow, hQ.motion_le, hQ.virtual_near,
        hQ.block.imp id fun hn => not_pending_step h hn.1 hn.2⟩
  | service time =>
      have hnow : state.now ≤ time := now_le_of_nextServiceTime? (nextAction?_eq_service h).1
      obtain ⟨hσ, -, -⟩ := service_basics inv h
      set δ := critDist state time / reluctance n
      have hδ : 0 ≤ δ :=
        div_nonneg (by exact_mod_cast criticalDistance_nonneg _ _ _) (reluctance_pos n).le
      have hmotion : (step input state (.service time)).virtualMotion =
        state.virtualMotion + δ := rfl
      have hvirtual : (step input state (.service time)).virtualHome =
        state.virtualHome + side state time * δ := by
        show nextVirtualHome state time = _
        unfold nextVirtualHome; simp only [δ]; ring
      have hpending : (step input state (.service time)).pending = state.pending.filter
          fun request => ¬ Passes (state.home :: walk state time) request.position := rfl
      refine ⟨hQ.now_le.trans hnow, by rw [hmotion]; linarith [hQ.motion_le], ?_, ?_⟩
      · rw [hvirtual, hmotion]
        have hnear := hQ.virtual_near
        have : |(side state time : ℝ) * δ| = δ := by
          rcases hσ with hσ | hσ <;> rw [hσ] <;> simp [abs_of_nonneg hδ]
        calc |state.virtualHome + side state time * δ - s.virtualHome|
            ≤ |state.virtualHome - s.virtualHome| + |(side state time : ℝ) * δ| := by
              rw [show state.virtualHome + side state time * δ - s.virtualHome =
                (state.virtualHome - s.virtualHome) + side state time * δ by ring]
              exact abs_add_le _ _
          _ ≤ _ := by linarith
      · rcases hQ.block with hblock | ⟨hnp, hnu⟩
        swap
        · exact Or.inr (not_pending_step h hnp hnu)
        rw [hmotion]
        by_cases hsame : ∀ z : ℤ, ¬ (state.virtualMotion < z * B ∧ z * B ≤ state.virtualMotion + δ)
        · refine Or.inl fun z ⟨hz1, hz2⟩ => ?_
          by_cases hz : z * B ≤ state.virtualMotion
          · exact hblock z ⟨hz1, hz⟩
          · exact hsame z ⟨lt_of_not_ge hz, hz2⟩
        push Not at hsame
        -- `r` has arrived, so it is not unseen
        refine Or.inr ⟨?_, not_unseen_of_service inv h
          ((invs.pending_arrived r hr).trans (hQ.now_le.trans hnow))⟩
        -- the service sweeps at scale `k`, which serves `r`
        rw [hpending]
        intro hmem
        obtain ⟨hmem, hpass⟩ := List.mem_filter.1 hmem
        apply of_decide_eq_true hpass
        have hscale : k ∈ serviceScales state time := by
          obtain ⟨z, hz1, hz2⟩ := hsame
          exact List.mem_filter.2 ⟨List.mem_range.2 hk, by
            simp only [decide_eq_true_eq]; exact ⟨z, hz1, hz2⟩⟩
        -- the sweep's two ends are stops of the walk
        have hsweep : ∀ x ∈ [clip n (state.home + sweepReach n k),
            clip n (state.home - sweepReach n k), state.home],
            x ∈ state.home :: walk state time := fun x hx => by
          unfold walk sweeps
          exact List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, hscale, hx⟩)))
        refine ⟨_, hsweep _ (List.mem_cons_of_mem _ List.mem_cons_self), _,
          hsweep _ List.mem_cons_self, ?_⟩
        -- `r` is within `3B` of the home, hence within `⌊3B⌋`
        have hgap := sub_lt_of_no_multiple (by linarith) hQ.motion_le hblock
        have hnear := hQ.virtual_near
        have hgs := invs.gap
        have hgt := inv.gap
        have hhome : |(state.home : ℝ) - s.home| < B + 2 := by
          have := abs_home_sub_lt hgs hgt; linarith
        have hdist : (((r.position : ℤ) - state.home).natAbs : ℝ) < 3 * B := by
          have h1 := natAbs_sub_le (r.position : ℤ) s.home state.home
          linarith
        rw [Nat.cast_natAbs] at hdist
        have hreach : |(r.position : ℤ) - state.home| ≤ sweepReach n k := by
          unfold sweepReach
          push_cast at hdist
          exact Int.le_floor.2 (by push_cast; rw [hBdef] at hdist; linarith)
        obtain ⟨hlo, hhi⟩ := abs_le.1 hreach
        have hp := position_le r
        have h0 := inv.home_nonneg
        have hn := inv.home_le
        have := sweepReach_nonneg n k
        rw [Set.mem_uIcc]
        left
        unfold clip
        omega

/-- **Coverage**: if a request `r` is pending at a state `s` of the run and still pending at a
later state `t`, then `dist_r(t) < 3b · dist_r(s)`. -/
theorem coverage {input : Instance n} {s : State n} (invs : Inv input s) {r : Request n}
    (hr : r ∈ s.pending) (j : ℕ) (hr' : r ∈ (run input j s).pending) :
    (((r.position : ℤ) - (run input j s).home).natAbs : ℝ) <
      3 * scaleBase n * ((r.position : ℤ) - s.home).natAbs := by
  set b := scaleBase n
  have hb : 2 ≤ b := two_le_scaleBase n
  set D := ((r.position : ℤ) - s.home).natAbs
  have hD1 : 1 ≤ D := by
    have := invs.pending_away r hr
    omega
  have invt := inv_run invs j
  have hp := position_le r
  -- the scale of `r` at `s`
  have hDn : (D : ℝ) < b ^ scaleCount n := by
    have : D ≤ n - 1 := by have := invs.home_nonneg; have := invs.home_le; omega
    have hn : 1 ≤ n := by have := r.position.isLt; omega
    have : (D : ℝ) < n := by exact_mod_cast (show D < n by omega)
    exact this.trans_le (le_pow_scaleCount n)
  obtain ⟨k, hkK, hkD, hDk⟩ := exists_scale (one_lt_scaleBase n) (by exact_mod_cast hD1) _ hDn
  have hQ := (run_induction (input := input) (CoverInv s r (b ^ (k + 1)))
    (fun state action inv hQ h => coverInv_step invs hr hkK hDk inv hQ h) j s invs
    ⟨le_rfl, le_rfl, by simp, Or.inl fun z hz => by linarith [hz.1, hz.2]⟩).2
  have hB2 : 2 ≤ b ^ (k + 1) := two_le_pow_scaleBase n k
  rcases hQ.block with hblock | ⟨hnp, -⟩
  · have hgap := sub_lt_of_no_multiple (by linarith) hQ.motion_le hblock
    have hnear := hQ.virtual_near
    have hgs := invs.gap
    have hgt := invt.gap
    have hhome : |((run input j s).home : ℝ) - s.home| < b ^ (k + 1) + 2 := by
      have := abs_home_sub_lt hgs hgt; linarith
    have h1 := natAbs_sub_le (r.position : ℤ) s.home (run input j s).home
    -- `b^(k+1) ≤ b D` and `D + 2 ≤ 2b D`
    have hbD : b ^ (k + 1) ≤ b * D := by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hkD (by linarith)
    have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    nlinarith
  · exact absurd hr' hnp

end

end ServiceWithDelay.ReluctantSweeper
