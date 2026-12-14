import Proofs.Line.Upper.EventLoop.Invariants

/-!
# Running the service loop to the end

The fuel `2 · #requests` suffices: each action decreases the measure `2 · #unseen + #pending`, so
the loop stops with no action left. Then nothing is unseen and nothing is pending, since a
pending request makes a side full eventually. More fuel changes nothing.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

/-- With nothing unseen or pending there is no next action. -/
theorem nextAction?_eq_none_of_empty {state : State n} (hunseen : state.unseen = [])
    (hpending : state.pending = []) : nextAction? state = none := by
  refine nextAction?_eq_none.2 ⟨hunseen, nextServiceTime?_eq_none.2 ?_⟩
  refine Set.eq_empty_of_forall_notMem fun t ht => ?_
  rcases ht.2 with hfull | hfull <;>
  · obtain ⟨request, hmem, -⟩ := full_iff.1 hfull
    simp [hpending] at hmem

/-- With enough fuel, the service loop ends in a state with the invariants and no next action. -/
theorem run_spec (input : Instance n) :
    ∀ (fuel : ℕ) (state : State n), Inv input state → measure state ≤ fuel →
      Inv input (run input fuel state) ∧ nextAction? (run input fuel state) = none := by
  intro fuel
  induction fuel with
  | zero =>
      intro state inv hmeasure
      obtain ⟨hunseen, hpending⟩ : state.unseen = [] ∧ state.pending = [] := by
        simpa [measure] using hmeasure
      exact ⟨inv, nextAction?_eq_none_of_empty hunseen hpending⟩
  | succ fuel ih =>
      intro state inv hmeasure
      cases h : nextAction? state with
      | none => rw [run, h]; exact ⟨inv, h⟩
      | some action =>
          simp only [run, h]
          obtain ⟨inv', hlt⟩ := inv_step inv h
          exact ih _ inv' (by omega)

/-- A state with the invariants and no next action has served everything. -/
theorem done_of_none {input : Instance n} {state : State n} (inv : Inv input state)
    (h : nextAction? state = none) : state.unseen = [] ∧ state.pending = [] := by
  obtain ⟨hunseen, hservice⟩ := nextAction?_eq_none.1 h
  refine ⟨hunseen, List.eq_nil_iff_forall_not_mem.2 fun request hmem => ?_⟩
  have := fullTimes_nonempty hmem (inv.pending_away request hmem)
  rw [nextServiceTime?_eq_none.1 hservice] at this
  exact Set.not_nonempty_empty this

/-- The state at the end of ReluctantSweeper's run. -/
abbrev finalState (input : Instance n) : State n :=
  run input (2 * input.requests.length) (initialState input)

theorem measure_initial (input : Instance n) :
    measure (initialState input) = 2 * input.requests.length := by
  simp [measure, initialState]

theorem finalState_spec (input : Instance n) :
    Inv input (finalState input) ∧ nextAction? (finalState input) = none :=
  run_spec input _ _ (inv_initial input) (measure_initial input).le

/-- More fuel than needed changes nothing. -/
theorem run_add_of_none (input : Instance n) :
    ∀ (fuel extra : ℕ) (state : State n), nextAction? (run input fuel state) = none →
      run input (fuel + extra) state = run input fuel state := by
  intro fuel
  induction fuel with
  | zero =>
      intro extra state h
      cases extra with
      | zero => rfl
      | succ extra => simp only [run] at h ⊢; simp [h]
  | succ fuel ih =>
      intro extra state h
      rw [Nat.add_right_comm]
      cases hn : nextAction? state with
      | none => simp [run, hn]
      | some action =>
          simp only [run, hn] at h ⊢
          exact ih extra _ h

/-- ReluctantSweeper's schedule is the run with any fuel beyond `2 · #requests`. -/
theorem schedule_eq_run (input : Instance n) {fuel : ℕ} (hfuel : 2 * input.requests.length ≤ fuel) :
    schedule input = ⟨input.start, (run input fuel (initialState input)).moves⟩ := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hfuel
  rw [run_add_of_none input _ _ _ (finalState_spec input).2]
  rfl

/-- **ReluctantSweeper's schedule is feasible**: it starts at the start point,
its moves are chronological, and it serves every request. -/
theorem feasible_schedule (input : Instance n) : (schedule input).Feasible input := by
  obtain ⟨inv, hnone⟩ := finalState_spec input
  obtain ⟨hunseen, hpending⟩ := done_of_none inv hnone
  refine ⟨rfl, inv.chronological, fun request hmem => ?_⟩
  rcases inv.served request hmem with h | h | ⟨t, hat, -, hvis⟩
  · simp [hunseen] at h
  · simp [hpending] at h
  · exact ⟨t, hat, hvis⟩

end

end ServiceWithDelay.ReluctantSweeper
