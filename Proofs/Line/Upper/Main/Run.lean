import Proofs.Line.Upper.Cost.Services

/-!
# The states of a run

The analysis follows a request or the comparator along the run. A state *of the run from `s`* is
`run input k s` for some `k`; these are the moments at rest that `ALG` passes through. Properties preserved by every action hold along the run
(`run_induction`), and the run splits (`run_add`).
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

theorem run_of_none {input : Instance n} {state : State n} (h : nextAction? state = none) :
    ∀ k, run input k state = state
  | 0 => rfl
  | _ + 1 => run_succ_none h

/-- The run of `a + b` actions is the run of `b` actions after the run of `a`. -/
theorem run_add (input : Instance n) :
    ∀ (a b : ℕ) (state : State n), run input (a + b) state = run input b (run input a state) := by
  intro a
  induction a with
  | zero => intro b state; simp [run]
  | succ a ih =>
      intro b state
      rw [Nat.add_right_comm]
      cases h : nextAction? state with
      | none => rw [run_succ_none h, run_succ_none h, run_of_none h]
      | some action => rw [run_succ_of_some h, run_succ_of_some h, ih]

/-- A property that every action preserves, together with the invariants, holds along the
run. -/
theorem run_induction {input : Instance n} (P : State n → Prop)
    (hstep : ∀ state action, Inv input state → P state → nextAction? state = some action →
      P (step input state action)) :
    ∀ (k : ℕ) (state : State n), Inv input state → P state →
      Inv input (run input k state) ∧ P (run input k state) := by
  intro k
  induction k with
  | zero => intro state inv hP; exact ⟨inv, hP⟩
  | succ k ih =>
      intro state inv hP
      cases h : nextAction? state with
      | none => rw [run_succ_none h]; exact ⟨inv, hP⟩
      | some action =>
          rw [run_succ_of_some h]
          exact ih _ (inv_step inv h).1 (hstep state action inv hP h)

/-- The invariants hold along the run. -/
theorem inv_run {input : Instance n} {state : State n} (inv : Inv input state) (k : ℕ) :
    Inv input (run input k state) :=
  (run_induction (input := input) (fun _ => True) (fun _ _ _ _ _ => trivial) k state inv
    trivial).1

/-- Time does not go back along the run. -/
theorem now_le_run {input : Instance n} {state : State n} (inv : Inv input state) (k : ℕ) :
    state.now ≤ (run input k state).now :=
  (run_induction (input := input) (fun st => state.now ≤ st.now)
    (fun _ _ inv hP h => hP.trans (now_le_step inv h)) k state inv le_rfl).2

/-- Every service of the run from `s` starts at a state of the run from `s`, and every later service
starts at a state of the run from the end of the earlier one. -/
theorem services_run (input : Instance n) :
    ∀ (fuel : ℕ) (state : State n),
      (∀ service ∈ services input fuel state, ∃ k, run input k state = service.1) ∧
      (services input fuel state).Pairwise fun earlier later =>
        ∃ k, run input k (step input earlier.1 (.service earlier.2)) = later.1 := by
  intro fuel
  induction fuel with
  | zero => intro state; simp [services]
  | succ fuel ih =>
      intro state
      cases h : nextAction? state with
      | none => simp [services_succ_none h]
      | some action =>
          obtain ⟨ih1, ih2⟩ := ih (step input state action)
          have hshift : ∀ service ∈ services input fuel (step input state action),
              ∃ k, run input k state = service.1 := by
            intro service hmem
            obtain ⟨k, hk⟩ := ih1 service hmem
            exact ⟨k + 1, by rw [run_succ_of_some h, hk]⟩
          cases action with
          | arrival request =>
              rw [services_succ_arrival h]
              exact ⟨hshift, ih2⟩
          | service time =>
              rw [services_succ_service h]
              exact ⟨List.forall_mem_cons.2 ⟨⟨0, rfl⟩, hshift⟩, List.pairwise_cons.2 ⟨ih1, ih2⟩⟩

end

end ServiceWithDelay.ReluctantSweeper
