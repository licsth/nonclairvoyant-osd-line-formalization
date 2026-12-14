import Proofs.Line.Upper.EventLoop.Observation

/-!
# Twins make the same moves up to time `t`

Runs on two instances indistinguishable at time `t` make the same moves up to `t`, so
ReluctantSweeper is nonclairvoyant. While the next action is due by `t`, both runs take
the same action and stay twins (`Observation.lean`); once it is due after `t`, every later move
of either run comes after `t`.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

theorem now_le_time {input : Instance n} {state : State n} (inv : Inv input state)
    {action : Action n}
    (h : nextAction? state = some action) : state.now ≤ action.time := by
  cases action with
  | arrival request =>
      obtain ⟨rest, hunseen, -⟩ := nextAction?_eq_arrival h
      exact inv.unseen_late request (by simp [hunseen])
  | service time => exact now_le_of_nextServiceTime? (nextAction?_eq_service h).1

theorem step_now (input : Instance n) (state : State n) (action : Action n) :
    (step input state action).now = action.time := by
  cases action <;> rfl

/-- An action appends moves at its own time. -/
theorem step_moves (input : Instance n) (state : State n) (action : Action n) :
    ∃ new, (step input state action).moves = state.moves ++ new ∧
      ∀ move ∈ new, move.time = action.time := by
  cases action with
  | arrival request => exact ⟨[], by simp [step], by simp⟩
  | service time =>
      refine ⟨serviceMoves input state time, rfl, ?_⟩
      intro move hmove
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hmove
      rfl

/-- Once the next action is due after `t`, the run makes no more moves by `t`. -/
theorem run_moves_late (input : Instance n) (t : Time) :
    ∀ (fuel : ℕ) (state : State n), Inv input state →
      (∀ action, nextAction? state = some action → t < action.time) →
      (run input fuel state).moves.filter (fun move => move.time ≤ t) =
        state.moves.filter (fun move => move.time ≤ t) := by
  intro fuel
  induction fuel with
  | zero => intro state _ _; rfl
  | succ fuel ih =>
      intro state inv hlate
      cases h : nextAction? state with
      | none => rw [run, h]
      | some action =>
          rw [run, h]
          dsimp only
          have hlt := hlate action h
          obtain ⟨inv', -⟩ := inv_step inv h
          rw [ih _ inv' fun other hother =>
            lt_of_lt_of_le hlt ((step_now input state action).symm.le.trans
              (now_le_time inv' hother))]
          obtain ⟨new, hmoves, hnew⟩ := step_moves input state action
          have hnil : new.filter (fun move => decide (move.time ≤ t)) = [] :=
            List.filter_eq_nil_iff.2 fun move hmove => by simpa [hnew move hmove] using hlt
          rw [hmoves, List.filter_append, hnil, List.append_nil]

theorem ActionTwin.time_eq {t : Time} {first second : Action n} (h : ActionTwin t first second) :
    first.time = second.time := by
  cases h with
  | arrival hagree => exact hagree.arrival
  | service => rfl

/-- Twins make the same moves up to `t`, with any fuel. -/
theorem run_twin {input₁ input₂ : Instance n} (t : Time) :
    ∀ (fuel : ℕ) (first second : State n), Inv input₁ first → Inv input₂ second →
      Twin t first second →
      (run input₁ fuel first).moves.filter (fun move => move.time ≤ t) =
        (run input₂ fuel second).moves.filter (fun move => move.time ≤ t) := by
  intro fuel
  induction fuel with
  | zero => intro first second _ _ twin; simp only [run, twin.moves]
  | succ fuel ih =>
      intro first second inv₁ inv₂ twin
      by_cases hdue : ∃ action, nextAction? first = some action ∧ action.time ≤ t
      · obtain ⟨action₁, h₁, hle⟩ := hdue
        obtain ⟨action₂, h₂, hagree⟩ := nextAction?_twin inv₁ inv₂ twin h₁ hle
        rw [run, h₁, run, h₂]
        exact ih _ _ (inv_step inv₁ h₁).1 (inv_step inv₂ h₂).1
          (step_twin twin h₁ h₂ hagree hle)
      · simp only [not_exists, not_and, not_le] at hdue
        have hlate₂ : ∀ action, nextAction? second = some action → t < action.time := by
          intro action₂ h₂
          by_contra hle
          rw [not_lt] at hle
          obtain ⟨action₁, h₁, hagree⟩ := nextAction?_twin inv₂ inv₁ twin.symm h₂ hle
          exact absurd (hagree.time_eq ▸ hle) (not_le.2 (hdue action₁ h₁))
        rw [run_moves_late input₁ t _ first inv₁ hdue,
          run_moves_late input₂ t _ second inv₂ hlate₂, twin.moves]

/-- **ReluctantSweeper is nonclairvoyant**: on instances indistinguishable at
time `t`, it makes the same moves up to `t`. -/
theorem schedule_upTo_eq {first second : Instance n} {t : Time} (h : first.AgreeUpTo second t) :
    (schedule first).upTo t = (schedule second).upTo t := by
  have hfuel₁ : 2 * first.requests.length ≤
      2 * (first.requests.length + second.requests.length) := by omega
  have hfuel₂ : 2 * second.requests.length ≤
      2 * (first.requests.length + second.requests.length) := by omega
  rw [schedule_eq_run first hfuel₁, schedule_eq_run second hfuel₂]
  have htwin : Twin t (initialState first) (initialState second) :=
    ⟨rfl, by simp [initialState, h.start], by simp [initialState, h.start], rfl, rfl, .nil,
      h.requests⟩
  simp only [Schedule.upTo, h.start]
  rw [run_twin t _ _ _ (inv_initial first) (inv_initial second) htwin]

end

end ServiceWithDelay.ReluctantSweeper
