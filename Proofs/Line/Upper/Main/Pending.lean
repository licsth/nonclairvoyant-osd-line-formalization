import Proofs.Line.Upper.Main.Coverage

/-!
# Pending requests along the run

* A request that has arrived and is no longer pending never becomes pending again
  (`not_pending_run`); so a request pending at a later state, which has arrived by an earlier
  state, is pending there too (`pending_of_pending_run`).
* A pending request stays on the same side of the home: the home cannot walk past it without
  serving it (`side_run`).

Both need care because the request list may contain copies of a request: a copy arrives at the
same time, before every service from then on.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

/-- An arrived request that is not pending stays so. -/
theorem not_pending_run {input : Instance n} {s : State n} (invs : Inv input s) {r : Request n}
    (hp : r ∉ s.pending) (hu : r ∉ s.unseen) (k : ℕ) :
    r ∉ (run input k s).pending ∧ r ∉ (run input k s).unseen :=
  (run_induction (input := input) (fun st => r ∉ st.pending ∧ r ∉ st.unseen)
    (fun _ _ _ hQ h => not_pending_step h hQ.1 hQ.2) k s invs ⟨hp, hu⟩).2

/-- A request pending at a later state that is not unseen at an earlier state is pending
there. -/
theorem pending_of_pending_run {input : Instance n} {s : State n} (invs : Inv input s)
    {r : Request n}
    (hu : r ∉ s.unseen) {k : ℕ} (hr : r ∈ (run input k s).pending) : r ∈ s.pending := by
  by_contra hp
  exact (not_pending_run invs hp hu k).1 hr

/-- **A pending request stays on its side of the home**. -/
theorem side_run {input : Instance n} {s : State n} (invs : Inv input s) {r : Request n}
    (hr : r ∈ s.pending) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hside : 0 < σ * ((r.position : ℤ) - s.home)) (k : ℕ)
    (hr' : r ∈ (run input k s).pending) :
    0 < σ * ((r.position : ℤ) - (run input k s).home) := by
  have harr := invs.pending_arrived r hr
  have key := (run_induction (input := input)
    (fun st => (r ∉ st.pending ∧ r ∉ st.unseen) ∨
      (0 < σ * ((r.position : ℤ) - st.home) ∧ s.now ≤ st.now))
    (fun state action inv hQ h => ?_) k s invs (Or.inr ⟨hside, le_rfl⟩)).2
  · exact key.elim (fun hn => absurd hr' hn.1) And.left
  · rcases hQ with ⟨hnp, hnu⟩ | ⟨hpos, hle⟩
    · exact Or.inl (not_pending_step h hnp hnu)
    cases action with
    | arrival request =>
        obtain ⟨rest, hunseen, -⟩ := nextAction?_eq_arrival h
        exact Or.inr ⟨hpos, hle.trans (inv.unseen_late request (by simp [hunseen]))⟩
    | service time =>
        have hnow : state.now ≤ time := now_le_of_nextServiceTime? (nextAction?_eq_service h).1
        by_cases hmem : r ∈ (step input state (.service time)).pending
        · right
          refine ⟨?_, hle.trans hnow⟩
          -- the walk goes from the home to the new home without passing `r`
          have hpass := of_decide_eq_true (List.mem_filter.1 hmem).2
          show 0 < σ * ((r.position : ℤ) - nextHome state time)
          by_contra hneg
          apply hpass
          refine ⟨state.home, List.mem_cons_self, nextHome state time,
            List.mem_cons_of_mem _ (nextHome_mem_walk state time), ?_⟩
          rw [Set.mem_uIcc]
          rcases hσ with rfl | rfl <;> omega
        · exact Or.inl ⟨hmem, not_unseen_of_service inv h ((harr.trans hle).trans hnow)⟩

end

end ServiceWithDelay.ReluctantSweeper
