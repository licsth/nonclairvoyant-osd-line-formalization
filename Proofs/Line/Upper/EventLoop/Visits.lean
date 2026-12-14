import Proofs.Basic.Schedule

/-!
# Visits of a schedule under appended moves

Facts about `Schedule.stopsAt` and `Schedule.Visits` that the service loop needs: moves appended
at later times only add stops, and the last target of the moves is a stop at every later time.
-/

namespace ServiceWithDelay.Schedule

variable {n : ℕ}

/-- Moves appended at times `≥ t` keep every stop at time `t`. -/
theorem mem_stopsAt_append {start : Fin n} {moves extra : List (Move n)} {t : Time}
    (hextra : ∀ move ∈ extra, t ≤ move.time) {x : Fin n}
    (hx : x ∈ (⟨start, moves⟩ : Schedule n).stopsAt t) :
    x ∈ (⟨start, moves ++ extra⟩ : Schedule n).stopsAt t := by
  have hbefore : (⟨start, moves ++ extra⟩ : Schedule n).positionBefore t =
      (⟨start, moves⟩ : Schedule n).positionBefore t := by
    unfold positionBefore
    have hnil : extra.filter (fun move => decide (move.time < t)) = [] :=
      List.filter_eq_nil_iff.2 fun move hmem => by simpa using hextra move hmem
    rw [List.filter_append, hnil, List.append_nil]
  unfold stopsAt at hx ⊢
  rw [hbefore]
  rcases List.mem_cons.1 hx with rfl | hx
  · exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ ?_
    rw [List.filter_append, List.map_append]
    exact List.mem_append_left _ hx

/-- Moves appended at times `≥ t` keep every visit at time `t`. -/
theorem visits_append {start : Fin n} {moves extra : List (Move n)} {t : Time}
    (hextra : ∀ move ∈ extra, t ≤ move.time) {x : Fin n}
    (hx : (⟨start, moves⟩ : Schedule n).Visits t x) :
    (⟨start, moves ++ extra⟩ : Schedule n).Visits t x :=
  visits_iff_mem_stopsAt.mpr (mem_stopsAt_append hextra (visits_iff_mem_stopsAt.mp hx))

/-- The target of a move at time `t` is a stop at time `t`. -/
theorem target_mem_stopsAt {schedule : Schedule n} {move : Move n} (hmem : move ∈ schedule.moves)
    {t : Time} (ht : move.time = t) : move.target ∈ schedule.stopsAt t := by
  unfold stopsAt
  exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨move, List.mem_filter.2 ⟨hmem, by simpa using ht⟩,
    rfl⟩)

/-- Where the last move ends (or the start point) is a stop at every time from the last move
on. -/
theorem lastTarget_mem_stopsAt {start : Fin n} {moves : List (Move n)} {t : Time}
    (hle : ∀ move ∈ moves, move.time ≤ t) :
    (moves.map Move.target).getLastD start ∈ (⟨start, moves⟩ : Schedule n).stopsAt t := by
  rcases List.eq_nil_or_concat moves with rfl | ⟨init, last, rfl⟩
  · simp [stopsAt, positionBefore]
  · rw [List.concat_eq_append] at hle ⊢
    have hlast := hle last (by simp)
    rw [List.map_append, List.map_singleton, List.getLastD_concat]
    rcases hlast.lt_or_eq with hlt | heq
    · unfold stopsAt positionBefore
      have hlt' : decide (last.time < t) = true := by simpa using hlt
      rw [List.filter_append, List.filter_singleton, hlt']
      simp
    · exact target_mem_stopsAt (by simp) heq

end ServiceWithDelay.Schedule
