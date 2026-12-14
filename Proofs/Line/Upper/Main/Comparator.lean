import Proofs.Line.Upper.Cost.Services

/-!
# The comparator's position and travel over time

For the analysis, `OPT` is any schedule with chronological moves. At a time `t`, `OPT`'s walk
comes before `ALG`'s services (on the timeline), so at a service
at time `t` the comparator stands where its moves of times `≤ t` end: `optPos S t`. The distance
it has travelled by then is `optTravel S t`. Between two times, the comparator moves by at most the
distance it travels (`abs_optPos_sub_le`), and it travels at most its move cost in total
(`optTravel_le_moveCost`).
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

/-- The place of a move on the line: its target, as a real. -/
def place (move : Move n) : ℝ := coord move.target

/-- The places of the moves at times `≤ t`. -/
def targetsUpTo (S : Schedule n) (t : Time) : List ℝ :=
  (S.moves.filter fun move => move.time ≤ t).map place

/-- Where the comparator stands after its moves at times `≤ t`. -/
def optPos (S : Schedule n) (t : Time) : ℝ := (targetsUpTo S t).getLastD (coord S.start)

/-- The distance the comparator travels by its moves at times `≤ t`. -/
def optTravel (S : Schedule n) (t : Time) : ℝ := pathLength ((coord S.start) :: targetsUpTo S t)

/-! ## Paths -/

/-- A path is at least as long as the distance between its ends. -/
theorem abs_getLastD_sub_le (a : ℝ) : ∀ l : List ℝ, |l.getLastD a - a| ≤ pathLength (a :: l)
  | [] => by simp
  | b :: l => by
      rw [coe_pathLength_cons_cons, List.getLastD_cons]
      linarith [abs_getLastD_sub_le b l, abs_sub_le (l.getLastD b) b a, abs_sub_comm a b]

/-! ## Chronological moves -/

/-- For chronological moves, a predicate closed downwards in time selects a prefix: the moves
selected by a weaker predicate `q` are those selected by `p`, then the rest selected by `q`. -/
theorem filter_eq_append_of_closed {p q : Move n → Bool} (hpq : ∀ m, p m → q m)
    (hp : ∀ a b : Move n, a.time ≤ b.time → p b → p a) :
    ∀ ms : List (Move n), ms.Pairwise (fun earlier later => earlier.time ≤ later.time) →
      ms.filter q = ms.filter p ++ (ms.filter fun m => !p m).filter q
  | [] => fun _ => by simp
  | m :: rest => fun hsorted => by
      have ih := filter_eq_append_of_closed hpq hp rest hsorted.of_cons
      by_cases hm : p m
      · simp [hm, hpq m hm, ih]
      · have hnil : rest.filter p = [] := List.filter_eq_nil_iff.2 fun b hb hpb =>
          hm (hp m b ((List.pairwise_cons.1 hsorted).1 b hb) hpb)
        rw [hnil, List.nil_append] at ih
        by_cases hq : q m <;> simp [hm, hq, hnil, ih]

/-- For chronological moves and `s ≤ t`, the moves up to `t` are the moves up to `s` followed by
the moves in `(s, t]`. -/
theorem filter_le_eq_append {s t : Time} (hst : s ≤ t) (moves : List (Move n))
    (hsorted : moves.Pairwise fun earlier later => earlier.time ≤ later.time) :
    moves.filter (fun move => move.time ≤ t) =
      moves.filter (fun move => move.time ≤ s) ++
        moves.filter (fun move => s < move.time ∧ move.time ≤ t) := by
  rw [filter_eq_append_of_closed (p := fun move => move.time ≤ s)
    (by simpa using fun m hm => hm.trans hst) (by simpa using fun a b hab hb => hab.trans hb)
    moves hsorted, List.filter_filter]
  congr 2; funext move; simp [← not_le, Bool.and_comm]

/-- **The comparator moves at most what it travels**: for chronological moves and `s ≤ t`,
`|o(t) - o(s)| ≤ M(t) - M(s)` (used for towards services). -/
theorem abs_optPos_sub_le {S : Schedule n}
    (hsorted : S.moves.Pairwise fun earlier later => earlier.time ≤ later.time) {s t : Time}
    (hst : s ≤ t) : |optPos S t - optPos S s| ≤ optTravel S t - optTravel S s := by
  unfold optPos optTravel targetsUpTo
  rw [filter_le_eq_append hst _ hsorted, List.map_append, coe_pathLength_cons_append, getLastD_append]
  have := abs_getLastD_sub_le
    (((S.moves.filter fun move => move.time ≤ s).map place).getLastD (coord S.start))
    ((S.moves.filter fun move => s < move.time ∧ move.time ≤ t).map place)
  linarith

/-- Chronological moves split into the moves up to `t` and the later ones. -/
theorem filter_le_append_not {moves : List (Move n)}
    (hsorted : moves.Pairwise fun earlier later => earlier.time ≤ later.time) (t : Time) :
    moves = moves.filter (fun move => move.time ≤ t) ++
      moves.filter (fun move => ¬ move.time ≤ t) := by
  simpa [← not_le] using filter_eq_append_of_closed (p := fun move => move.time ≤ t)
    (q := fun _ => true)
    (fun _ _ => rfl) (by simpa using fun a b hab hb => hab.trans hb) moves hsorted

/-- On the uniform line, the comparator travels at most its move cost. -/
theorem optTravel_le_moveCost {input : Instance n} (hline : input.metric = uniformLine n)
    {S : Schedule n} (hsorted : S.moves.Pairwise fun earlier later => earlier.time ≤ later.time)
    (t : Time) : optTravel S t ≤ S.moveCost input := by
  have hsplit := filter_le_append_not hsorted t
  rw [Line.moveCost_eq S hline, List.map_cons, List.map_map]
  unfold optTravel targetsUpTo
  conv_rhs => rw [hsplit]
  rw [List.map_append, coe_pathLength_cons_append]
  exact le_add_of_nonneg_right (NNReal.coe_nonneg _)

/-- At the start, the comparator is within its travel of its start point. -/
theorem abs_optPos_sub_start_le (S : Schedule n) (t : Time) :
    |optPos S t - (coord S.start)| ≤ optTravel S t :=
  abs_getLastD_sub_le _ _

end

end ServiceWithDelay.ReluctantSweeper
