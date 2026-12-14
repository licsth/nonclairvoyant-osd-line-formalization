import Model.Algorithms
import Proofs.Basic.List

/-!
# Path lengths, time windows, visits and service times

General facts about the model of `Model/`:
* path lengths: splitting a path, dropping points (triangle inequality), and lower bounds by the
  distance of two of its points or by the number of different points;
* the *window* `[a, b]` of a chronological schedule: the path from its position before `a` through
  the targets of its moves at times in `[a, b]`. It contains every stop at a time in `[a, b]`, and
  the costs of disjoint windows add up to at most the cost of the schedule;
* visits up to time `t` depend only on the moves up to `t`;
* service times: a request is served no later than any visit, and not before the first one.
-/

namespace ServiceWithDelay

open scoped NNReal

noncomputable section

variable {n : ℕ}

/-! ## Path lengths -/

namespace FiniteMetric

variable (metric : FiniteMetric n)

@[simp] theorem pathLength_nil : metric.pathLength [] = 0 := rfl

@[simp] theorem pathLength_singleton (x : Fin n) : metric.pathLength [x] = 0 := rfl

@[simp] theorem pathLength_cons_cons (x y : Fin n) (rest : List (Fin n)) :
    metric.pathLength (x :: y :: rest) = metric.dist x y + metric.pathLength (y :: rest) := rfl

/-- Splitting a path at one of its points. -/
theorem pathLength_cons_append (x : Fin n) (u v : List (Fin n)) :
    metric.pathLength (x :: (u ++ v)) =
      metric.pathLength (x :: u) + metric.pathLength (u.getLastD x :: v) := by
  induction u generalizing x with
  | nil => simp
  | cons y u ih =>
    rw [List.cons_append, pathLength_cons_cons, ih, pathLength_cons_cons, List.getLastD_cons,
      add_assoc]

theorem pathLength_le_cons (x : Fin n) (l : List (Fin n)) :
    metric.pathLength l ≤ metric.pathLength (x :: l) := by
  cases l with
  | nil => simp
  | cons y l => exact le_add_self

theorem pathLength_cons_le (x y : Fin n) (l : List (Fin n)) :
    metric.pathLength (x :: l) ≤ metric.dist x y + metric.pathLength (y :: l) := by
  cases l with
  | nil => simp
  | cons z l =>
    simp only [pathLength_cons_cons, ← add_assoc]
    gcongr
    exact metric.dist_triangle x y z

theorem pathLength_cons_le_of_sublist {l L : List (Fin n)} (h : l.Sublist L) (x : Fin n) :
    metric.pathLength (x :: l) ≤ metric.pathLength (x :: L) := by
  induction h generalizing x with
  | slnil => simp
  | cons y _ ih => exact (ih x).trans (metric.pathLength_cons_le x y _)
  | cons_cons y _ ih =>
    simp only [pathLength_cons_cons]
    gcongr
    exact ih y

/-- Dropping points from a path does not make it longer (triangle inequality). -/
theorem pathLength_le_of_sublist {l L : List (Fin n)} (h : l.Sublist L) :
    metric.pathLength l ≤ metric.pathLength L := by
  induction h with
  | slnil => exact le_rfl
  | cons y _ ih => exact ih.trans (metric.pathLength_le_cons y _)
  | cons_cons y h _ => exact metric.pathLength_cons_le_of_sublist h y

/-- A path is at least as long as the distance of any two of its points. -/
theorem dist_le_pathLength {x y : Fin n} {l : List (Fin n)} (hx : x ∈ l) (hy : y ∈ l) :
    metric.dist x y ≤ metric.pathLength l := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    have pair : ∀ {u : Fin n}, u ∈ l → metric.dist z u ≤ metric.pathLength (z :: l) := by
      intro u hu
      simpa using metric.pathLength_le_of_sublist
        (List.Sublist.cons_cons z (List.singleton_sublist.mpr hu))
    rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
    · simp [h1, h2, metric.dist_self]
    · rw [h1]; exact pair h2
    · rw [h2, metric.dist_comm]; exact pair h1
    · exact (ih h1 h2).trans (metric.pathLength_le_cons z l)

/-- If different points are at distance at least `δ`, a path through `d` different points has
length at least `δ (d - 1)`. -/
theorem card_mul_le_pathLength {δ : ℝ≥0} (hδ : ∀ x y, x ≠ y → δ ≤ metric.dist x y)
    (l : List (Fin n)) : δ * l.toFinset.card ≤ metric.pathLength l + δ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      rw [List.toFinset_cons, pathLength_cons_cons]
      by_cases hxy : x = y
      · subst hxy
        rw [Finset.insert_eq_of_mem (by simp)]
        exact ih.trans (by gcongr; exact le_add_self)
      · calc δ * ((insert x (y :: l).toFinset).card : ℝ≥0)
            ≤ δ * ((y :: l).toFinset.card + 1) := by
              gcongr; exact_mod_cast Finset.card_insert_le _ _
          _ ≤ metric.pathLength (y :: l) + δ + metric.dist x y := by
              rw [mul_add, mul_one]; gcongr; exact hδ x y hxy
          _ = _ := by ring

end FiniteMetric

/-! ## Moves of a chronological schedule -/

/-- The moves of a chronological list with a property `p` split at time `t`. -/
theorem filter_split {l : List (Move n)} (h : l.Pairwise fun earlier later => earlier.time ≤ later.time)
    (t : Time) {p q r : Move n → Bool} (hq : ∀ move, q move ↔ p move ∧ move.time < t)
    (hr : ∀ move, r move ↔ p move ∧ t ≤ move.time) :
    l.filter p = l.filter q ++ l.filter r := by
  induction l with
  | nil => simp
  | cons move rest ih =>
    obtain ⟨hmove, hrest⟩ := List.pairwise_cons.mp h
    by_cases ht : move.time < t
    · have hq' : q move = p move := Bool.eq_iff_iff.mpr ((hq move).trans (by simp [ht]))
      have hr' : r move = false := by
        rw [Bool.eq_false_iff]; intro hr'; exact absurd ((hr move).mp hr').2 (not_le.mpr ht)
      simp only [List.filter_cons, hq', hr', ih hrest]
      split_ifs <;> simp_all
    · have hall : ∀ a ∈ move :: rest, t ≤ a.time := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact not_lt.mp ht
        · exact (not_lt.mp ht).trans (hmove a ha)
      rw [List.filter_eq_nil_iff.mpr fun a ha hqa => absurd ((hq a).mp hqa).2
        (not_lt.mpr (hall a ha)), List.nil_append]
      exact List.filter_congr fun a ha => Bool.eq_iff_iff.mpr (by rw [hr]; simp [hall a ha])

namespace Schedule

variable (schedule : Schedule n)

/-- The points the server stops at during time `t`: where it is before `t`, and the targets of
its moves at time `t`. -/
def stopsAt (t : Time) : List (Fin n) :=
  schedule.positionBefore t :: (schedule.moves.filter fun move => move.time = t).map Move.target

/-- The server visits a point at time `t` exactly if it is one of its stops at time `t`. -/
theorem visits_iff_mem_stopsAt {schedule : Schedule n} {t : Time} {x : Fin n} :
    schedule.Visits t x ↔ x ∈ schedule.stopsAt t := by
  simp only [Visits, stopsAt, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨move, hmem, ht, hx⟩)
    · exact .inl h.symm
    · exact .inr ⟨move, ⟨hmem, ht⟩, hx⟩
  · rintro (h | ⟨move, ⟨hmem, ht⟩, hx⟩)
    · exact .inl h.symm
    · exact .inr ⟨move, hmem, ht, hx⟩

/-- The moves at times in `[a, b]`. -/
def movesIn (a b : Time) : List (Move n) :=
  schedule.moves.filter fun move => a ≤ move.time ∧ move.time ≤ b

/-- The path of the window `[a, b]`: the position before `a`, then the targets of the moves at
times in `[a, b]`. -/
def windowPath (a b : Time) : List (Fin n) :=
  schedule.positionBefore a :: (schedule.movesIn a b).map Move.target

/-- The distance travelled in the window `[a, b]`. -/
def windowCost (metric : FiniteMetric n) (a b : Time) : ℝ≥0 :=
  metric.pathLength (schedule.windowPath a b)

variable {schedule}
variable (chronological : schedule.moves.Pairwise fun earlier later => earlier.time ≤ later.time)
include chronological

theorem positionBefore_eq {a b : Time} (hab : a ≤ b) :
    schedule.positionBefore b =
      ((schedule.moves.filter fun move => a ≤ move.time ∧ move.time < b).map
        Move.target).getLastD (schedule.positionBefore a) := by
  unfold positionBefore
  rw [filter_split chronological a (q := fun move => move.time < a)
    (r := fun move => a ≤ move.time ∧ move.time < b) (fun move => by
      simp only [decide_eq_true_eq]
      exact ⟨fun h => ⟨h.trans_le hab, h⟩, fun h => h.2⟩)
    (fun move => by simp only [decide_eq_true_eq]; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩),
    List.map_append, getLastD_append]

theorem movesIn_eq_append {a c d : Time} (hac : a ≤ c) (hcd : c ≤ d) :
    schedule.movesIn a d =
      (schedule.moves.filter fun move => a ≤ move.time ∧ move.time < c) ++ schedule.movesIn c d :=
  filter_split chronological c
    (fun move => by
      simp only [decide_eq_true_eq]
      exact ⟨fun h => ⟨⟨h.1, h.2.le.trans hcd⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩)
    (fun move => by
      simp only [decide_eq_true_eq]
      exact ⟨fun h => ⟨⟨hac.trans h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩)

/-- Shrinking a window does not increase its cost. -/
theorem windowCost_mono (metric : FiniteMetric n) {a a' b' b : Time} (ha : a ≤ a') (hab : a' ≤ b')
    (hb : b' ≤ b) : schedule.windowCost metric a' b' ≤ schedule.windowCost metric a b := by
  unfold windowCost windowPath
  rw [movesIn_eq_append chronological ha (hab.trans hb), List.map_append,
    metric.pathLength_cons_append, ← positionBefore_eq chronological ha]
  refine le_add_left (metric.pathLength_cons_le_of_sublist ?_ _)
  exact (List.monotone_filter_right _ fun move h => by
    simp only [decide_eq_true_eq] at h ⊢; exact ⟨h.1, h.2.trans hb⟩).map _

/-- The costs of two disjoint windows add up to at most the cost of a window containing both. -/
theorem windowCost_add_le (metric : FiniteMetric n) {a b c d : Time} (hac : a ≤ c) (hbc : b < c)
    (hcd : c ≤ d) :
    schedule.windowCost metric a b + schedule.windowCost metric c d ≤
      schedule.windowCost metric a d := by
  unfold windowCost windowPath
  rw [movesIn_eq_append chronological hac hcd (a := a), List.map_append,
    metric.pathLength_cons_append, ← positionBefore_eq chronological hac]
  refine add_le_add_left (metric.pathLength_cons_le_of_sublist ?_ _) _ |>.trans_eq' rfl
  exact (List.monotone_filter_right _ fun move h => by
    simp only [decide_eq_true_eq] at h ⊢; exact ⟨h.1, h.2.trans_lt hbc⟩).map _

/-- The windows `[a + jL, a + jL + w]` for `j < J`, with `w < L`, cost at most the window
`[a', a + JL]` for `a' ≤ a`. -/
theorem sum_windowCost_le (metric : FiniteMetric n) {a' a L w : Time} (ha : a' ≤ a) (hw : w < L)
    (J : ℕ) :
    ∑ j ∈ Finset.range J, schedule.windowCost metric (a + j * L) (a + j * L + w) ≤
      schedule.windowCost metric a' (a + J * L) := by
  have aux : ∀ i : ℕ, ∑ j ∈ Finset.range (i + 1),
      schedule.windowCost metric (a + j * L) (a + j * L + w) ≤
        schedule.windowCost metric a' (a + i * L + w) := by
    intro i
    induction i with
    | zero =>
      simpa using windowCost_mono chronological metric ha le_self_add le_rfl
    | succ i ih =>
      rw [Finset.sum_range_succ]
      refine (add_le_add_left ih _).trans (windowCost_add_le chronological metric ?_ ?_ le_self_add)
      · exact ha.trans le_self_add
      · push_cast; rw [add_one_mul, ← add_assoc]; gcongr
  cases J with
  | zero => simp
  | succ i =>
    refine (aux i).trans (windowCost_mono chronological metric le_rfl
      (ha.trans (le_self_add.trans le_self_add)) ?_)
    push_cast; rw [add_one_mul, ← add_assoc]; gcongr

omit chronological in
/-- A window from time `0` costs at most the whole schedule. -/
theorem windowCost_zero_le_moveCost (input : Instance n) (b : Time) :
    schedule.windowCost input.metric 0 b ≤ schedule.moveCost input := by
  unfold windowCost windowPath moveCost
  have : schedule.positionBefore 0 = schedule.start := by
    simp [positionBefore]
  rw [this]
  exact input.metric.pathLength_cons_le_of_sublist ((List.filter_sublist).map _) _

/-- Every stop in the window `[a, b]` lies on its path. -/
theorem mem_windowPath {a b s : Time} {x : Fin n} (has : a ≤ s) (hsb : s ≤ b)
    (visits : schedule.Visits s x) : x ∈ schedule.windowPath a b := by
  rcases List.mem_cons.mp (visits_iff_mem_stopsAt.mp visits) with rfl | hx
  · rw [positionBefore_eq chronological has]
    rcases List.mem_cons.mp List.getLastD_mem_cons with h | h
    · rw [h]; exact List.mem_cons_self
    · obtain ⟨move, hmove, hm'⟩ := List.mem_map.mp h
      rw [← hm']
      obtain ⟨hm, hp⟩ := List.mem_filter.mp hmove
      simp only [decide_eq_true_eq] at hp
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨hm, by simp only [decide_eq_true_eq]; exact ⟨hp.1, hp.2.le.trans hsb⟩⟩))
  · obtain ⟨move, hmove, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hm, hp⟩ := List.mem_filter.mp hmove
    simp only [decide_eq_true_eq] at hp
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨hm, by simp only [decide_eq_true_eq]; exact ⟨hp ▸ has, hp ▸ hsb⟩⟩))

omit chronological

/-! ## Visits and service times -/

/-- The server visits the target of each of its moves at the time of the move. -/
theorem visits_of_mem {move : Move n} (h : move ∈ schedule.moves) :
    schedule.Visits move.time move.target :=
  .inr ⟨move, h, rfl, rfl⟩

/-- Visits up to time `t` depend only on the moves up to `t`. -/
theorem visits_upTo {s t : Time} (hst : s ≤ t) (x : Fin n) :
    (schedule.upTo t).Visits s x ↔ schedule.Visits s x := by
  have h1 : (schedule.moves.filter fun move => move.time ≤ t).filter (fun move => move.time < s) =
      schedule.moves.filter fun move => move.time < s := by
    rw [List.filter_filter]
    exact List.filter_congr fun move _ => by
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, h.le.trans hst⟩⟩
  have h2 : (schedule.moves.filter fun move => move.time ≤ t).filter (fun move => move.time = s) =
      schedule.moves.filter fun move => move.time = s := by
    rw [List.filter_filter]
    exact List.filter_congr fun move _ => by
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hst⟩⟩
  simp only [visits_iff_mem_stopsAt, stopsAt, positionBefore, upTo, h1, h2]

/-- A request is served no later than any visit to its point after its arrival. -/
theorem serviceTime_le {request : Request n} {s : Time} (has : request.arrival ≤ s)
    (visits : schedule.Visits s request.position) : schedule.serviceTime request ≤ s :=
  csInf_le' ⟨has, visits⟩

/-- A request that is served at some time, but not at a time in `[arrival, c)`, is served at `c`
or later. -/
theorem le_serviceTime {request : Request n}
    (served : ∃ t, request.arrival ≤ t ∧ schedule.Visits t request.position) {c : Time}
    (none : ∀ s, request.arrival ≤ s → s < c → ¬ schedule.Visits s request.position) :
    c ≤ schedule.serviceTime request := by
  by_contra hlt
  obtain ⟨s, ⟨has, hs⟩, hsc⟩ := exists_lt_of_csInf_lt
    (show Set.Nonempty {t | request.arrival ≤ t ∧ schedule.Visits t request.position} from served)
    (not_le.mp hlt)
  exact none s has hsc hs

end Schedule

end

end ServiceWithDelay
