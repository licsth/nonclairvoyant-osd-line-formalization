import Proofs.Line.Lower.Instance
import Proofs.Basic.Schedule

/-!
# Travel and delay of a schedule, step by step

General facts about a schedule with chronological moves, in any finite metric space:
* `travel S metric s`: the distance the server travels during `[s, s+1)`; the travel of all
  steps is at most the move cost (`sum_travel_le_moveCost`);
* two points the server visits during `[s, s+1)` are at most `travel S metric s` apart
  (`dist_le_travel`);
* a request with a steep delay function that is not visited until one unit after its deadline
  pays delay at least `2n` (`two_mul_le_delay`).
-/

namespace ServiceWithDelay.LowerBound

open scoped NNReal

noncomputable section

variable {N : ℕ}

/-! ## Splitting chronological moves -/

/-- Chronological moves split into those before `T` and those from `T` on. -/
theorem filter_lt_append_filter_le {l : List (Move N)}
    (h : l.Pairwise fun earlier later => earlier.time ≤ later.time) (T : Time) :
    l.filter (fun mv => mv.time < T) ++ l.filter (fun mv => T ≤ mv.time) = l := by
  have := filter_split h T (p := fun _ => true) (q := fun mv => mv.time < T)
    (r := fun mv => T ≤ mv.time) (by simp) (by simp)
  rw [List.filter_true] at this
  exact this.symm

/-! ## Travel per step -/

/-- The moves at times in `[s, s+1)`. -/
def stepMoves (S : Schedule N) (s : ℕ) : List (Move N) :=
  S.moves.filter fun mv => (s : Time) ≤ mv.time ∧ mv.time < s + 1

/-- The points the server goes through during `[s, s+1)`, in order: its position at time `s` and
the targets of its moves in `[s, s+1)`. -/
def travelPath (S : Schedule N) (s : ℕ) : List (Fin N) :=
  S.positionBefore s :: (stepMoves S s).map Move.target

/-- The distance the server travels during `[s, s+1)`. -/
def travel (S : Schedule N) (metric : FiniteMetric N) (s : ℕ) : ℝ≥0 :=
  metric.pathLength (travelPath S s)

/-- The moves before time `T`. -/
private def movesBefore (S : Schedule N) (T : Time) : List (Move N) :=
  S.moves.filter fun mv => mv.time < T

/-- The moves before `s + 1` are those before `s` followed by those in `[s, s+1)`. -/
private theorem movesBefore_succ {S : Schedule N}
    (h : S.moves.Pairwise fun earlier later => earlier.time ≤ later.time) (s : ℕ) :
    movesBefore S ((s + 1 : ℕ) : Time) = movesBefore S s ++ stepMoves S s := by
  have hsplit := filter_lt_append_filter_le
    (l := S.moves.filter fun mv => mv.time < ((s + 1 : ℕ) : Time)) (h.filter _) (s : Time)
  unfold movesBefore
  rw [← hsplit]
  unfold stepMoves
  rw [List.filter_filter, List.filter_filter]
  congr 2 <;> funext mv <;> simp
  exact fun h => h.trans (lt_add_one _)

/-- The server's travel up to time `M` bounds the travel in the steps `0, …, M-1`. -/
private theorem sum_travel_le_pathLength {S : Schedule N} (metric : FiniteMetric N)
    (h : S.moves.Pairwise fun earlier later => earlier.time ≤ later.time) (M : ℕ) :
    ∑ s ∈ Finset.range M, travel S metric s ≤
      metric.pathLength (S.start :: (movesBefore S M).map Move.target) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, movesBefore_succ h, List.map_append, metric.pathLength_cons_append]
    exact add_le_add ih le_rfl

/-- **The distance travelled, step by step**: `∑_{s < M} travel S s ≤ moveCost`. -/
theorem sum_travel_le_moveCost {S : Schedule N} (input : Instance N)
    (h : S.moves.Pairwise fun earlier later => earlier.time ≤ later.time) (M : ℕ) :
    ∑ s ∈ Finset.range M, travel S input.metric s ≤ S.moveCost input := by
  refine (sum_travel_le_pathLength input.metric h M).trans ?_
  unfold Schedule.moveCost
  conv_rhs => rw [← filter_lt_append_filter_le h (M : Time)]
  rw [List.map_append, input.metric.pathLength_cons_append]
  exact le_add_of_nonneg_right zero_le

/-! ## Visited points lie on the travel path -/

/-- The points visited at a time `τ ∈ [s, s+1)` are points of `travelPath S s`. -/
theorem mem_travelPath_of_visits {S : Schedule N}
    (h : S.moves.Pairwise fun earlier later => earlier.time ≤ later.time) {s : ℕ} {τ : Time}
    (hsτ : (s : Time) ≤ τ) (hτs : τ < s + 1) {y : Fin N} (hy : S.Visits τ y) :
    y ∈ travelPath S s := by
  rw [Schedule.visits_iff_mem_stopsAt] at hy
  unfold Schedule.stopsAt at hy
  rcases List.mem_cons.mp hy with rfl | hy
  · -- the position before `τ`: the last target before `s`, or of a move in `[s, τ)`
    rw [Schedule.positionBefore_eq h hsτ]
    rcases List.mem_cons.mp List.getLastD_mem_cons with he | he
    · rw [he]; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.map_subset _ (fun mv hmv => ?_) he)
      simp only [stepMoves, List.mem_filter, decide_eq_true_eq] at hmv ⊢
      exact ⟨hmv.1, hmv.2.1, hmv.2.2.trans hτs⟩
  · -- the targets of the moves at time `τ`
    obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hy
    simp only [List.mem_filter, decide_eq_true_eq] at hmv
    refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨mv, List.mem_filter.mpr ⟨hmv.1, ?_⟩, rfl⟩)
    simpa [hmv.2] using ⟨hsτ, hτs⟩

/-- **Two points visited during `[s, s+1)` are at most `travel S metric s` apart.** -/
theorem dist_le_travel {S : Schedule N} (metric : FiniteMetric N)
    (h : S.moves.Pairwise fun earlier later => earlier.time ≤ later.time) {s : ℕ}
    {τ τ' : Time} (hτ : (s : Time) ≤ τ ∧ τ < s + 1) (hτ' : (s : Time) ≤ τ' ∧ τ' < s + 1)
    {a b : Fin N} (ha : S.Visits τ a) (hb : S.Visits τ' b) : metric.dist a b ≤ travel S metric s :=
  metric.dist_le_pathLength (mem_travelPath_of_visits h hτ.1 hτ.2 ha)
    (mem_travelPath_of_visits h hτ'.1 hτ'.2 hb)

/-! ## The delay of an unvisited request -/

/-- A request with a steep delay function whose deadline is `σ` after its arrival, and which the
server does not visit before `σ + 1` after its arrival, pays delay at least `2n`. -/
theorem two_mul_le_delay {S : Schedule N} {r : Request N} {n : ℕ} {σ : Time}
    (hdelay : r.delay = steepDelay n σ) (served : ∃ τ, r.arrival ≤ τ ∧ S.Visits τ r.position)
    (unvisited : ∀ τ, r.arrival ≤ τ → τ < r.arrival + σ + 1 → ¬ S.Visits τ r.position) :
    2 * (n : ℝ≥0) ≤ r.delay (S.serviceTime r - r.arrival) := by
  have hst := S.le_serviceTime served unvisited
  have h1 : 1 ≤ S.serviceTime r - r.arrival - σ := by
    rw [tsub_tsub]; exact le_tsub_of_add_le_left hst
  rw [hdelay, steepDelay]
  exact le_mul_of_one_le_right zero_le h1

end

end ServiceWithDelay.LowerBound
