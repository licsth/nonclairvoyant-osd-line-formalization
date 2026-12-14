import Algorithms.ReluctantSweeper
import Proofs.Line.Shared.Line

/-!
# Unit walks

ReluctantSweeper walks between its stops in unit steps (`unitSteps`, `unitPath` of
`Algorithms/ReluctantSweeper.lean`). A unit walk stops at every natural between two of its stops, stays
below any bound of its stops, ends at its last stop, and is as long as the path through its stops.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line
open scoped NNReal

theorem mem_unitSteps {a b x : ℕ} : x ∈ unitSteps a b ↔ (a < x ∧ x ≤ b) ∨ (b ≤ x ∧ x < a) := by
  induction a using unitSteps.induct b with
  | case1 a h ih => rw [unitSteps]; simp only [h, ↓reduceIte, List.mem_cons, ih]; omega
  | case2 a h h' ih => rw [unitSteps]; simp only [h, h', ↓reduceIte, List.mem_cons, ih]; omega
  | case3 a h h' =>
    rw [unitSteps]; simp only [h, h', ↓reduceIte, List.not_mem_nil, false_iff]; omega

theorem getLastD_unitSteps (a b : ℕ) : (unitSteps a b).getLastD a = b := by
  induction a using unitSteps.induct b with
  | case1 a h ih => rw [unitSteps]; simp only [h, ↓reduceIte, List.getLastD_cons, ih]
  | case2 a h h' ih => rw [unitSteps]; simp only [h, h', ↓reduceIte, List.getLastD_cons, ih]
  | case3 a h h' => rw [unitSteps]; simp only [h, h', ↓reduceIte, List.getLastD_nil]; omega

theorem getLastD_unitPath (a : ℕ) (stops : List ℕ) :
    (unitPath a stops).getLastD a = stops.getLastD a := by
  induction stops generalizing a with
  | nil => rfl
  | cons b stops ih =>
    rw [unitPath, getLastD_append, getLastD_unitSteps, ih, List.getLastD_cons]

theorem pathLength_unitSteps (a b : ℕ) :
    pathLength ((a :: unitSteps a b).map (fun k : ℕ => (k : ℝ))) = nndist (a : ℝ) b := by
  induction a using unitSteps.induct b with
  | case1 a h ih =>
    rw [unitSteps]; simp only [h, ↓reduceIte, List.map_cons] at ih ⊢
    rw [pathLength_cons_cons, ih, ← NNReal.coe_inj]
    have hab : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    simp only [NNReal.coe_add, coe_nndist, Real.dist_eq]
    push_cast
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  | case2 a h h' ih =>
    rw [unitSteps]; simp only [h, h', ↓reduceIte, List.map_cons] at ih ⊢
    rw [pathLength_cons_cons, ih, ← NNReal.coe_inj]
    simp only [NNReal.coe_add, coe_nndist, Real.dist_eq]
    have : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hb : (b : ℝ) + 1 ≤ a := by exact_mod_cast h'
    rw [this, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    ring
  | case3 a h h' =>
    rw [unitSteps]; simp only [h, h', ↓reduceIte]
    rw [show b = a by omega]
    simp [pathLength]

/-- A unit walk is as long as the path through its stops. -/
theorem pathLength_unitPath (a : ℕ) (stops : List ℕ) :
    pathLength ((a :: unitPath a stops).map (fun k : ℕ => (k : ℝ))) =
      pathLength ((a :: stops).map (fun k : ℕ => (k : ℝ))) := by
  induction stops generalizing a with
  | nil => rfl
  | cons b stops ih =>
    have h1 := pathLength_unitSteps a b
    simp only [List.map_cons] at h1 ih ⊢
    rw [unitPath, List.map_append, pathLength_cons_append, List.getLastD_map, getLastD_unitSteps,
      h1, ih, pathLength_cons_cons]

theorem le_of_mem_unitPath {B a : ℕ} {stops : List ℕ} (ha : a ≤ B) (hstops : ∀ y ∈ stops, y ≤ B) :
    ∀ x ∈ unitPath a stops, x ≤ B := by
  induction stops generalizing a with
  | nil => simp [unitPath]
  | cons b rest ih =>
    intro x hx
    rw [unitPath, List.mem_append] at hx
    rcases hx with hx | hx
    · have := hstops b List.mem_cons_self
      rw [mem_unitSteps] at hx; omega
    · exact ih (hstops b List.mem_cons_self) (fun y hy => hstops y (List.mem_cons_of_mem _ hy)) x hx

/-- The unit walk through `a :: stops` stops at every natural between two of its stops. -/
theorem mem_unitPath_of_between (a : ℕ) (stops : List ℕ) {x y z : ℕ} (hy : y ∈ a :: stops)
    (hz : z ∈ a :: stops) (hyx : y ≤ x) (hxz : x ≤ z) : x ∈ a :: unitPath a stops := by
  induction stops generalizing a y z with
  | nil =>
    simp only [List.mem_singleton] at hy hz
    simp only [unitPath, List.mem_cons, List.not_mem_nil, or_false]
    omega
  | cons b rest ih =>
    -- The first unit walk passes everything between `a` and `b`; the rest is the walk from `b`.
    have hwalk : ∀ w, (a ≤ w ∧ w ≤ b) ∨ (b ≤ w ∧ w ≤ a) → w ∈ a :: unitPath a (b :: rest) := by
      intro w hw
      by_cases haw : w = a
      · exact haw ▸ List.mem_cons_self
      · rw [unitPath]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_unitSteps.2 (by omega)))
    have hsub : ∀ w ∈ b :: unitPath b rest, w ∈ a :: unitPath a (b :: rest) := by
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hwalk w (by omega)
      · rw [unitPath]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hw)
    rcases List.mem_cons.1 hy with rfl | hy' <;> rcases List.mem_cons.1 hz with rfl | hz'
    · exact hwalk x (by omega)
    · by_cases hxb : x ≤ b
      · exact hwalk x (by omega)
      · exact hsub x (ih b List.mem_cons_self hz' (by omega) hxz)
    · by_cases hbx : b ≤ x
      · exact hwalk x (by omega)
      · exact hsub x (ih b hy' List.mem_cons_self hyx (by omega))
    · exact hsub x (ih b hy' hz' hyx hxz)

end ServiceWithDelay.ReluctantSweeper
