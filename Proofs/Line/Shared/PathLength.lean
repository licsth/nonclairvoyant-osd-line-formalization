import Model.Algorithms
import Proofs.Basic.List

/-!
# Path lengths and list sums

The length `pathLength` of a path through reals (the distance travelled on the uniform line), and
facts about it and about sums over lists.
-/

namespace ServiceWithDelay

theorem sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (f : α → List β)
    (g : β → M) : ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  simp [List.flatMap, List.map_flatten, List.sum_flatten, Function.comp_def]

namespace Line

open scoped NNReal

/-- The length of the path through the given reals, in order. -/
def pathLength : List ℝ → ℝ≥0
  | x :: y :: rest => nndist x y + pathLength (y :: rest)
  | _ => 0

theorem pathLength_cons_cons (x y : ℝ) (rest : List ℝ) :
    pathLength (x :: y :: rest) = nndist x y + pathLength (y :: rest) := rfl

theorem pathLength_singleton (x : ℝ) : pathLength [x] = 0 := rfl

theorem coe_pathLength_cons_cons (x y : ℝ) (rest : List ℝ) :
    (pathLength (x :: y :: rest) : ℝ) = |x - y| + pathLength (y :: rest) := by
  simp [pathLength, Real.dist_eq]

/-- A path through `l₁` and then `l₂` is a path through `l₁` followed by a path from the end of
`l₁` through `l₂`. -/
theorem pathLength_cons_append (x : ℝ) (l₁ l₂ : List ℝ) :
    pathLength (x :: (l₁ ++ l₂)) = pathLength (x :: l₁) + pathLength (l₁.getLastD x :: l₂) := by
  induction l₁ generalizing x with
  | nil => simp [pathLength_singleton]
  | cons y l ih =>
    rw [List.cons_append, pathLength_cons_cons, ih, pathLength_cons_cons, add_assoc,
      List.getLastD_cons]

theorem coe_pathLength_cons_append (x : ℝ) (l₁ l₂ : List ℝ) :
    (pathLength (x :: (l₁ ++ l₂)) : ℝ) =
      pathLength (x :: l₁) + pathLength (l₁.getLastD x :: l₂) := by
  rw [pathLength_cons_append, NNReal.coe_add]

end Line

end ServiceWithDelay
