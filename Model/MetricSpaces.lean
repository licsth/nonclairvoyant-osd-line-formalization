import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Online service with delay: metric spaces

Finite metric spaces on the `n` points `0, 1, …, n - 1`, the uniform line, and classes of metric
spaces: the uniform lines.
-/

namespace ServiceWithDelay

open scoped NNReal

noncomputable section

variable {n : ℕ}

/-- A metric on the `n` points `0, 1, …, n - 1`. -/
structure FiniteMetric (n : ℕ) where
  dist : Fin n → Fin n → ℝ≥0
  dist_self : ∀ x, dist x x = 0
  eq_of_dist_eq_zero : ∀ x y, dist x y = 0 → x = y
  dist_comm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- The length of the path through the given points, in order. -/
def FiniteMetric.pathLength (metric : FiniteMetric n) : List (Fin n) → ℝ≥0
  | x :: y :: rest => metric.dist x y + metric.pathLength (y :: rest)
  | _ => 0

/-- The uniform line on `n` points: the points `0, 1, …, n - 1` of the real line, at distance
`dist i j = |i - j|`. -/
def uniformLine (n : ℕ) : FiniteMetric n where
  dist i j := nndist ((i : ℕ) : ℝ) ((j : ℕ) : ℝ)
  dist_self _ := nndist_self _
  eq_of_dist_eq_zero _ _ h := Fin.ext (Nat.cast_injective (nndist_eq_zero.mp h))
  dist_comm _ _ := nndist_comm _ _
  dist_triangle _ _ _ := nndist_triangle _ _ _

/-- A class of metric spaces, such as the uniform lines: for every number `n` of points, the
metrics on `n` points that belong to the class. -/
abbrev MetricClass := (n : ℕ) → Set (FiniteMetric n)

/-- The uniform lines, with any number of points. -/
def uniformLines : MetricClass := fun n => {uniformLine n}

end

end ServiceWithDelay
