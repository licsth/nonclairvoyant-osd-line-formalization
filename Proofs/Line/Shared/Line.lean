import Proofs.Line.Shared.PathLength
import Proofs.Basic.Schedule

/-!
# The uniform line

Facts about instances on the uniform line (`input.metric = uniformLine n`), the setting of both
bounds of `Proofs/Line/`: a point is the real number `coord x`, and a schedule travels the length
of the path through the reals of its stops.
-/

namespace ServiceWithDelay.Line

open scoped NNReal

noncomputable section

variable {n : ℕ}

/-- A point of the uniform line, as a real number. -/
abbrev coord (x : Fin n) : ℝ := ((x : ℕ) : ℝ)

theorem pathLength_uniformLine (l : List (Fin n)) :
    (uniformLine n).pathLength l = pathLength (l.map coord) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      simp only [FiniteMetric.pathLength, List.map_cons, pathLength] at ih ⊢
      rw [ih]; rfl

/-- On the uniform line, a schedule travels the length of the path through the reals of its
stops. -/
theorem moveCost_eq (S : Schedule n) {input : Instance n} (hline : input.metric = uniformLine n) :
    S.moveCost input = pathLength ((S.start :: S.moves.map Move.target).map coord) := by
  rw [Schedule.moveCost, hline, pathLength_uniformLine]

theorem dist_uniformLine (x y : Fin n) : (uniformLine n).dist x y = nndist (coord x) (coord y) :=
  rfl

/-- Every point lies on the line `{0, …, n - 1}`. -/
theorem val_le (x : Fin n) : (x : ℕ) ≤ n - 1 := by have := x.isLt; omega

/-- The natural `k ≤ n - 1` as a point; any point `p` witnesses `n > 0`. -/
def ofNat (p : Fin n) (k : ℕ) : Fin n := ⟨min k (n - 1), by have := p.isLt; omega⟩

theorem ofNat_val (p : Fin n) {k : ℕ} (hk : k ≤ n - 1) : (ofNat p k : ℕ) = k := by
  simp [ofNat, hk]

/-- The delay cost is monotone in the service times, request by request. -/
theorem sum_delay_le {α : Type*} (l : List α) (delay : α → Time → Cost) (arrival : α → Time)
    (s s' : α → Time) (mono : ∀ a ∈ l, Monotone (delay a)) (h : ∀ a ∈ l, s a ≤ s' a) :
    (l.map fun a => delay a (s a - arrival a)).sum ≤
      (l.map fun a => delay a (s' a - arrival a)).sum :=
  List.sum_le_sum fun a ha => mono a ha (tsub_le_tsub_right (h a ha) _)

end

end ServiceWithDelay.Line
