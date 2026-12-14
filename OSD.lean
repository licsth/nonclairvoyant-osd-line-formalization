import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Model.Algorithms
import Algorithms.ReluctantSweeper
import Proofs.Line.Upper.UniformLine
import Proofs.Line.Lower.UniformLine

/-!
# Online service with delay: the main theorems

Competitive ratios for online service with delay on classes of finite metric spaces, as functions of the number `n` of points. Definitions are in `Model/`, algorithms in `Algorithms/`.
-/

namespace ServiceWithDelay

open Filter Asymptotics Real

/-! ## Nonclairvoyant OSD on uniform lines

On the uniform line with `n` points, the (deterministic and randomized) competitive ratio of nonclairvoyant algorithms is `Θ(log n / log log n)`.
-/

/-- **Upper bound for nonclairvoyant OSD on uniform lines.**
There is a deterministic, online, nonclairvoyant, `O(log n / log log n)`-competitive algorithm for uniform lines with n points: ReluctantSweeper. -/
theorem nonclairvoyant_line_upper_bound :
    ∃ (algorithm : Algorithm uniformLines) (ratio : ℕ → NNReal),
      algorithm.Online ∧ algorithm.Nonclairvoyant ∧ algorithm.Competitive ratio ∧
      ((ratio ·) : ℕ → ℝ) =O[atTop] fun n : ℕ => log n / log (log n) :=
  ⟨ReluctantSweeper.algorithm, ReluctantSweeper.ratio, ReluctantSweeper.online,
    ReluctantSweeper.nonclairvoyant, ReluctantSweeper.competitive, ReluctantSweeper.ratio_isBigO⟩

/-- **Lower bound for nonclairvoyant OSD on uniform lines.**
Every randomized, nonclairvoyant algorithm for uniform lines with n points has competitive ratio `Ω(log n / log log n)`. -/
theorem nonclairvoyant_line_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (algorithm : RandomizedAlgorithm uniformLines Ω)
    (nonclairvoyant : algorithm.Nonclairvoyant) {ratio : ℕ → NNReal}
    (competitive : algorithm.Competitive ratio) :
    (fun n : ℕ => log n / log (log n)) =O[atTop] ((ratio ·) : ℕ → ℝ) :=
  LowerBound.isBigO_ratio nonclairvoyant competitive

end ServiceWithDelay
