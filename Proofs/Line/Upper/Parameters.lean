import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Algorithms.ReluctantSweeper

/-!
# The parameters of ReluctantSweeper

The scale base satisfies `b ≥ 2`, so the reluctance `γ = 336b` is at least `1`, and the scales
`k < ⌈log_b n⌉` cover all distances below `n`: `n ≤ b^⌈log_b n⌉`.
-/

namespace ServiceWithDelay.ReluctantSweeper

/-- `2 log₂ x ≤ x` for `x ≥ 4`. -/
theorem two_mul_logb_le {x : ℝ} (hx : 4 ≤ x) : 2 * Real.logb 2 x ≤ x := by
  have hlog2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hdiv : Real.log (x / 4) ≤ x / 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by norm_num), h4] at hdiv
  rw [Real.logb, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- The scale base is at least `2`. -/
theorem two_le_scaleBase (n : ℕ) : 2 ≤ scaleBase n := by
  unfold scaleBase
  split_ifs with hn
  · have hx : 4 ≤ Real.logb 2 n := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      norm_num; exact_mod_cast hn
    have hpos : 0 < Real.logb 2 (Real.logb 2 n) :=
      Real.logb_pos (by norm_num) (by linarith)
    rw [le_div_iff₀ hpos]
    linarith [two_mul_logb_le hx]
  · exact le_rfl

theorem one_lt_scaleBase (n : ℕ) : 1 < scaleBase n := by linarith [two_le_scaleBase n]

theorem scaleBase_pos (n : ℕ) : 0 < scaleBase n := by linarith [two_le_scaleBase n]

/-- The reluctance is at least `1`. -/
theorem one_le_reluctance (n : ℕ) : 1 ≤ reluctance n := by
  unfold reluctance; linarith [two_le_scaleBase n]

theorem reluctance_pos (n : ℕ) : 0 < reluctance n := by linarith [one_le_reluctance n]

/-- `b^(k+1) ≥ 2`. -/
theorem two_le_pow_scaleBase (n k : ℕ) : 2 ≤ scaleBase n ^ (k + 1) := by
  calc (2 : ℝ) ≤ scaleBase n := two_le_scaleBase n
    _ = scaleBase n ^ 1 := (pow_one _).symm
    _ ≤ scaleBase n ^ (k + 1) := pow_le_pow_right₀ (one_lt_scaleBase n).le (by omega)

/-- The scales `k < ⌈log_b n⌉` cover all distances below `n`: `n ≤ b^⌈log_b n⌉`. -/
theorem le_pow_scaleCount (n : ℕ) : (n : ℝ) ≤ scaleBase n ^ scaleCount n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using pow_nonneg (scaleBase_pos 0).le _
  have hb := one_lt_scaleBase n
  calc (n : ℝ) = scaleBase n ^ Real.logb (scaleBase n) n :=
        (Real.rpow_logb (by linarith) hb.ne' (by exact_mod_cast hn)).symm
    _ ≤ scaleBase n ^ (scaleCount n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb.le (Nat.le_ceil _)
    _ = scaleBase n ^ scaleCount n := Real.rpow_natCast _ _

end ServiceWithDelay.ReluctantSweeper
