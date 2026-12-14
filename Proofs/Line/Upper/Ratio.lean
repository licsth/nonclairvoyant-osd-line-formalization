import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Proofs.Line.Upper.Parameters

/-!
# The ratio `6 (4γ + 12 ⌈log_b n⌉ + 1)` is `O(log n / log log n)`

ReluctantSweeper costs at most `2 (4γ + 12K + 1) M_end` with `K = ⌈log_b n⌉`, and `M_end ≤ 3 OPT`,
so its ratio is `6 (4γ + 12K + 1)`. With `γ = 336b` this is `O(b + log n / log b)`, and the choice
`b = log₂ n / log₂ log₂ n` makes it `O(log n / log log n)`.

In natural logarithms, write `ℓ = log n`, `y = log ℓ` and `f = ℓ / y`. For `n ≥ 16`,
`b = ℓ / (y - log log 2) ≤ f` and `log b ≥ y/4`, so `K ≤ log n / log b + 1 ≤ 5 f`.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Filter Asymptotics
open scoped NNReal

/-- The competitive ratio `6 (4γ + 12 ⌈log_b n⌉ + 1)` of ReluctantSweeper. -/
noncomputable def ratio (n : ℕ) : ℝ≥0 :=
  (6 * (4 * reluctance n + 12 * scaleCount n + 1)).toNNReal

theorem ratio_eq (n : ℕ) : (ratio n : ℝ) = 6 * (4 * reluctance n + 12 * scaleCount n + 1) :=
  Real.coe_toNNReal _ (by have := reluctance_pos n; positivity)

/-- `log y ≤ y / 2` for `y > 0`. -/
private lemma log_le_half {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / 2 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < y / 2)
  rw [Real.log_div hy.ne' two_ne_zero] at h
  linarith [Real.log_two_lt_d9]

/-- The scale base and the number of scales for `n ≥ 16`, in natural logarithms:
`b ≤ log n / log log n` and `⌈log_b n⌉ ≤ 5 log n / log log n`, and `log n / log log n ≥ 1`. -/
private lemma parameters_le {n : ℕ} (hn : 16 ≤ n) :
    scaleBase n ≤ Real.log n / Real.log (Real.log n) ∧
      (scaleCount n : ℝ) ≤ 5 * (Real.log n / Real.log (Real.log n)) ∧
      1 ≤ Real.log n / Real.log (Real.log n) := by
  set ℓ := Real.log n
  set y := Real.log ℓ
  set c := Real.log 2
  have hc : 0.6931471803 < c := Real.log_two_gt_d9
  have hc1 : c < 1 := by linarith [Real.log_two_lt_d9]
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  -- `ℓ ≥ 4 log 2 > e`, so `y ≥ 1`
  have hℓ : 4 * c ≤ ℓ := by
    have : Real.log 16 = 4 * c := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num [c]
    rw [← this]; exact Real.log_le_log (by norm_num) hn'
  have hy : 1 ≤ y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  -- `log log 2 ∈ [-1/2, 0)`
  have hlc : Real.log c < 0 := Real.log_neg (by linarith) hc1
  have hlc' : -1 / 2 ≤ Real.log c := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < c)
    have : c⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  -- `b = ℓ / (y - log c)`
  have hb : scaleBase n = ℓ / (y - Real.log c) := by
    unfold scaleBase
    rw [ite_cond_eq_true _ _ (eq_true hn), Real.logb, Real.logb, Real.log_div (by linarith) (by linarith)]
    field_simp
    rfl
  have hyℓ : y ≤ ℓ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hf : 1 ≤ ℓ / y := by rw [le_div_iff₀ (by linarith)]; linarith
  have hb1 : scaleBase n ≤ ℓ / y := by
    rw [hb]; exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  -- `log b ≥ y/4`
  have hlogb : y / 4 ≤ Real.log (scaleBase n) := by
    rw [hb, Real.log_div (by linarith) (by linarith)]
    have := log_le_half (show 0 < y - Real.log c by linarith)
    linarith
  -- `K ≤ log_b n + 1 ≤ 4 ℓ / y + 1`
  have hK : (scaleCount n : ℝ) ≤ 5 * (ℓ / y) := by
    have h1 : (scaleCount n : ℝ) < Real.logb (scaleBase n) n + 1 :=
      Nat.ceil_lt_add_one (Real.logb_nonneg (one_lt_scaleBase n) (by linarith))
    have h2 : Real.logb (scaleBase n) n ≤ 4 * (ℓ / y) := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      have : ℓ = (ℓ / y) * y := by field_simp
      nlinarith
    linarith
  exact ⟨hb1, hK, hf⟩

/-- The ratio `6 (4γ + 12K + 1)` is `O(log n / log log n)`. -/
theorem ratio_isBigO :
    (fun n : ℕ => (ratio n : ℝ)) =O[atTop] fun n : ℕ => Real.log n / Real.log (Real.log n) := by
  refine IsBigO.of_bound 8430 ?_
  filter_upwards [eventually_ge_atTop 16] with n hn
  obtain ⟨hb, hK, hf⟩ := parameters_le hn
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.norm_of_nonneg (by linarith), ratio_eq]
  unfold reluctance
  linarith

end ServiceWithDelay.ReluctantSweeper
