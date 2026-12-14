import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.NNReal.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# Independent biased coins

The coins of the random instance: one independent coin per class request, showing *urgent*
(`true`) with probability `p`. The random instance has finitely many
coins, so an outcome is a function `ω : ι → Bool` on a finite type, its probability is the product
`weight p ω`, and expectations are finite sums `∑ ω, weight p ω * f ω`.

The one fact about independence the lower bound needs is `sum_weight_mul_ite_of_indep`: if a
quantity does not depend on coin `q`, then its expectation restricted to `q` showing urgent is `p`
times its expectation (the principle of deferred decisions).
-/

namespace ServiceWithDelay.LowerBound

open scoped NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability of one coin showing `b`, if it shows `true` with probability `p`. -/
def coinWeight (p : ℝ≥0) (b : Bool) : ℝ≥0 := if b then p else 1 - p

/-- The probability of the outcome `ω` of independent coins, each `true` with probability `p`. -/
def weight (p : ℝ≥0) (ω : ι → Bool) : ℝ≥0 := ∏ q, coinWeight p (ω q)

@[simp] theorem coinWeight_true (p : ℝ≥0) : coinWeight p true = p := rfl

@[simp] theorem coinWeight_false (p : ℝ≥0) : coinWeight p false = 1 - p := rfl

/-- The probabilities of all outcomes sum to `1`. -/
theorem sum_weight {p : ℝ≥0} (hp : p ≤ 1) : ∑ ω : ι → Bool, weight p ω = 1 := by
  simp [weight, ← Fintype.prod_sum, add_tsub_cancel_of_le hp]

/-- **Deferred decisions.** If `f` does not depend on coin `q`, then the expectation of `f` on
the outcomes where `q` shows `true` is `p` times the expectation of `f`. -/
theorem sum_weight_mul_ite_of_indep {p : ℝ≥0} (hp : p ≤ 1) (q : ι) (f : (ι → Bool) → ℝ≥0)
    (indep : ∀ ω b, f (Function.update ω q b) = f ω) :
    ∑ ω, weight p ω * (if ω q then f ω else 0) = p * ∑ ω, weight p ω * f ω := by
  -- split an outcome into coin `q` and the other coins
  let e := (Equiv.piSplitAt q fun _ => Bool).symm
  have he : ∀ b ω', e (b, ω') q = b := fun b ω' => by simp [e, Equiv.piSplitAt_symm_apply]
  -- `f` only sees the other coins
  have hf : ∀ b ω', f (e (b, ω')) = f (e (false, ω')) := by
    intro b ω'
    have : e (b, ω') = Function.update (e (false, ω')) q b := by
      funext j
      by_cases hj : j = q
      · subst hj; simp [e, Equiv.piSplitAt_symm_apply]
      · simp [e, Equiv.piSplitAt_symm_apply, hj]
    rw [this, indep]
  -- the weight is the weight of coin `q` times the weight of the other coins
  have hw : ∀ b ω', weight p (e (b, ω')) =
      coinWeight p b * ∏ j : {j // j ≠ q}, coinWeight p (ω' j) := by
    intro b ω'
    rw [weight, Fintype.prod_eq_mul_prod_subtype_ne _ q, he]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by simp [e, Equiv.piSplitAt_symm_apply, j.2]
  rw [← e.sum_comp, ← e.sum_comp (fun ω => weight p ω * f ω), Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  simp only [Fintype.sum_bool, hw, he, hf, coinWeight_true, coinWeight_false, ite_true,
    Bool.false_eq_true, ite_false, mul_zero, add_zero]
  rw [← add_mul, ← add_mul, add_tsub_cancel_of_le hp, one_mul]
  ring

/-- The probability that coin `q` shows `true`, weighted by a constant. -/
theorem sum_weight_mul_ite {p : ℝ≥0} (hp : p ≤ 1) (q : ι) (x : ℝ≥0) :
    ∑ ω : ι → Bool, weight p ω * (if ω q then x else 0) = p * x := by
  rw [sum_weight_mul_ite_of_indep hp q (fun _ => x) (fun _ _ => rfl), ← Finset.sum_mul,
    sum_weight hp, one_mul]

end ServiceWithDelay.LowerBound
