import Model.Algorithms
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Yao's principle

The step shared by the lower bounds: a randomized algorithm against a finite family of
instances `input x`, each with weight `p x`. If every deterministic algorithm the random bits
can produce pays at least `L` in weighted total, and instance `x` has a feasible schedule
costing at most `opt x`, then competitiveness with ratio `ratio n` and additive constant
`additive n` forces

  `L ≤ ratio n · Σ_x p x · opt x + (Σ_x p x) · additive n`.

With probability weights (`Σ_x p x = 1`) this is the usual form `E[ALG] ≤ ratio · E[OPT] + α`;
the weights need not be normalized, so a uniform distribution can be given by `p = 1`.
-/

namespace ServiceWithDelay

open MeasureTheory
open scoped NNReal ENNReal

variable {spaces : MetricClass} {Ω : Type*} [MeasurableSpace Ω]

/-- **Yao's principle** for a finite weighted family of instances on `n` points. -/
theorem yao {algorithm : RandomizedAlgorithm spaces Ω} {ratio : ℕ → ℝ≥0} {additive : ℕ → Cost}
    (competitive : ∀ (n : ℕ) (input : Instance n), input.metric ∈ spaces n →
      ∀ comparator : Schedule n, comparator.Feasible input →
        algorithm.expectedCost input ≤ ↑(ratio n * comparator.cost input + additive n))
    {n : ℕ} {X : Type*} [Fintype X] (p : X → ℝ≥0) (input : X → Instance n)
    (mem : ∀ x, (input x).metric ∈ spaces n) (opt : X → ℝ≥0)
    (hopt : ∀ x, ∃ comparator : Schedule n, comparator.Feasible (input x) ∧
      comparator.cost (input x) ≤ opt x)
    (L : ℝ≥0) (lower : ∀ ω, L ≤ ∑ x, p x * (algorithm.run ω (input x)).cost (input x)) :
    L ≤ ratio n * ∑ x, p x * opt x + (∑ x, p x) * additive n := by
  have := algorithm.isProbability
  have hmeas : ∀ x, Measurable fun ω => ((algorithm.run ω (input x)).cost (input x) : ℝ≥0∞) :=
    fun x => measurable_coe_nnreal_ennreal.comp (algorithm.measurable _ (mem x))
  rw [← ENNReal.coe_le_coe]
  set E := ∑ x, (p x : ℝ≥0∞) * algorithm.expectedCost (input x)
  -- the weighted expected cost, as the expectation of the weighted cost
  have hswap : E = ∫⁻ ω, ∑ x, (p x : ℝ≥0∞) *
      ((algorithm.run ω (input x)).cost (input x) : ℝ≥0∞) ∂algorithm.bits := by
    rw [lintegral_finsetSum _ fun x _ => (hmeas x).const_mul _]
    exact Finset.sum_congr rfl fun x _ => (lintegral_const_mul _ (hmeas x)).symm
  have hlower : (L : ℝ≥0∞) ≤ E := by
    rw [hswap]
    calc (L : ℝ≥0∞) = ∫⁻ _ω, (L : ℝ≥0∞) ∂algorithm.bits := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono fun ω => by
          refine (ENNReal.coe_le_coe.mpr (lower ω)).trans_eq ?_
          push_cast; rfl
  have hupper : E ≤ ∑ x, (p x : ℝ≥0∞) * ((ratio n * opt x + additive n : ℝ≥0) : ℝ≥0∞) := by
    refine Finset.sum_le_sum fun x _ => ?_
    obtain ⟨comparator, feasible, hcost⟩ := hopt x
    gcongr
    exact (competitive _ _ (mem x) comparator feasible).trans
      (ENNReal.coe_le_coe.mpr (by gcongr))
  refine hlower.trans (hupper.trans_eq ?_)
  push_cast
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

end ServiceWithDelay
