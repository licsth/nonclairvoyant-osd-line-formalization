import Proofs.Line.Lower.AlgCost
import Proofs.Line.Lower.OptCost
import Proofs.Basic.Yao

/-!
# The lower bound on the uniform lines

**Theorem**: every randomized nonclairvoyant algorithm for the uniform lines has competitive
ratio `Ω(log n / log log n)` (`isBigO_ratio`).

The random instance with `m` phases lives on the uniform line with the `n + 1` points `0, …, n`.
Every deterministic nonclairvoyant algorithm pays at least `mcn/8` on it in expectation
(`alg_cost_ge`), and the optimum at most `4mn` (`opt_cost_le`). So Yao's principle
(`ServiceWithDelay.yao`) gives `mcn/8 ≤ ratio (n + 1) · 4mn + α (n + 1)` for the additive
constant `α`; letting `m` grow gives `ratio (n + 1) ≥ c/32`, and `c ≥ log n / (4 log log n)`
gives the asymptotic bound.
-/

namespace ServiceWithDelay.LowerBound

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal

noncomputable section

/-! ## Yao's principle on the uniform lines -/

variable {n : ℕ}

/-- Yao's principle on the random instance with `m` phases:
`mcn/8 ≤ E[ALG] ≤ ratio (n + 1) · 4mn + α (n + 1)`. -/
theorem yao_uniformLine (hn : 4 ≤ n) (m : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {algorithm : RandomizedAlgorithm uniformLines Ω} (nonclairvoyant : algorithm.Nonclairvoyant)
    {ratio : ℕ → ℝ≥0} {additive : ℕ → Cost}
    (competitive : ∀ (N : ℕ) (input : Instance N), input.metric ∈ uniformLines N →
      ∀ comparator : Schedule N, comparator.Feasible input →
        algorithm.expectedCost input ≤ ↑(ratio N * comparator.cost input + additive N)) :
    (m * classes n * n : ℝ≥0) / 8 ≤ ratio (n + 1) * (4 * m * n) + additive (n + 1) := by
  have hn0 : 0 < n := by omega
  have hp := urgentProb_le_one n
  let input := fun ω : ClassRequest n m → Bool => randomInstance n m hn0 ω
  have lower : ∀ b, (m * classes n * n : ℝ≥0) / 8 ≤ ∑ ω, weight (urgentProb n) ω *
      (algorithm.run b (input ω)).cost (input ω) := fun b =>
    alg_cost_ge hn m (nonclairvoyant b)
  have h := yao (n := n + 1) (X := ClassRequest n m → Bool) competitive (weight (urgentProb n))
    input (fun _ => Set.mem_singleton _) (fun ω => (comparator n m ω).cost (input ω))
    (fun ω => ⟨comparator n m ω, comparator_feasible hn0 ω, le_rfl⟩)
    ((m * classes n * n : ℝ≥0) / 8) lower
  rw [sum_weight hp, one_mul] at h
  have hE := opt_cost_le (m := m) hn
  rw [expectation] at hE
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hE zero_le) _)

/-- **`ratio (n + 1) ≥ c/32`**, where `c` is the number of classes on the line `{0, …, n}`:
letting the number `m` of phases grow defeats the additive constant. -/
theorem classes_div_le_ratio_uniformLine (hn : 4 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {algorithm : RandomizedAlgorithm uniformLines Ω} (nonclairvoyant : algorithm.Nonclairvoyant)
    {ratio : ℕ → ℝ≥0} (competitive : algorithm.Competitive ratio) :
    (classes n : ℝ) / 32 ≤ ratio (n + 1) := by
  obtain ⟨additive, hadditive⟩ := competitive
  have h : ∀ m : ℕ, (m : ℝ) * classes n * n / 8 ≤
      ratio (n + 1) * (4 * m * n) + additive (n + 1) := by
    intro m
    exact_mod_cast yao_uniformLine hn m nonclairvoyant hadditive
  by_contra hlt
  push Not at hlt
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  set d := (classes n : ℝ) / 8 - 4 * ratio (n + 1) with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((additive (n + 1) : ℝ) / (d * n))
  have hmn := h m
  rw [div_lt_iff₀ (by positivity)] at hm
  have : (m : ℝ) * (d * n) = m * classes n * n / 8 - ratio (n + 1) * (4 * m * n) := by
    rw [hd]; ring
  linarith

/-- If `ratio n ≥ c/32` for the number `c` of classes on the line `{0, …, n - 1}` and all large `n`,
then `log n / log log n = O(ratio n)`. -/
theorem isBigO_of_classes_pred_le {ratio : ℕ → ℝ≥0}
    (h : ∀ᶠ n in atTop, (classes (n - 1) : ℝ) / 32 ≤ ratio n) :
    (fun n : ℕ => Real.log n / Real.log (Real.log n)) =O[atTop] fun n : ℕ => (ratio n : ℝ) := by
  refine IsBigO.of_bound 256 ?_
  filter_upwards [h, eventually_ge_atTop 17] with n hratio hn
  have hc := log_div_le_classes (n := n - 1) (by omega)
  set k := n - 1 with hk_def
  have hkn : (k : ℝ) + 1 = n := by
    rw [hk_def, Nat.cast_sub (by omega)]; push_cast; ring
  have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast (by omega : 16 ≤ k)
  have hkpos : (0 : ℝ) < k := by linarith
  -- `log k > 1`, since `k ≥ 16 > e`
  have hLk : 1 < Real.log k :=
    (Real.lt_log_iff_exp_lt hkpos).mpr (by have := Real.exp_one_lt_d9; linarith)
  have hLn : Real.log k ≤ Real.log n := Real.log_le_log hkpos (by linarith)
  have hLLk : 0 < Real.log (Real.log k) := Real.log_pos hLk
  have hLL : Real.log (Real.log k) ≤ Real.log (Real.log n) :=
    Real.log_le_log (by linarith) hLn
  -- `log n ≤ 2 log k`, since `n ≤ k²`
  have h2 : Real.log n ≤ 2 * Real.log k := by
    rw [show 2 * Real.log k = Real.log ((k : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hpos : 0 ≤ Real.log n / Real.log (Real.log n) :=
    div_nonneg (by linarith) (by linarith)
  rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  calc Real.log n / Real.log (Real.log n)
      ≤ 2 * Real.log k / Real.log (Real.log k) := by
        rw [div_le_div_iff₀ (by linarith) hLLk]
        nlinarith
    _ = 8 * (Real.log k / (4 * Real.log (Real.log k))) := by field_simp; ring
    _ ≤ 8 * classes k := by gcongr
    _ ≤ 256 * ratio n := by linarith

/-- **The lower bound**: every randomized nonclairvoyant algorithm for the uniform lines has ratio
`Ω(log n / log log n)` in the number `n` of points. -/
theorem isBigO_ratio {Ω : Type*} [MeasurableSpace Ω]
    {algorithm : RandomizedAlgorithm uniformLines Ω} (nonclairvoyant : algorithm.Nonclairvoyant)
    {ratio : ℕ → ℝ≥0} (competitive : algorithm.Competitive ratio) :
    (fun n : ℕ => Real.log n / Real.log (Real.log n)) =O[atTop] fun n : ℕ => (ratio n : ℝ) :=
  isBigO_of_classes_pred_le <| eventually_atTop.mpr ⟨5, fun N hN => by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    simpa using classes_div_le_ratio_uniformLine (by omega) nonclairvoyant competitive⟩

end

end ServiceWithDelay.LowerBound
