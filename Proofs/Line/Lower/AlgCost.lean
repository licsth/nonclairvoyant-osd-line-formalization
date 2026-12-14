import Proofs.Line.Lower.Early
import Proofs.Line.Lower.Late

/-!
# The algorithm's cost

**`E[ALG] = Ω(cn)`** (`alg_cost_ge`): on the random instance with `m` phases, every deterministic
nonclairvoyant algorithm pays at least `mcn/8` in expectation over the coins.

Write `R` for the reaches of all steps plus the delay of the urgent class requests. By Lemma
reach, `ALG ≥ R`. By Lemma early, `R ≥ g(early)/2`; by Lemma late, `E[R] ≥ E[g(L)]`. So
`E[R] ≥ (E[g(early)] + E[g(L)])/4`, a quarter of the total arrival gap of all class requests,
which is at least `n/2` per class and phase.
-/

namespace ServiceWithDelay.LowerBound

open scoped NNReal

noncomputable section

variable {n m : ℕ}

/-- The class requests of each class and phase have total arrival gap at least `n/2`, so all of
them together have total arrival gap at least `mcn/2`. -/
theorem le_two_mul_sum_gap (hn : 4 ≤ n) :
    (m * classes n * n : ℝ≥0) ≤ 2 * ∑ q : ClassRequest n m, (q.gap : ℝ≥0) := by
  rw [← ClassRequest.equivSigma.symm.sum_comp, Fintype.sum_sigma]
  simp only [Fintype.sum_sigma]
  have hW := le_two_mul_totalGap hn
  rw [Finset.sum_range] at hW
  calc (m * classes n * n : ℝ≥0) = ∑ _k : Fin m, ((classes n * n : ℕ) : ℝ≥0) := by
        simp [mul_assoc]
    _ ≤ ∑ _k : Fin m, 2 * ∑ j : Fin (classes n),
          ((gap (classes n) j * count (classes n) n j : ℕ) : ℝ≥0) := by
        gcongr with k
        exact_mod_cast hW
    _ = _ := by
        rw [Finset.mul_sum (s := Finset.univ (α := Fin m))]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [ClassRequest.equivSigma, ClassRequest.gap, mul_comm]

/-- **`E[ALG] = Ω(cn)`**: on the random instance with `m` phases, every deterministic
nonclairvoyant algorithm pays at least `mcn/8` in expectation. -/
theorem alg_cost_ge (hn : 4 ≤ n) (m : ℕ) {algorithm : Algorithm uniformLines}
    (nonclairvoyant : algorithm.Nonclairvoyant) :
    (m * classes n * n : ℝ≥0) / 8 ≤
      expectation (fun ω : ClassRequest n m → Bool =>
        (algorithm (randomInstance n m (by omega) ω)).cost (randomInstance n m (by omega) ω)) := by
  have hp := urgentProb_le_one n
  set S := fun ω : ClassRequest n m → Bool => algorithm (randomInstance n m (by omega) ω)
  set w := fun ω : ClassRequest n m → Bool => weight (urgentProb n) ω
  -- the reaches `ρ`, the reaches plus the urgent delay `R`, and the early and late arrival gaps
  set ρ := fun ω => ((∑ k : Fin m, ∑ t ∈ Finset.range (n + 1), reach (S ω) k t : ℕ) : ℝ≥0)
  set R := fun ω => ρ ω + urgentDelay (by omega) (S ω) ω
  set A := fun ω => ∑ q ∈ Finset.univ.filter (fun q => late (S ω) q = false), (q.gap : ℝ≥0)
  set B := fun ω => ∑ q ∈ Finset.univ.filter (fun q => late (S ω) q = true), (q.gap : ℝ≥0)
  have hAB : ∀ ω, A ω + B ω = ∑ q : ClassRequest n m, (q.gap : ℝ≥0) := fun ω => by
    simp only [A, B]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q => late (S ω) q = false)]
    congr 2
    ext q; simp
  -- Lemma reach: `ALG ≥ R`
  have hALG : expectation R ≤ expectation fun ω => (S ω).cost (randomInstance n m (by omega) ω) :=
    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (sum_reach_add_urgentDelay_le_cost _ (algorithm.feasible _ (Set.mem_singleton _))) zero_le
  -- Lemma early: `g(early) ≤ 2ρ ≤ 2R`
  have hA : expectation A ≤ 2 * expectation R := by
    unfold expectation
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    calc A ω ≤ 2 * ρ ω := by simp only [A, ρ]; exact_mod_cast early_service (S ω)
      _ ≤ 2 * R ω := by gcongr; exact le_add_right le_rfl
  -- Lemma late: `E[g(L)] ≤ E[R]`
  have hB : expectation B ≤ expectation R := late_service hn nonclairvoyant
  -- the total arrival gap is at most `4 E[R]`
  have hsum : ∑ q : ClassRequest n m, (q.gap : ℝ≥0) = expectation A + expectation B := by
    unfold expectation
    rw [← Finset.sum_add_distrib]
    simp_rw [← mul_add, hAB, ← Finset.sum_mul]
    rw [sum_weight hp, one_mul]
  have hW := le_two_mul_sum_gap (m := m) hn
  rw [div_le_iff₀ (by norm_num)]
  calc (m * classes n * n : ℝ≥0) ≤ 2 * (expectation A + expectation B) := hsum ▸ hW
    _ ≤ 2 * (2 * expectation R + 2 * expectation R) := by
        gcongr; exact hB.trans (le_mul_of_one_le_left zero_le one_le_two)
    _ = expectation R * 8 := by ring
    _ ≤ _ := by gcongr

end

end ServiceWithDelay.LowerBound
