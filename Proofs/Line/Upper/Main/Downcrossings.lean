import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Downcrossings of a band

An abstract form of the downcrossing count, for a sequence `x 0, x 1, …, x N` of reals, read as
the piecewise linear path through these values.

`K` is the *end of a downcrossing* of the band `[L, U]` if `x K ≤ L` and, for some `v < K`,
`x v ≥ U` while `x k > L` for all `v < k < K`: then `K` is the first index after `v` at which the
path reaches `L` (the end `t↓` of the downcrossing). Between `v` and `K` the path travels at least
`U - L` inside the open band `(L, U)` (`bandLength_cross`, with the triangle inequality), and the
index ranges `[v, K)` of different ends are disjoint, so

  `#ends · (U - L) ≤ Σ_k bandLength(x k, x (k+1))` (`card_mul_le_sum_bandLength`).

The length of a segment inside a band is a Lebesgue measure, so that the lengths inside disjoint
bands add up to at most the segment's length (`sum_bandLength_le`).
-/

namespace ServiceWithDelay.ReluctantSweeper

open MeasureTheory Set

noncomputable section

/-- The length of the part of the segment between `a` and `b` that lies in the open band
`(L, U)`. -/
def bandLength (L U a b : ℝ) : ℝ := (volume (uIcc a b ∩ Ioo L U)).toReal

theorem volume_uIcc_inter_ne_top (L U a b : ℝ) : volume (uIcc a b ∩ Ioo L U) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_interval]; exact ENNReal.ofReal_ne_top)
    (measure_mono inter_subset_left)

theorem bandLength_nonneg (L U a b : ℝ) : 0 ≤ bandLength L U a b := ENNReal.toReal_nonneg

/-- The triangle inequality for lengths inside a band. -/
theorem bandLength_triangle (L U a b c : ℝ) :
    bandLength L U a c ≤ bandLength L U a b + bandLength L U b c := by
  unfold bandLength
  rw [← ENNReal.toReal_add (volume_uIcc_inter_ne_top L U a b) (volume_uIcc_inter_ne_top L U b c)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨volume_uIcc_inter_ne_top L U a b,
    volume_uIcc_inter_ne_top L U b c⟩) ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rw [← union_inter_distrib_right]
  exact inter_subset_inter_left _ uIcc_subset_uIcc_union_uIcc

/-- A segment from `U` or above to `L` or below crosses the whole band. -/
theorem bandLength_cross {L U a b : ℝ} (hLU : L ≤ U) (ha : U ≤ a) (hb : b ≤ L) :
    U - L ≤ bandLength L U a b := by
  unfold bandLength
  have hsub : Ioo L U ⊆ uIcc a b ∩ Ioo L U := by
    intro y hy
    exact ⟨mem_uIcc.2 (Or.inr ⟨by linarith [hy.1], by linarith [hy.2]⟩), hy⟩
  have := ENNReal.toReal_mono (volume_uIcc_inter_ne_top L U a b) (measure_mono hsub)
  rwa [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at this

/-- Lengths inside disjoint bands add up to at most the length of the segment. -/
theorem sum_bandLength_le {ι : Type*} (bands : Finset ι) (L U : ι → ℝ)
    (hdisj : (bands : Set ι).PairwiseDisjoint fun i => Ioo (L i) (U i)) (a b : ℝ) :
    ∑ i ∈ bands, bandLength (L i) (U i) a b ≤ |b - a| := by
  unfold bandLength
  rw [← ENNReal.toReal_sum fun i _ => volume_uIcc_inter_ne_top _ _ a b]
  have hdisj' : (bands : Set ι).PairwiseDisjoint fun i => uIcc a b ∩ Ioo (L i) (U i) :=
    hdisj.mono fun i => inter_subset_right
  rw [← measure_biUnion_finset hdisj' fun i _ => measurableSet_uIcc.inter measurableSet_Ioo]
  have hle : volume (⋃ i ∈ bands, uIcc a b ∩ Ioo (L i) (U i)) ≤ volume (uIcc a b) :=
    measure_mono (iUnion₂_subset fun i _ => inter_subset_left)
  have := ENNReal.toReal_mono (by rw [Real.volume_interval]; exact ENNReal.ofReal_ne_top) hle
  rwa [Real.volume_interval, ENNReal.toReal_ofReal (abs_nonneg _)] at this

/-- The path from `x v` to `x K` is at least as long, inside the band, as the straight
segment. -/
theorem bandLength_le_sum (L U : ℝ) (x : ℕ → ℝ) (v : ℕ) :
    ∀ m, bandLength L U (x v) (x (v + m)) ≤
      ∑ k ∈ Finset.Ico v (v + m), bandLength L U (x k) (x (k + 1))
  | 0 => by
      simp [bandLength, measure_mono_null inter_subset_left Real.volume_singleton]
  | m + 1 => by
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
      exact (bandLength_triangle L U _ (x (v + m)) _).trans
        (by linarith [bandLength_le_sum L U x v m])

/-- `K` is the **end of a downcrossing** of the band `[L, U]` by the sequence `x`. -/
def IsDownEnd (x : ℕ → ℝ) (L U : ℝ) (K : ℕ) : Prop :=
  x K ≤ L ∧ ∃ v < K, U ≤ x v ∧ ∀ k, v < k → k < K → L < x k

/-- **The downcrossings bound** (for one band): each downcrossing travels at
least `U - L` inside the band, and different downcrossings are disjoint. -/
theorem card_mul_le_sum_bandLength (x : ℕ → ℝ) {L U : ℝ} (hLU : L ≤ U) (N : ℕ)
    (ends : Finset ℕ) (hends : ∀ K ∈ ends, IsDownEnd x L U K ∧ K ≤ N) :
    ends.card * (U - L) ≤ ∑ k ∈ Finset.range N, bandLength L U (x k) (x (k + 1)) := by
  classical
  -- the start `v K` of the downcrossing ending at `K`
  choose! v hvK hvU hvL using fun K hK => (hends K hK).1.2
  set f : ℕ → ℝ := fun k => bandLength L U (x k) (x (k + 1))
  -- each downcrossing travels `U - L` inside the band
  have hone : ∀ K ∈ ends, U - L ≤ ∑ k ∈ Finset.Ico (v K) K, f k := by
    intro K hK
    have hcross := bandLength_cross hLU (hvU K hK) (hends K hK).1.1
    have hsum := bandLength_le_sum L U x (v K) (K - v K)
    rw [Nat.add_sub_cancel' (hvK K hK).le] at hsum
    exact hcross.trans hsum
  -- the downcrossings are disjoint
  have hdisj : (ends : Set ℕ).PairwiseDisjoint fun K => Finset.Ico (v K) K := by
    intro K hK K' hK' hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_Ico]
    intro k hk hk'
    -- the earlier end lies before the start of the later downcrossing
    have key : ∀ A ∈ ends, ∀ B ∈ ends, A < B → A ≤ v B := by
      intro A hA B hB hAB
      by_contra hlt
      linarith [hvL B hB A (by omega) hAB, (hends A hA).1.1]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := key K hK K' hK' hlt; omega
    · have := key K' hK' K hK hlt; omega
  calc (ends.card : ℝ) * (U - L) = ∑ K ∈ ends, (U - L) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ K ∈ ends, ∑ k ∈ Finset.Ico (v K) K, f k := Finset.sum_le_sum hone
    _ = ∑ k ∈ ends.biUnion fun K => Finset.Ico (v K) K, f k := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ k ∈ Finset.range N, f k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => bandLength_nonneg _ _ _ _
        intro k hk
        obtain ⟨K, hK, hk⟩ := Finset.mem_biUnion.1 hk
        rw [Finset.mem_Ico] at hk
        exact Finset.mem_range.2 (by have := (hends K hK).2; omega)

end

end ServiceWithDelay.ReluctantSweeper
