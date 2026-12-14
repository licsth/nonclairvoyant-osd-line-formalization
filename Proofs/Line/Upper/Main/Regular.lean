import Proofs.Line.Upper.Main.Group

/-!
# Services charged to downcrossings

A visited away service `j` of level `i` on side `σ` that is not exceptional is charged to the end
`K` of a downcrossing of the band `[2^i/2, 2^i]` by `σ(o - h)` (`Charged` and `IsDownEnd`).
Grouping the services by `(σ, i, K)`, the group bound gives `30b · 2^i` per group, and the
downcrossings bound together with the travel of the offset gives

  `Σ_{charged} d ≤ 30b Σ_{downcrossings} 2^i ≤ 60b len(o - h) ≤ 60b (OPT_move + M_end)`.

The bands of different `(σ, i)` are disjoint sets of values of `o - h`: for `σ = 1` the band is
`(2^i/2, 2^i)`, for `σ = -1` it is `(-2^i, -2^i/2)`.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical
open MeasureTheory Set

noncomputable section

/-! ## The bands of all sides and levels are disjoint -/

theorem bandLength_neg (L U a b : ℝ) : bandLength L U (-a) (-b) = bandLength (-U) (-L) a b := by
  unfold bandLength
  have hset : uIcc (-a) (-b) ∩ Ioo L U = (fun x => -1 * x) ⁻¹' (uIcc a b ∩ Ioo (-U) (-L)) := by
    ext x
    simp only [mem_inter_iff, mem_uIcc, mem_Ioo, mem_preimage]
    constructor <;> rintro ⟨⟨_, _⟩ | ⟨_, _⟩, _, _⟩ <;> refine ⟨?_, by linarith, by linarith⟩ <;>
      first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩
  rw [hset, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
  simp

/-- The lower end of the band of side `σ` and level `i`, as a set of values of `o - h`. -/
def bandLow (p : ℤ × ℕ) : ℝ := if p.1 = 1 then 2 ^ p.2 / 2 else -2 ^ p.2

/-- The upper end of the band of side `σ` and level `i`, as a set of values of `o - h`. -/
def bandHigh (p : ℤ × ℕ) : ℝ := if p.1 = 1 then 2 ^ p.2 else -(2 ^ p.2 / 2)

/-- The band of `σ(o - h)` read on `o - h`. -/
theorem bandLength_side {p : ℤ × ℕ} (hp : p.1 = 1 ∨ p.1 = -1) (a b : ℝ) :
    bandLength (2 ^ p.2 / 2) (2 ^ p.2) ((p.1 : ℝ) * a) ((p.1 : ℝ) * b) =
      bandLength (bandLow p) (bandHigh p) a b := by
  rcases hp with h | h
  · simp [bandLow, bandHigh, h]
  · simp only [bandLow, bandHigh, h]
    push_cast
    rw [neg_one_mul, neg_one_mul, bandLength_neg]

theorem two_pow_le_half {a b : ℕ} (hab : a < b) : (2 : ℝ) ^ a ≤ 2 ^ b / 2 := by
  rw [le_div_iff₀ (by norm_num), ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) hab

theorem bands_disjoint (P : Finset (ℤ × ℕ)) (hP : ∀ p ∈ P, p.1 = 1 ∨ p.1 = -1) :
    (P : Set (ℤ × ℕ)).PairwiseDisjoint fun p => Ioo (bandLow p) (bandHigh p) := by
  intro p hp q hq hne
  simp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxp hxq
  rw [mem_Ioo] at hxp hxq
  have hpos : ∀ i : ℕ, (0 : ℝ) < 2 ^ i := fun i => by positivity
  rcases hP p hp with h1 | h1 <;> rcases hP q hq with h2 | h2 <;>
    simp only [bandLow, bandHigh, h1, h2, ite_true, ite_false,
      show (-1 : ℤ) ≠ 1 by norm_num] at hxp hxq
  all_goals first
    | linarith [hpos p.2, hpos q.2]
    | have hi : p.2 ≠ q.2 := fun h => hne (Prod.ext (h1.trans h2.symm) h)
      rcases lt_or_gt_of_ne hi with h | h <;> linarith [two_pow_le_half h]

/-! ## The charged services -/

variable {input : Instance n} {S : Schedule n}

/-- **Charged services**: services charged to ends of downcrossings have total distance at most
`60b (OPT_move + M_end)`, by the group bound, the downcrossings bound and the travel of the
offset. -/
theorem regular_bound (hline : input.metric = uniformLine n) (feasible : S.Feasible input)
    (R : Finset ℕ) (rf : ℕ → Request n)
    (jf vf Kf : ℕ → ℕ)
    (hR : ∀ j ∈ R, j < numServices input ∧
      Charged input S j (rf j) (jf j) (vf j) (side (ev input j).1 (ev input j).2)
        (level input j (rf j) (jf j)) (Kf j) ∧
      IsDownEnd (fun k => (side (ev input j).1 (ev input j).2 : ℝ) * off input S k)
        (2 ^ level input j (rf j) (jf j) / 2) (2 ^ level input j (rf j) (jf j)) (Kf j)) :
    ∑ j ∈ R, serviceDist (ev input j) ≤
      60 * scaleBase n * (S.moveCost input + totalVirtualMotion input) := by
  set ρ : ℝ := (scaleBase n : ℝ)
  have hρ : (0 : ℝ) ≤ ρ := (scaleBase_pos n).le
  set g : ℕ → ℤ × ℕ × ℕ := fun j =>
    (side (ev input j).1 (ev input j).2, level input j (rf j) (jf j), Kf j)
  set T := R.image g
  set N := (tl input S).length - 1
  -- the group bound for each `(σ, i, K)`
  have hgroup : ∀ t ∈ T, ∑ j ∈ R with g j = t, serviceDist (ev input j) ≤
      30 * ρ * 2 ^ t.2.1 := by
    intro t _
    set F := R.filter fun j => g j = t
    by_cases hF : F = ∅
    · rw [hF, Finset.sum_empty]; positivity
    have hl : (F.sort (· ≤ ·)).Pairwise (· < ·) :=
      ((F.pairwise_sort (· ≤ ·)).and (F.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
    have hne : F.sort (· ≤ ·) ≠ [] := by
      intro h; apply hF; rw [← F.sort_toFinset (· ≤ ·), h]; rfl
    have hall : ∀ j ∈ F.sort (· ≤ ·), j < numServices input ∧
        Charged input S j (rf j) (jf j) (vf j) t.1 t.2.1 t.2.2 := by
      intro j hj
      rw [Finset.mem_sort] at hj
      obtain ⟨hjR, hgj⟩ := Finset.mem_filter.1 hj
      obtain ⟨hjn, hch, -⟩ := hR j hjR
      rw [← hgj]; exact ⟨hjn, hch⟩
    have := group_bound (F.sort (· ≤ ·)) hl hne hall
    rw [← List.sum_toFinset _ (F.sort_nodup (· ≤ ·)), F.sort_toFinset] at this
    exact this.le
  have h1 : ∑ j ∈ R, serviceDist (ev input j) ≤ ∑ t ∈ T, 30 * ρ * (2 : ℝ) ^ t.2.1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem g hj)]
    exact Finset.sum_le_sum hgroup
  -- group the ends by side and level
  set fst2 : ℤ × ℕ × ℕ → ℤ × ℕ := fun t => (t.1, t.2.1)
  set P := T.image fst2
  have hTg : ∀ t ∈ T, ∃ j ∈ R, g j = t := fun t ht => Finset.mem_image.1 ht
  have hP : ∀ p ∈ P, p.1 = 1 ∨ p.1 = -1 := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, -, rfl⟩ := hTg t ht
    exact side_eq _ _
  have h3 : ∑ t ∈ T, (2 : ℝ) ^ t.2.1 = ∑ p ∈ P, ∑ t ∈ T with fst2 t = p, (2 : ℝ) ^ p.2 :=
    (Finset.sum_fiberwise_of_maps_to' (fun t ht => Finset.mem_image_of_mem fst2 ht)
      (fun p => (2 : ℝ) ^ p.2)).symm
  -- the downcrossings of each band
  have h4 : ∀ p ∈ P, ∑ t ∈ T with fst2 t = p, (2 : ℝ) ^ p.2 ≤
      2 * ∑ k ∈ Finset.range N,
        bandLength (bandLow p) (bandHigh p) (off input S k) (off input S (k + 1)) := by
    intro p hp
    set ends := (T.filter fun t => fst2 t = p).image fun t => t.2.2
    have hcard : ends.card = (T.filter fun t => fst2 t = p).card := by
      refine Finset.card_image_of_injOn fun t ht t' ht' h => ?_
      have e := (Finset.mem_filter.1 ht).2.trans (Finset.mem_filter.1 ht').2.symm
      simp only [fst2, Prod.mk.injEq] at e
      exact Prod.ext e.1 (Prod.ext e.2 h)
    have hends : ∀ K ∈ ends, IsDownEnd (fun k => (p.1 : ℝ) * off input S k)
        (2 ^ p.2 / 2) (2 ^ p.2) K ∧ K ≤ N := by
      intro K hK
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hK
      obtain ⟨htT, hfst⟩ := Finset.mem_filter.1 ht
      obtain ⟨j, hjR, rfl⟩ := hTg t htT
      obtain ⟨hjn, hch, hdown⟩ := hR j hjR
      simp only [fst2, g] at hfst
      rw [← hfst]
      refine ⟨hdown, ?_⟩
      have := hch.le_pos
      have := pos_lt_length (S := S) hjn
      show Kf j ≤ N
      omega
    have hd := card_mul_le_sum_bandLength (fun k => (p.1 : ℝ) * off input S k)
      (half_le_self (by positivity)) N ends hends
    simp_rw [bandLength_side (hP p hp)] at hd
    rw [Finset.sum_const, nsmul_eq_mul, ← hcard]
    linarith
  have h5 : ∑ p ∈ P, ∑ k ∈ Finset.range N,
      bandLength (bandLow p) (bandHigh p) (off input S k) (off input S (k + 1)) ≤
      ∑ k ∈ Finset.range N, |off input S (k + 1) - off input S k| := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun k _ =>
      sum_bandLength_le P bandLow bandHigh (bands_disjoint P hP) _ _
  have h6 := sum_range_offsets input S
  have h7 := pathLength_offsets_le hline feasible
  have h8 : ∑ t ∈ T, (2 : ℝ) ^ t.2.1 ≤ 2 * (S.moveCost input + totalVirtualMotion input) := by
    rw [h3]
    calc ∑ p ∈ P, ∑ t ∈ T with fst2 t = p, (2 : ℝ) ^ p.2
        ≤ ∑ p ∈ P, 2 * ∑ k ∈ Finset.range N,
            bandLength (bandLow p) (bandHigh p) (off input S k) (off input S (k + 1)) :=
          Finset.sum_le_sum h4
      _ ≤ 2 * (S.moveCost input + totalVirtualMotion input) := by
          rw [← Finset.mul_sum]; unfold N at h5; linarith
  rw [← Finset.mul_sum] at h1
  have : (0 : ℝ) ≤ 30 * ρ := by positivity
  nlinarith

end

end ServiceWithDelay.ReluctantSweeper
