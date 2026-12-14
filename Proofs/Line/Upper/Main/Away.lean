import Proofs.Line.Upper.Main.Regular
import Proofs.Line.Upper.Main.Level

/-!
# Away services

The away services split into unvisited ones (`unvisitedDistance_le`), exceptional ones
(`Exceptional`, at most `M_end` many, each of distance less than `24b`), and the rest, which are
charged to downcrossings (`chargedDistance_le`). Together, `M_away ≤ 84b/γ · (OPT + M_end)`
(`awayMotion_le`).
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

/-- `Σ d` over the away services. -/
def awayDistance (input : Instance n) (S : Schedule n) : ℝ :=
  (((allServices input).filter fun service => ¬ Towards input S service).map serviceDist).sum

theorem awayMotion_eq (input : Instance n) (S : Schedule n) :
    awayMotion input S = awayDistance input S / reluctance n := by
  unfold awayMotion awayDistance
  generalize (allServices input).filter _ = l
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, virtualStep_eq, add_div]

/-- A sum over a filtered list, as a sum over the indices. -/
theorem sum_filter_eq_sum_range {α : Type*} (d : α) (p : α → Bool) (f : α → ℝ) :
    ∀ l : List α, ((l.filter p).map f).sum =
      ∑ j ∈ Finset.range l.length, if p (l.getD j d) = true then f (l.getD j d) else 0
  | [] => by simp
  | a :: l => by
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [← sum_filter_eq_sum_range d p f l]
      by_cases hp : p a <;> simp [hp, add_comm]

/-- A sum over a list, as a sum over the indices. -/
theorem sum_eq_sum_range {α : Type*} (d : α) (f : α → ℝ) (l : List α) :
    (l.map f).sum = ∑ j ∈ Finset.range l.length, f (l.getD j d) := by
  simpa using sum_filter_eq_sum_range d (fun _ => true) f l

/-- The witnesses of the visited services, chosen once and for all (any choice works). -/
theorem exists_witnesses (input : Instance n) {S : Schedule n} (feasible : S.Feasible input) :
    ∃ (rf : ℕ → Request n) (jf vf : ℕ → ℕ), ∀ j < numServices input, Visited S (ev input j) →
      Witness input S j (rf j) (jf j) (vf j) := by
  have : Nonempty (Request n) := ⟨⟨input.start, 0, fun wait => wait, continuous_id, monotone_id,
    rfl, fun bound => ⟨bound, le_rfl⟩⟩⟩
  have hW : ∀ j, j < numServices input → Visited S (ev input j) → ∃ r j' v, Witness input S j r j' v :=
    fun j hj hv => exists_witness feasible hj hv
  choose! rf jf vf hw using hW
  exact ⟨rf, jf, vf, hw⟩

/-- The visited away services that are not exceptional, for a choice of witnesses. -/
def IsCharged (input : Instance n) (S : Schedule n) (rf : ℕ → Request n) (jf : ℕ → ℕ) (j : ℕ) :
    Prop :=
  ¬ Towards input S (ev input j) ∧ Visited S (ev input j) ∧ ¬ Exceptional input j (rf j) (jf j)

/-- **Charged services**: the visited away services that are not exceptional have total distance
at most `60b (OPT + M_end)`. Each is charged to a downcrossing of `σ(o - h)` from `2^i` to
`2^(i-1)` after its visit (by the level lemma); the services charged to one downcrossing have
total distance less than `30b · 2^i` (`group_bound`), and the downcrossings have
`Σ 2^i ≤ 2 (OPT + M_end)`. -/
theorem chargedDistance_le (input : Instance n) (hline : input.metric = uniformLine n)
    {S : Schedule n} (feasible : S.Feasible input) (rf : ℕ → Request n) (jf vf : ℕ → ℕ)
    (hw : ∀ j < numServices input, Visited S (ev input j) →
      Witness input S j (rf j) (jf j) (vf j)) :
    ∑ j ∈ (Finset.range (numServices input)).filter (IsCharged input S rf jf),
        serviceDist (ev input j) ≤
      60 * scaleBase n * ((S.cost input : ℝ) + totalVirtualMotion input) := by
  set σ : ℕ → ℝ := fun j => (side (ev input j).1 (ev input j).2 : ℝ)
  set lv : ℕ → ℕ := fun j => level input j (rf j) (jf j)
  set x : ℕ → ℕ → ℝ := fun j k => σ j * off input S k
  set Kf : ℕ → ℕ := fun j =>
    if h : ∃ K, vf j < K ∧ x j K ≤ 2 ^ lv j / 2 then Nat.find h else 0
  have hreg := regular_bound hline feasible
    ((Finset.range (numServices input)).filter (IsCharged input S rf jf)) rf jf vf Kf fun j hj => by
    obtain ⟨hjr, haway, hvis, hexc⟩ := Finset.mem_filter.1 hj
    have hjn := Finset.mem_range.1 hjr
    have w := hw j hjn hvis
    obtain ⟨-, -, hU, -⟩ := witness_bounds hjn w
    have hlev := level_lemma feasible hjn w haway hexc
    -- the visit lies before the service
    have hvpos : vf j < pos input S j := by
      refine lt_of_le_of_ne (w.before.trans (pos_mono (S := S) w.le hjn)) fun heq => ?_
      have hU' : (2 : ℝ) ^ lv j ≤ σ j * off input S (vf j) := hU
      rw [heq] at hU'
      linarith [pow_pos (two_pos : (0 : ℝ) < 2) (lv j)]
    have hex : ∃ K, vf j < K ∧ x j K ≤ 2 ^ lv j / 2 :=
      ⟨pos input S j, hvpos, by simp only [x]; linarith⟩
    have hK : Kf j = Nat.find hex := dite_eq_left hex
    obtain ⟨hKv, hKx⟩ := Nat.find_spec hex
    refine ⟨hjn, ⟨w, rfl, rfl, by rw [hK]; exact hKv, ?_⟩, ?_⟩
    · rw [hK]; exact Nat.find_min' hex ⟨hvpos, by simp only [x]; linarith⟩
    · refine ⟨by rw [hK]; exact hKx, vf j, by rw [hK]; exact hKv, hU, fun k hvk hkK => ?_⟩
      rw [hK] at hkK
      have := Nat.find_min hex hkK
      push Not at this
      exact this hvk
  have hcost : (S.moveCost input : ℝ) ≤ S.cost input := by
    simp [Schedule.cost]
  have hb := scaleBase_pos n
  have hM := totalVirtualMotion_nonneg input
  refine hreg.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- **Away services**: `M_away ≤ 84b/γ · (OPT + M_end)`. -/
theorem awayMotion_le (input : Instance n) (hline : input.metric = uniformLine n)
    {S : Schedule n} (feasible : S.Feasible input) :
    awayMotion input S ≤
      84 * scaleBase n / reluctance n * ((S.cost input : ℝ) + totalVirtualMotion input) := by
  obtain ⟨rf, jf, vf, hw⟩ := exists_witnesses input feasible
  set N := numServices input
  set ρ : ℝ := scaleBase n
  have hρ : (2 : ℝ) ≤ ρ := two_le_scaleBase n
  set d : ℕ → ℝ := fun j => serviceDist (ev input j)
  have hd : ∀ j, 0 ≤ d j := fun j => serviceDist_nonneg _
  set Away : ℕ → Prop := fun j => ¬ Towards input S (ev input j)
  set Vis : ℕ → Prop := fun j => Visited S (ev input j)
  set Exc : ℕ → Prop := fun j => Away j ∧ Vis j ∧ Exceptional input j (rf j) (jf j)
  -- every away service is unvisited, exceptional or charged
  have hsplit : awayDistance input S ≤
      (∑ j ∈ Finset.range N, if ¬ Vis j then d j else 0) +
        (∑ j ∈ (Finset.range N).filter Exc, d j) +
        (∑ j ∈ (Finset.range N).filter (IsCharged input S rf jf), d j) := by
    unfold awayDistance
    rw [sum_filter_eq_sum_range (initialState input, 0), Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [decide_eq_true_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    have hev : (allServices input).getD j (initialState input, 0) = ev input j := rfl
    rw [hev]
    by_cases hr : Away j <;> by_cases hv : Vis j <;>
      by_cases hc : Exceptional input j (rf j) (jf j) <;>
      simp only [Away, Vis, Exc, IsCharged] at hr hv hc ⊢ <;> simp [hr, hv, hc, hd j, d]
  -- unvisited services
  have hunv : (∑ j ∈ Finset.range N, if ¬ Vis j then d j else 0) ≤ 4 * (S.cost input : ℝ) := by
    have := unvisitedDistance_le input feasible
    rw [sum_filter_eq_sum_range (initialState input, 0)] at this
    simp only [decide_eq_true_eq] at this
    have hdel : (S.delayCost input : ℝ) ≤ S.cost input := by simp [Schedule.cost]
    exact this.trans (by linarith)
  -- exceptional services: distance below `24b`, and a home move of length at least `1` each
  have hexc : ∑ j ∈ (Finset.range N).filter Exc, d j ≤ 24 * ρ * totalVirtualMotion input := by
    have hstep : ∀ j ∈ (Finset.range N).filter Exc, d j ≤ 24 * ρ * homeMove (ev input j) := by
      intro j hj
      obtain ⟨hjr, -, hvis, hE⟩ := Finset.mem_filter.1 hj
      have hjn := Finset.mem_range.1 hjr
      have h1 := exceptional_dist hjn (hw j hjn hvis) hE
      have h2 := hE.2
      have : 0 ≤ d j := hd j
      have h1' : d j ≤ 24 * ρ := h1.le
      nlinarith
    have hhome : ∀ j, 0 ≤ homeMove (ev input j) := fun j => Nat.cast_nonneg _
    calc ∑ j ∈ (Finset.range N).filter Exc, d j
        ≤ ∑ j ∈ (Finset.range N).filter Exc, 24 * ρ * homeMove (ev input j) :=
          Finset.sum_le_sum hstep
      _ ≤ ∑ j ∈ Finset.range N, 24 * ρ * homeMove (ev input j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ => mul_nonneg (by positivity) (hhome j)
      _ = 24 * ρ * ((allServices input).map homeMove).sum := by
          rw [← Finset.mul_sum, sum_eq_sum_range (initialState input, 0)]
          rfl
      _ ≤ 24 * ρ * totalVirtualMotion input :=
          mul_le_mul_of_nonneg_left (homeMoves_le input) (by positivity)
  have hch := chargedDistance_le input hline feasible rf jf vf hw
  have hC : (0 : ℝ) ≤ S.cost input := NNReal.coe_nonneg _
  have hM := totalVirtualMotion_nonneg input
  have htotal : awayDistance input S ≤ 84 * ρ * ((S.cost input : ℝ) + totalVirtualMotion input) := by
    nlinarith
  rw [awayMotion_eq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (reluctance_pos n)]
  exact htotal

end

end ServiceWithDelay.ReluctantSweeper
