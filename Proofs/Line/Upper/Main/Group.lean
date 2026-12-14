import Proofs.Line.Upper.Main.Witness

/-!
# Services charged to one downcrossing

A visited service `j` with witness `(r, j', v)`, side `σ` and level `i` is *charged* to the index
`K` of the timeline if `v < K ≤ pos j` (`Charged`); in the analysis, `K` is the first index after
the visit at which `σ(o - h) ≤ 2^i / 2`, the end `t↓` of the downcrossing. The group bound
only needs `v < K ≤ pos j`.

**Group bound** (`group_bound`): the services charged to one `(σ, i, K)` have total distance less
than `30b · 2^i`. All witnesses are pending from the first of these services on; the excursion of
each service misses the next witness, which therefore lies more than `d` beyond the witness of
that service (`growth`); these steps telescope (`sum_le_last_add`). Finally, coverage bounds the
distance of the last witness by `6b · 2^i`, and `d < 24b · 2^i` for the last service
(`serviceDist_lt_level`).
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

variable {input : Instance n} {S : Schedule n}

/-- The visited service `j`, with witness `(r, j', v)`, side `σ` and level `i`, is **charged** to
the index `K` of the timeline, which lies after the visit and no later than the service. -/
structure Charged (input : Instance n) (S : Schedule n) (j : ℕ) (r : Request n) (j' v : ℕ) (σ : ℤ)
    (i K : ℕ) : Prop where
  witness : Witness input S j r j' v
  side_eq : side (ev input j).1 (ev input j).2 = σ
  level_eq : level input j r j' = i
  lt : v < K
  le_pos : K ≤ pos input S j

variable {rf : ℕ → Request n} {jf vf : ℕ → ℕ} {σ : ℤ} {i K : ℕ}

/-- The first service at or after the visit of a charged service comes no later than any service
charged to the same index. -/
theorem jf_le_of_charged {j₁ j₂ : ℕ} (h₁ : Charged input S j₁ (rf j₁) (jf j₁) (vf j₁) σ i K)
    (h₂ : Charged input S j₂ (rf j₂) (jf j₂) (vf j₂) σ i K) : jf j₂ ≤ j₁ := by
  by_contra! hlt
  exact lt_irrefl _ ((h₂.witness.after j₁ hlt).trans (h₂.lt.trans_le h₁.le_pos))

/-- The witness of a charged service `j₂` has arrived by every service `j₁` charged to the same
index. -/
theorem arrival_le_of_charged {j₁ j₂ : ℕ} (hj₁ : j₁ < numServices input)
    (h₁ : Charged input S j₁ (rf j₁) (jf j₁) (vf j₁) σ i K)
    (h₂ : Charged input S j₂ (rf j₂) (jf j₂) (vf j₂) σ i K) :
    (rf j₂).arrival ≤ (ev input j₁).2 :=
  h₂.witness.arrival.trans (ev_time_mono (jf_le_of_charged h₁ h₂) hj₁)

/-- The witness of a charged service `j₂` is pending, on side `σ`, at every service `j₁ ≤ j₂`
charged to the same index. -/
theorem witness_pending_of_charged {j₁ j₂ : ℕ} (hj₂ : j₂ < numServices input) (h12 : j₁ ≤ j₂)
    (h₁ : Charged input S j₁ (rf j₁) (jf j₁) (vf j₁) σ i K)
    (h₂ : Charged input S j₂ (rf j₂) (jf j₂) (vf j₂) σ i K) :
    rf j₂ ∈ (ev input j₁).1.pending ∧
      0 < σ * (((rf j₂).position : ℤ) - (ev input j₁).1.home) := by
  have hj₁ : j₁ < numServices input := lt_of_le_of_lt h12 hj₂
  have hj'1 := jf_le_of_charged h₁ h₂
  have w := h₂.witness
  obtain ⟨inv₁, hnext₁, -⟩ := ev_spec hj₁
  obtain ⟨k, hk⟩ := ev_run h12 hj₂
  have hpend : rf j₂ ∈ (ev input j₁).1.pending :=
    pending_of_pending_run (k := k) inv₁
      (not_unseen_of_service inv₁ hnext₁ (arrival_le_of_charged hj₁ h₁ h₂))
      (by rw [hk]; exact (core_offset hj₂ w.core).1)
  refine ⟨hpend, ?_⟩
  obtain ⟨k', hk'⟩ := ev_run hj'1 hj₁
  obtain ⟨inv', -, -⟩ := ev_spec (lt_of_le_of_lt hj'1 hj₁)
  have hside := w.onSide
  rw [h₂.side_eq] at hside
  have hσ : σ = 1 ∨ σ = -1 := h₂.side_eq ▸ side_eq _ _
  have := side_run inv' w.pending hσ hside k' (by rw [hk']; exact hpend)
  rwa [hk'] at this

/-- **Consecutive witnesses** (proof of the group bound): the excursion of an earlier service
charged to the same index does not serve the later witness, which therefore lies more than `d₁`
beyond the earlier witness: `σ(p_{r₂} - p_{r₁}) > d₁`. -/
theorem growth {j₁ j₂ : ℕ} (hj₂ : j₂ < numServices input) (h12 : j₁ < j₂)
    (h₁ : Charged input S j₁ (rf j₁) (jf j₁) (vf j₁) σ i K)
    (h₂ : Charged input S j₂ (rf j₂) (jf j₂) (vf j₂) σ i K) :
    criticalDistance (ev input j₁).1 (side (ev input j₁).1 (ev input j₁).2) (ev input j₁).2 <
      σ * (((rf j₂).position : ℤ) - (rf j₁).position) := by
  have hj₁ : j₁ < numServices input := lt_trans h12 hj₂
  obtain ⟨hpend, hside⟩ := witness_pending_of_charged hj₂ h12.le h₁ h₂
  obtain ⟨inv₁, hnext₁, -⟩ := ev_spec hj₁
  -- `r₂` is still pending after the service `j₁`, so its excursion missed `r₂`
  obtain ⟨k, hk⟩ := ev_run_step h12 hj₂
  have hpend' : rf j₂ ∈ (step input (ev input j₁).1 (.service (ev input j₁).2)).pending :=
    pending_of_pending_run (k := k) (inv_step inv₁ hnext₁).1
      (not_unseen_of_service inv₁ hnext₁ (arrival_le_of_charged hj₁ h₁ h₂))
      (by rw [hk]; exact (core_offset hj₂ h₂.witness.core).1)
  have hmiss := (List.mem_filter.1 hpend').2
  simp only [decide_eq_true_eq] at hmiss
  have hσ₁ := h₁.side_eq
  have hfar : 2 * criticalDistance (ev input j₁).1 (side (ev input j₁).1 (ev input j₁).2)
      (ev input j₁).2 < sideDist (ev input j₁).1 (side (ev input j₁).1 (ev input j₁).2) (rf j₂) := by
    by_contra hle
    push Not at hle
    refine hmiss (passes_of_sideDist_le inv₁ ?_ hle)
    unfold sideDist; rw [hσ₁]; exact hside
  -- `r₁` lies in the core of `j₁`, within `d₁`
  have hδ₁ := (witness_bounds hj₁ h₁.witness).2.2.2.2.1
  have hd := criticalDistance_nonneg (ev input j₁).1 (side (ev input j₁).1 (ev input j₁).2)
    (ev input j₁).2
  unfold witnessDistAtService sideDist at hfar hδ₁
  rw [hσ₁] at hfar hδ₁ hd ⊢
  linarith

/-- **Telescoping** (proof of the group bound): for services `a < … < L` charged to one index,
`Σ d ≤ d_L + σ(p_{r_L} - p_{r_a})`. -/
theorem sum_le_last_add (a : ℕ) :
    ∀ rest : List ℕ, (a :: rest).Pairwise (· < ·) →
      (∀ j ∈ a :: rest, j < numServices input ∧ Charged input S j (rf j) (jf j) (vf j) σ i K) →
      ((a :: rest).map fun j =>
          criticalDistance (ev input j).1 (side (ev input j).1 (ev input j).2) (ev input j).2).sum ≤
        criticalDistance (ev input ((a :: rest).getLast (by simp))).1
            (side (ev input ((a :: rest).getLast (by simp))).1
              (ev input ((a :: rest).getLast (by simp))).2)
            (ev input ((a :: rest).getLast (by simp))).2 +
          σ * (((rf ((a :: rest).getLast (by simp))).position : ℤ) - (rf a).position) := by
  intro rest
  induction rest generalizing a with
  | nil => intro _ _; simp
  | cons b rest ih =>
      intro hsorted hall
      have hab : a < b := List.rel_of_pairwise_cons hsorted (by simp)
      obtain ⟨hb, chb⟩ := hall b (by simp)
      obtain ⟨-, cha⟩ := hall a (by simp)
      have hgrowth := growth hb hab cha chb
      have ih' := ih b hsorted.of_cons
        (fun j hj => hall j (List.mem_cons_of_mem _ hj))
      have hlast : (a :: b :: rest).getLast (by simp) = (b :: rest).getLast (by simp) :=
        List.getLast_cons _
      rw [hlast]
      simp only [List.map_cons, List.sum_cons] at ih' ⊢
      linarith

/-- **Group bound**: the services charged to one index `K` (for side `σ` and level `i`) have
total distance less than `30b · 2^i`. -/
theorem group_bound (l : List ℕ) (hsorted : l.Pairwise (· < ·)) (hne : l ≠ [])
    (hall : ∀ j ∈ l, j < numServices input ∧ Charged input S j (rf j) (jf j) (vf j) σ i K) :
    (l.map fun j => serviceDist (ev input j)).sum < 30 * scaleBase n * 2 ^ i := by
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  set L := (a :: rest).getLast (by simp)
  have hLmem : L ∈ a :: rest := List.getLast_mem _
  obtain ⟨hL, chL⟩ := hall L hLmem
  obtain ⟨ha, cha⟩ := hall a (by simp)
  have haL : a ≤ L := by
    rcases List.mem_cons.1 hLmem with h | h
    · omega
    · exact (List.rel_of_pairwise_cons hsorted h).le
  have htel := sum_le_last_add a rest hsorted hall
  -- the last witness is beyond the first one, hence beyond the home at the first service
  have hδa := (witness_bounds ha cha.witness).2.2.2.2.2.1
  unfold witnessDistAtService sideDist at hδa
  rw [cha.side_eq] at hδa
  -- the distance of the last witness at the first service, by the coverage lemma
  have hcov : (σ * (((rf L).position : ℤ) - (ev input a).1.home) : ℝ) <
      3 * scaleBase n * 2 ^ (i + 1) := by
    obtain ⟨hpend, -⟩ := witness_pending_of_charged hL haL cha chL
    have hjL := jf_le_of_charged cha chL
    obtain ⟨k, hk⟩ := ev_run hjL ha
    obtain ⟨inv', -, -⟩ := ev_spec (lt_of_le_of_lt hjL ha)
    have hcov := coverage inv' chL.witness.pending k (by rw [hk]; exact hpend)
    rw [hk] at hcov
    have hD := chL.witness.onSide
    have hDi := (witness_bounds hL chL.witness).2.1
    unfold witnessDist at hDi
    rw [chL.level_eq] at hDi
    rw [chL.side_eq] at hD hDi
    exact_mod_cast side_lt_of_natAbs_lt (chL.side_eq ▸ side_eq _ _)
      (by linarith [two_le_scaleBase n]) hD hDi hcov
  have hdL := serviceDist_lt_level hL chL.witness
  rw [chL.level_eq] at hdL
  have htel' : (((a :: rest).map fun j =>
      criticalDistance (ev input j).1 (side (ev input j).1 (ev input j).2) (ev input j).2).sum : ℝ)
      ≤ criticalDistance (ev input L).1 (side (ev input L).1 (ev input L).2) (ev input L).2 +
        σ * (((rf L).position : ℝ) - (rf a).position) := by exact_mod_cast htel
  have hδa' : (0 : ℝ) < σ * (((rf a).position : ℝ) - (ev input a).1.home) := by
    exact_mod_cast hδa
  have hsum : ((a :: rest).map fun j => serviceDist (ev input j)).sum =
      (((a :: rest).map fun j =>
        criticalDistance (ev input j).1 (side (ev input j).1 (ev input j).2) (ev input j).2).sum :
          ℝ) := by
    rw [Int.cast_list_sum, List.map_map]; rfl
  rw [hsum]
  push_cast at hcov
  rw [pow_succ] at hcov
  nlinarith

end

end ServiceWithDelay.ReluctantSweeper
