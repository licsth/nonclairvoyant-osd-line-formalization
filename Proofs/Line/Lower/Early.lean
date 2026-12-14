import Proofs.Line.Lower.Reach

/-!
# Early service

**Lemma early**: the reaches add up to at least half the total arrival gap of the early class
requests (`early_service`).

Fix a step `t` and a class `j`. The early class-`j` requests visited in step `t` have gaps `g_j`
apart, all at most the reach of step `t` (Lemma reach) and below `g_{j+1}` (they are early), so
they have total arrival gap at most `min (reach_t, c g_j)`, and none unless `g_j ≤ reach_t`. By
the geometric sum, all classes together have total arrival gap at most `2 reach_t`.
-/

namespace ServiceWithDelay.LowerBound

open scoped NNReal
open Classical

noncomputable section

variable {n m : ℕ}

/-- **Summing over the classes**: if class `j` contributes at most `min (r, c g_j)`, and only if
`g_j ≤ r`, then all classes together contribute at most `2r`. -/
theorem sum_classes_le_two_mul (c r : ℕ) (w : Fin c → ℕ) (hw : ∀ j, w j ≤ r ∧ w j ≤ c * gap c j)
    (hz : ∀ j, w j ≠ 0 → gap c j ≤ r) : ∑ j, w j ≤ 2 * r := by
  set s := Finset.univ.filter fun j => w j ≠ 0
  have hsum : ∑ j, w j = ∑ j ∈ s, w j := by
    rw [Finset.sum_filter_ne_zero]
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hsum, hs]; simp
  -- the largest contributing class `J` contributes at most `r`, the others at most `g_J ≤ r`
  set J := s.max' hs
  have hJ : J ∈ s := s.max'_mem hs
  rw [hsum, ← Finset.add_sum_erase s w hJ]
  have hrest : ∑ j ∈ s.erase J, w j ≤ c * ∑ j ∈ s.erase J, gap c j := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (hw j).2
  have hlt := mul_sum_gap_lt c J (s.erase J) (fun j : Fin c => (j : ℕ)) Fin.val_injective.injOn
    (fun j hj => by
      have h1 : j ≤ J := s.le_max' j (Finset.mem_of_mem_erase hj)
      have h2 : j ≠ J := Finset.ne_of_mem_erase hj
      exact Fin.lt_def.mp (lt_of_le_of_ne h1 h2))
  have hgJ := hz J (Finset.mem_filter.mp hJ).2
  have := (hw J).1
  omega

/-- Naturals in `[g, R]` that are pairwise congruent modulo `g`: there are at most `R/g` of
them. -/
theorem card_mul_le_of_modEq {s : Finset ℕ} {g R : ℕ} (hg : 0 < g)
    (hmod : ∀ x ∈ s, ∀ y ∈ s, x % g = y % g) (hlo : ∀ x ∈ s, g ≤ x) (hhi : ∀ x ∈ s, x ≤ R) :
    s.card * g ≤ R := by
  have hinj : Set.InjOn (· / g) s := by
    intro x hx y hy hxy
    simp only at hxy
    rw [← Nat.div_add_mod x g, ← Nat.div_add_mod y g, hxy, hmod x hx y hy]
  have hsub : s.image (· / g) ⊆ Finset.Icc 1 (R / g) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    simp only [Finset.mem_Icc]
    exact ⟨(Nat.one_le_div_iff hg).mpr (hlo x hx), Nat.div_le_div_right (hhi x hx)⟩
  have hcard : s.card ≤ R / g := by
    rw [← Finset.card_image_of_injOn hinj]
    simpa using Finset.card_le_card hsub
  calc s.card * g ≤ R / g * g := Nat.mul_le_mul_right _ hcard
    _ ≤ R := Nat.div_mul_le_self R g

/-- In step `t` of phase `k`, the early class-`j` requests visited in it have total arrival gap at
most `min (reach_t, c g_j)`, and none unless `g_j ≤ reach_t`. -/
theorem early_class_step_le (S : Schedule (n + 1)) (k : Fin m) (t : ℕ) (j : Fin (classes n)) :
    let E := Finset.univ.filter fun q : ClassRequest n m =>
      late S q = false ∧ q.phase = k ∧ visitStep S q = t ∧ q.cls = j
    (E.card * gap (classes n) j ≤ reach S k t ∧
        E.card * gap (classes n) j ≤ classes n * gap (classes n) j) ∧
      (E.card * gap (classes n) j ≠ 0 → gap (classes n) j ≤ reach S k t) := by
  intro E
  set g := gap (classes n) j
  have hg : 0 < g := gap_pos _ _
  have mem : ∀ q ∈ E, late S q = false ∧ q.phase = k ∧ visitStep S q = t ∧ q.cls = j :=
    fun q hq => (Finset.mem_filter.mp hq).2
  have hgap : ∀ q ∈ E, q.gap = g := fun q hq => by
    simp [ClassRequest.gap, g, (mem q hq).2.2.2]
  -- each request of `E` arrives by step `t`, is due after step `t`, and has gap at most the reach
  have facts : ∀ q ∈ E, q.arrivalStep ≤ t ∧ t < q.dueStep ∧ q.gapAt t ≤ reach S k t :=
    fun q hq => by
      obtain ⟨hl, hk, hs, -⟩ := mem q hq
      obtain ⟨h1, h2, h3⟩ := visitStep_spec hl
      rw [hs] at h1 h2 h3
      exact ⟨h1, h2, hk ▸ gapAt_le_reach h3⟩
  -- its gap in step `t` and its index `i` satisfy `gap + i g_j = t`
  have e : ∀ q ∈ E, q.gapAt t + q.index * g = t := fun q hq => by
    have f := (facts q hq).1
    simp only [ClassRequest.gapAt, ClassRequest.position, ClassRequest.arrivalStep, hgap q hq]
      at f ⊢
    rw [add_mul, one_mul] at f
    omega
  -- so the gaps in step `t` determine the requests
  have hinj : Set.InjOn (fun q : ClassRequest n m => q.gapAt t) E := by
    intro q hq q' hq' he
    simp only at he
    have h1 := e q hq
    have h2 := e q' hq'
    refine ClassRequest.ext' ((mem q hq).2.1.trans (mem q' hq').2.1.symm)
      ((mem q hq).2.2.2.trans (mem q' hq').2.2.2.symm) ?_
    exact Nat.eq_of_mul_eq_mul_right hg (by omega)
  set s := E.image fun q => q.gapAt t
  have hcard : s.card = E.card := Finset.card_image_of_injOn hinj
  have hbound : s.card * g ≤ min (reach S k t) ((classes n + 1) * g - 1) := by
    refine card_mul_le_of_modEq hg ?_ ?_ ?_
    · -- all gaps are congruent to `t` modulo `g_j`
      intro x hx y hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hy
      have hm : ∀ q ∈ E, q.gapAt t % g = t % g := fun q hq => by
        conv_rhs => rw [← e q hq]
        rw [Nat.add_mul_mod_self_right]
      rw [hm q hq, hm q' hq']
    · -- the requests arrived at gap `g_j`
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      have := e q hq
      have f := (facts q hq).1
      simp only [ClassRequest.arrivalStep, hgap q hq] at f
      rw [add_mul, one_mul] at f
      omega
    · -- within reach, and early: below `g_{j+1} = (c+1) g_j`
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      have f := facts q hq
      refine le_min f.2.2 ?_
      have := e q hq
      simp only [ClassRequest.dueStep, ClassRequest.arrivalStep, hgap q hq] at f
      have : (classes n + 1) * g = classes n * g + g := by ring
      have : (q.index + 1 : ℕ) * g = q.index * g + g := by ring
      omega
  rw [hcard] at hbound
  refine ⟨⟨le_trans hbound (min_le_left _ _), ?_⟩, ?_⟩
  · -- `|E| g ≤ (c+1) g - 1` forces `|E| ≤ c`
    have h2 := le_trans hbound (min_le_right _ _)
    have hlt : E.card * g < (classes n + 1) * g :=
      lt_of_le_of_lt h2 (Nat.sub_lt (by positivity) one_pos)
    have := Nat.lt_of_mul_lt_mul_right hlt
    exact Nat.mul_le_mul_right _ (by omega)
  · intro hne
    have := Nat.pos_of_ne_zero (Nat.mul_ne_zero_iff.mp hne).1
    exact le_trans (Nat.le_mul_of_pos_left g this) (le_trans hbound (min_le_left _ _))

/-- Lemma early for one phase: the early requests of phase `k` have total arrival gap at most
`2 ∑_t reach_t`. -/
theorem early_service_phase (S : Schedule (n + 1)) (k : Fin m) :
    ∑ q ∈ Finset.univ.filter (fun q : ClassRequest n m => late S q = false ∧ q.phase = k),
      q.gap ≤ 2 * ∑ t ∈ Finset.range (n + 1), reach S k t := by
  -- group the early requests by the step in which they are visited
  rw [← Finset.sum_fiberwise_of_maps_to (g := visitStep S) (t := Finset.range (n + 1)),
    Finset.mul_sum]
  · refine Finset.sum_le_sum fun t _ => ?_
    -- and then by class
    rw [← Finset.sum_fiberwise_of_maps_to (g := ClassRequest.cls) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have key := fun j => early_class_step_le S k t j
    calc ∑ j, ∑ q ∈ (Finset.univ.filter fun q : ClassRequest n m =>
            late S q = false ∧ q.phase = k).filter (fun q => visitStep S q = t) with q.cls = j,
            q.gap
        = ∑ j : Fin (classes n), (Finset.univ.filter fun q : ClassRequest n m =>
            late S q = false ∧ q.phase = k ∧ visitStep S q = t ∧ q.cls = j).card *
              gap (classes n) j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.filter_filter, and_assoc]
          exact Finset.sum_const_nat fun q hq => by
            simp [ClassRequest.gap, (Finset.mem_filter.mp hq).2.2.2.2]
      _ ≤ 2 * reach S k t := sum_classes_le_two_mul _ _ _ (fun j => (key j).1) (fun j => (key j).2)
  · intro q hq
    have := (visitStep_spec (Finset.mem_filter.mp hq).2.1).2.1
    have := q.dueStep_le
    exact Finset.mem_range.mpr (by omega)

/-- **Lemma early**: the early class requests have total arrival gap at most twice the sum of the
reaches of all steps. -/
theorem early_service (S : Schedule (n + 1)) :
    ∑ q ∈ Finset.univ.filter (fun q : ClassRequest n m => late S q = false), q.gap ≤
      2 * ∑ k : Fin m, ∑ t ∈ Finset.range (n + 1), reach S k t := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := ClassRequest.phase) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.filter_filter]
  exact early_service_phase S k

end

end ServiceWithDelay.LowerBound
