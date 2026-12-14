import Proofs.Line.Upper.Main.Group

/-!
# The level lemma

Just before a visited away service `λ` of level `i`, `σ(o - h) ≤ 2^(i-1)`, unless `λ` is
*exceptional*: of level `0` with a home move of length at least `1` (`level_lemma`). As `λ` is an
away service, `σ(o - v) < d/γ < 2^(i-1)`, and `|v - h| < 1`; so the integer `σ(o - h)` (both the
comparator and the home stand at points of the line) is below `2^(i-1) + 1`. For `i ≥ 1` this
gives `σ(o - h) ≤ 2^(i-1)`; for `i = 0`, `σ(o - h) = 1` would force a home move.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

variable {input : Instance n} {S : Schedule n}

theorem getLastD_integer : ∀ (l : List ℝ) (o : ℝ), (∃ z : ℤ, o = z) →
    (∀ a ∈ l, ∃ z : ℤ, a = z) → ∃ z : ℤ, l.getLastD o = z
  | [], _, ho, _ => ho
  | a :: l, _, _, hl => by
      rw [List.getLastD_cons]
      exact getLastD_integer l a (hl a (by simp)) fun b hb => hl b (by simp [hb])

/-- The comparator stands at integer points: the points of the line. -/
theorem optPos_integer (S : Schedule n) (t : Time) : ∃ z : ℤ, optPos S t = z := by
  refine getLastD_integer _ _ ⟨(S.start : ℕ), by simp [coord]⟩ fun a ha => ?_
  obtain ⟨move, -, rfl⟩ := List.mem_map.1 ha
  exact ⟨(move.target : ℕ), by simp [place, coord]⟩

/-- The offset just before a service: the comparator's position after its walk at the service's
time, minus the service's home. -/
theorem off_pos (feasible : S.Feasible input) {j : ℕ} (hj : j < numServices input) :
    off input S (pos input S j) = optPos S (ev input j).2 - (ev input j).1.home := by
  unfold off offsetOf; rw [snap_pos feasible hj]

/-- The services whose decrease of `σ(o - h)` might not happen: visited services of level `0`
whose home move has length at least `1` (the set `Λ_exc`). -/
def Exceptional (input : Instance n) (j : ℕ) (r : Request n) (j' : ℕ) : Prop :=
  level input j r j' = 0 ∧ 1 ≤ homeMove (ev input j)

/-- **Level lemma**: just before a visited away service of level `i` that is not exceptional,
`σ(o - h) ≤ 2^(i-1)`, i.e. `2σ(o - h) ≤ 2^i`. (At the visit, `σ(o - h) ≥ 2^i` by
`witness_bounds`.) Here `γ = 336b ≥ 48b`. -/
theorem level_lemma (feasible : S.Feasible input) {j : ℕ} (hj : j < numServices input)
    {r : Request n} {j' v : ℕ} (w : Witness input S j r j' v)
    (haway : ¬ Towards input S (ev input j)) (hexc : ¬ Exceptional input j r j') :
    2 * ((side (ev input j).1 (ev input j).2 : ℝ) * off input S (pos input S j)) ≤
      2 ^ level input j r j' := by
  obtain ⟨inv, -, -⟩ := ev_spec hj
  have hdR := serviceDist_lt_level hj w
  rw [off_pos feasible hj]
  unfold Towards at haway
  push Not at haway
  set i := level input j r j'
  set σ := side (ev input j).1 (ev input j).2
  set d := criticalDistance (ev input j).1 σ (ev input j).2
  have hb := two_le_scaleBase n
  have hpow : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  -- `d/γ < 24b 2^i / (336b) < 2^i / 2`
  have hsmall : (d : ℝ) / reluctance n < 2 ^ i / 2 := by
    unfold reluctance
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨h3, h4⟩ := rounding_R3 (o := optPos S (ev input j).2) (v := (ev input j).1.virtualHome)
    (γ := reluctance n) (h := (ev input j).1.home) (d := d)
    (σ := σ) (side_eq (ev input j).1 (ev input j).2) inv.gap
    (by rw [virtualStep_eq] at haway; exact haway)
  -- `σ(o - h)` is an integer below `2^(i-1) + 1`
  obtain ⟨z, hz⟩ := optPos_integer S (ev input j).2
  rw [hz] at h3 h4 ⊢
  have hint : (σ : ℝ) * ((z : ℝ) - (ev input j).1.home) =
      ((σ * (z - (ev input j).1.home) : ℤ) : ℝ) := by push_cast; ring
  rw [hint] at h3 h4 ⊢
  set x := σ * (z - (ev input j).1.home)
  rcases Nat.eq_zero_or_pos i with hi | hi
  · -- level `0`: `x ≤ 1`, and `x = 1` would force a home move
    have hi' : (2 : ℝ) ^ i = 1 := by rw [hi]; simp
    rw [hi'] at hsmall ⊢
    have hx : x < 2 := by have : (x : ℝ) < 2 := by linarith
                          exact_mod_cast this
    have hx1 : x ≠ 1 := by
      intro hx1
      refine hexc ⟨hi, ?_⟩
      have := h4 (by rw [hx1]; norm_num)
      unfold homeMove homeMoveLength nextVirtualHome
      exact_mod_cast this
    have : x ≤ 0 := by omega
    have : (x : ℝ) ≤ 0 := by exact_mod_cast this
    linarith
  · -- level `i ≥ 1`: `2^(i-1)` is an integer, so `x ≤ 2^(i-1)`
    obtain ⟨i', hi'⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [hi'] at hsmall ⊢
    have hlt : (x : ℝ) < 2 ^ i' + 1 := by rw [pow_succ] at hsmall; linarith
    have hlt' : x < 2 ^ i' + 1 := by exact_mod_cast hlt
    have : x ≤ 2 ^ i' := by omega
    have : (x : ℝ) ≤ 2 ^ i' := by exact_mod_cast this
    rw [pow_succ]; linarith

/-- An exceptional service has level `0`, so `d < 24b`. -/
theorem exceptional_dist {j : ℕ} (hj : j < numServices input) {r : Request n} {j' v : ℕ}
    (w : Witness input S j r j' v) (hexc : Exceptional input j r j') :
    serviceDist (ev input j) < 24 * scaleBase n := by
  have := serviceDist_lt_level hj w
  rw [hexc.1] at this
  unfold serviceDist; simpa using this

end

end ServiceWithDelay.ReluctantSweeper
