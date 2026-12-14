import Proofs.Line.Upper.EventLoop.Basic

/-!
# Rounding the home

The home trails the virtual home by less than `1`, and the home move of a service goes in the
direction `σ` of the service and has length `ℓ ≤ d`. The home move shrinks the gap `|v - h|`
by `ℓ`, after the virtual home step grew it by at most `d/γ` (used to show that the home moves
have total length at most `M_end`).

Throughout, `g = v + σd/γ - h` is the gap after the virtual home step and `ℓ = ⌊|g|⌋`.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

/-- The virtual home step grows the gap by at most `d/γ`: `|g| ≤ |v - h| + d/γ`. -/
theorem gap_step_le {v γ : ℝ} {h σ d : ℤ} (hσ : σ = 1 ∨ σ = -1) (hd : 0 ≤ d) (hγ : 0 < γ) :
    |v + σ * d / γ - h| ≤ |v - h| + d / γ := by
  have hdγ : 0 ≤ (d : ℝ) / γ := div_nonneg (by exact_mod_cast hd) hγ.le
  calc |v + σ * d / γ - h| = |(v - h) + σ * (d / γ)| := by ring_nf
    _ ≤ |v - h| + |σ * (d / γ)| := abs_add_le _ _
    _ = |v - h| + d / γ := by rcases hσ with rfl | rfl <;> simp [abs_of_nonneg hdγ]

/-- If `|v - h| < 1`, then either there is no home move (`ℓ = 0`) or `g` has the sign `σ`. -/
theorem floor_eq_zero_or_sign {v γ : ℝ} {h σ d : ℤ} (hσ : σ = 1 ∨ σ = -1) (hd : 0 ≤ d)
    (hγ : 0 < γ) (hgap : |v - h| < 1) :
    ⌊|v + σ * d / γ - h|⌋₊ = 0 ∨ 0 ≤ σ * (v + σ * d / γ - h) := by
  refine (Nat.eq_zero_or_pos _).imp id fun hpos => ?_
  have hone := le_abs'.1 (Nat.one_le_floor_iff _ |>.1 hpos)
  have hdγ : 0 ≤ (d : ℝ) / γ := div_nonneg (by exact_mod_cast hd) hγ.le
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hgap
  rcases hσ with rfl | rfl <;> push_cast at hone ⊢ <;> rcases hone with hone | hone <;>
    linarith [mul_div_assoc (-1 : ℝ) d γ, mul_div_assoc (1 : ℝ) d γ]

/-- Moving by `σℓ` towards `g`, if `g` has the sign `σ` or `ℓ = 0`, leaves the gap `|g| - ℓ`. -/
theorem abs_sub_sign_floor {g : ℝ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hsign : ⌊|g|⌋₊ = 0 ∨ 0 ≤ σ * g) : |g - σ * ⌊|g|⌋₊| = |g| - ⌊|g|⌋₊ := by
  have hfloor : (⌊|g|⌋₊ : ℝ) ≤ |g| := Nat.floor_le (abs_nonneg _)
  rcases hsign with h0 | hs
  · simp [h0]
  generalize ⌊|g|⌋₊ = ℓ at hfloor ⊢
  rcases hσ with rfl | rfl <;> push_cast at hs ⊢
  · rw [abs_of_nonneg (by linarith)] at hfloor ⊢
    rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith)] at hfloor ⊢
    rw [abs_of_nonpos (by linarith)]; ring

/-- **Rounding the home**, as arithmetic: if `|v - h| < 1` before the virtual home step
`v' = v + σd/γ`, then the home move length `ℓ = ⌊|v' - h|⌋` is at most `d`, and the moved home
`h + σℓ` trails `v'` by less than `1`. -/
theorem rounding {v γ : ℝ} {h σ d : ℤ} (hσ : σ = 1 ∨ σ = -1) (hd : 0 ≤ d) (hγ : 1 ≤ γ)
    (hgap : |v - h| < 1) :
    (⌊|v + σ * d / γ - h|⌋₊ : ℤ) ≤ d ∧
      |v + σ * d / γ - ((h + σ * ⌊|v + σ * d / γ - h|⌋₊ : ℤ) : ℝ)| < 1 := by
  set g := v + σ * d / γ - h
  have hle : |g| ≤ |v - h| + d / γ := gap_step_le hσ hd (by linarith)
  have hdγ : (d : ℝ) / γ ≤ d := div_le_self (by exact_mod_cast hd) hγ
  have hmove : v + σ * d / γ - ((h + σ * ⌊|g|⌋₊ : ℤ) : ℝ) = g - σ * ⌊|g|⌋₊ := by
    simp only [g]; push_cast; ring
  refine ⟨?_, ?_⟩
  · have : ((⌊|g|⌋₊ : ℤ) : ℝ) < 1 + d := by
      push_cast; linarith [Nat.floor_le (abs_nonneg g)]
    have : (⌊|g|⌋₊ : ℤ) < 1 + d := by exact_mod_cast this
    omega
  · rw [hmove, abs_sub_sign_floor hσ (floor_eq_zero_or_sign hσ hd (by linarith) hgap)]
    linarith [Nat.lt_floor_add_one |g|]

/-- The home move `ℓ` of a service shrinks the gap `|v - h|` by `ℓ`, after the virtual home step
grew it by at most `d/γ`. -/
theorem rounding_gap {v γ : ℝ} {h σ d : ℤ} (hσ : σ = 1 ∨ σ = -1) (hd : 0 ≤ d) (hγ : 0 < γ)
    (hgap : |v - h| < 1) :
    (⌊|v + σ * d / γ - h|⌋₊ : ℝ) + |v + σ * d / γ - ((h + σ * ⌊|v + σ * d / γ - h|⌋₊ : ℤ) : ℝ)|
      ≤ |v - h| + d / γ := by
  set g := v + σ * d / γ - h
  have hmove : v + σ * d / γ - ((h + σ * ⌊|g|⌋₊ : ℤ) : ℝ) = g - σ * ⌊|g|⌋₊ := by
    simp only [g]; push_cast; ring
  rw [hmove, abs_sub_sign_floor hσ (floor_eq_zero_or_sign hσ hd hγ hgap)]
  linarith [gap_step_le (v := v) (h := h) hσ hd hγ]

/-- The home moves by `ℓ` towards the virtual home, i.e. in direction `σ`: if `|v - h| < 1`
before the virtual home move `v' = v + σd/γ`, then `h + ℓ sgn(v' - h) = h + σℓ`. -/
theorem towards_eq_side {v γ : ℝ} {h σ d : ℤ} (hσ : σ = 1 ∨ σ = -1) (hd : 0 ≤ d) (hγ : 0 < γ)
    (hgap : |v - h| < 1) :
    (if (h : ℝ) ≤ v + σ * d / γ then h + (⌊|v + σ * d / γ - h|⌋₊ : ℤ)
      else h - (⌊|v + σ * d / γ - h|⌋₊ : ℤ)) = h + σ * ⌊|v + σ * d / γ - h|⌋₊ := by
  by_cases h0 : ⌊|v + σ * d / γ - h|⌋₊ = 0
  · simp [h0]
  have hs := (floor_eq_zero_or_sign hσ hd hγ hgap).resolve_left h0
  have hpos : 0 < ⌊|v + σ * d / γ - h|⌋₊ := Nat.pos_of_ne_zero h0
  have hone := le_abs'.1 (Nat.one_le_floor_iff _ |>.1 hpos)
  rcases hσ with rfl | rfl <;> push_cast at hs hone ⊢ <;> split_ifs with hle
  · ring
  · linarith
  · rcases hone with hone | hone <;> linarith
  · ring

end ServiceWithDelay.ReluctantSweeper
