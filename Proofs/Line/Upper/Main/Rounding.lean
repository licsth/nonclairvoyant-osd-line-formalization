import Proofs.Line.Upper.EventLoop.Rounding

/-!
# Rounding the home before an away service

Just before an away service, the comparator is within `d/γ + 1` of the home on the service's side.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

/-- **Rounding the home before an away service**, as arithmetic: if `|v - h| < 1` and `σ(o - v) < d/γ` just before
a service, then `σ(o - h) < d/γ + 1`; if moreover `σ(o - h) ≥ 1`, the service performs a home move,
i.e. `ℓ = ⌊|v + σd/γ - h|⌋ ≥ 1`. -/
theorem rounding_R3 {o v γ : ℝ} {h σ d : ℤ} (hσ : σ = 1 ∨ σ = -1) (hgap : |v - h| < 1)
    (hret : σ * (o - v) < d / γ) :
    σ * (o - h) < d / γ + 1 ∧ (1 ≤ σ * (o - h) → 1 ≤ ⌊|v + σ * d / γ - h|⌋₊) := by
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hgap
  refine ⟨?_, fun hone => Nat.le_floor ?_⟩
  · rcases hσ with rfl | rfl <;> push_cast at hret ⊢ <;> linarith
  · push_cast
    rw [mul_div_assoc]
    set q := (d : ℝ) / γ
    rcases hσ with rfl | rfl <;> push_cast at hret hone ⊢
    · rw [le_abs]; left; linarith
    · rw [le_abs]; right; linarith

end ServiceWithDelay.ReluctantSweeper
