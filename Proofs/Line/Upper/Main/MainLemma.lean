import Proofs.Line.Upper.Main.Away

/-!
# The main lemma: the virtual home moves `O(OPT)`

`M_end ≤ 3 OPT` for every feasible comparator on the uniform line. The comparator stops only at
integer points: in the model of `Model/` it stops only at the points `0, …, n - 1` of the line.
The proof combines the bound on towards services (`Follow.lean`) with the bound on away services
(`Away.lean`).
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

/-- **Total virtual home motion**: on the uniform line, `M_end ≤ 3 OPT` for every feasible
comparator. With `M_tow ≤ OPT + M_away` and `M_away ≤ 84b/γ (OPT + M_end)` and `γ = 336b`:
`M_end = M_tow + M_away ≤ OPT + 2 M_away ≤ 3/2 OPT + 1/2 M_end`. -/
theorem virtualMotion_le (input : Instance n) (hline : input.metric = uniformLine n)
    (comparator : Schedule n) (feasible : comparator.Feasible input) :
    totalVirtualMotion input ≤ 3 * (comparator.cost input : ℝ) := by
  have htow := towardsMotion_le input hline feasible
  have hsplit := towardsMotion_add_awayMotion input comparator
  have haway := awayMotion_le input hline feasible
  have hγ : 84 * scaleBase n / reluctance n = 1 / 4 := by
    unfold reluctance
    have := scaleBase_pos n
    field_simp
    ring
  rw [hγ] at haway
  have hmove : (comparator.moveCost input : ℝ) ≤ comparator.cost input := by
    simp [Schedule.cost]
  linarith

end

end ServiceWithDelay.ReluctantSweeper
