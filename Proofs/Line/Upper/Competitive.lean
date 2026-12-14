import Proofs.Line.Upper.Main.MainLemma
import Proofs.Line.Upper.Ratio

/-!
# ReluctantSweeper is `6 (4γ + 12K + 1)`-competitive

On the uniform line, ReluctantSweeper costs at most `2 (4γ + 12K + 1) M_end` (`cost_le`), and
`M_end ≤ 3 OPT` (`virtualMotion_le`).
-/

namespace ServiceWithDelay.ReluctantSweeper

variable {n : ℕ}

/-- ReluctantSweeper costs at most `6 (4γ + 12K + 1)` times any feasible schedule on the uniform
line, with additive constant `0`. -/
theorem cost_le_ratio_mul (input : Instance n) (hline : input.metric = uniformLine n)
    (comparator : Schedule n) (feasible : comparator.Feasible input) :
    (schedule input).cost input ≤ ratio n * comparator.cost input := by
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, ratio_eq]
  have hpos : 0 ≤ 2 * (4 * reluctance n + 12 * scaleCount n + 1) := by
    have := reluctance_pos n; positivity
  calc ((schedule input).cost input : ℝ)
      ≤ 2 * (4 * reluctance n + 12 * scaleCount n + 1) * totalVirtualMotion input :=
        cost_le input hline
    _ ≤ 2 * (4 * reluctance n + 12 * scaleCount n + 1) * (3 * comparator.cost input) :=
        mul_le_mul_of_nonneg_left (virtualMotion_le input hline comparator feasible) hpos
    _ = _ := by ring

end ServiceWithDelay.ReluctantSweeper
