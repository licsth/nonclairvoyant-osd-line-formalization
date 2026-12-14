import Proofs.Line.Upper.Competitive
import Proofs.Line.Upper.Ratio
import Proofs.Line.Upper.EventLoop.Nonclairvoyant
import Proofs.Basic.Online

/-!
# ReluctantSweeper on the uniform lines

ReluctantSweeper (`Algorithms/ReluctantSweeper.lean`) as an `Algorithm` for the uniform lines: its
schedule is feasible, it is nonclairvoyant, hence online, and on the uniform line with `n` points it
costs at most `ratio n = 6 (4γ + 12K + 1)` times any feasible schedule. The ratio is
`O(log n / log log n)` (`ratio_isBigO`, in `Ratio.lean`).
-/

namespace ServiceWithDelay.ReluctantSweeper

open Filter Asymptotics

noncomputable section

/-- **ReluctantSweeper**, as an `Algorithm` for the uniform lines. -/
def algorithm : Algorithm uniformLines where
  run := schedule
  feasible input _ := feasible_schedule input

/-- ReluctantSweeper is nonclairvoyant. -/
theorem nonclairvoyant : algorithm.Nonclairvoyant :=
  ⟨fun _ _ _ _ agree => schedule_upTo_eq agree⟩

theorem online : algorithm.Online := nonclairvoyant.online

/-- ReluctantSweeper costs at most `6 (4γ + 12K + 1)` times any feasible schedule on the uniform
line with `n` points. -/
theorem competitive : algorithm.Competitive ratio :=
  ⟨fun _ => 0, fun _ input hinput comparator feasible => by
    rw [add_zero]; exact cost_le_ratio_mul input hinput comparator feasible⟩

end

end ServiceWithDelay.ReluctantSweeper
