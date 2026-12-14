import Model.Algorithms

/-!
# Nonclairvoyant algorithms are online
-/

namespace ServiceWithDelay

variable {n : ℕ} {spaces : MetricClass}

/-- Instances with the same requests up to time `t` are indistinguishable at time `t`. -/
theorem Instance.agreeUpTo_of_upTo_eq {first second : Instance n} {t : Time}
    (same : first.upTo t = second.upTo t) : first.AgreeUpTo second t where
  metric := by simpa [Instance.upTo] using congrArg Instance.metric same
  start := by simpa [Instance.upTo] using congrArg Instance.start same
  requests := by
    rw [same]
    exact List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Algorithm.Nonclairvoyant.online {algorithm : Algorithm spaces}
    (nonclairvoyant : algorithm.Nonclairvoyant) : algorithm.Online :=
  ⟨fun first second t mem same =>
    nonclairvoyant.observationDetermined first second t mem (Instance.agreeUpTo_of_upTo_eq same)⟩

end ServiceWithDelay
