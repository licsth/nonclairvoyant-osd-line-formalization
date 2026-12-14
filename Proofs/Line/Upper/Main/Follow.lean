import Proofs.Line.Upper.Main.Comparator
import Proofs.Line.Upper.Cost.Reduction

/-!
# Towards services: the virtual home moves towards `OPT`

A service on side `σ` with distance `d` is a *towards service* if, just before it,
`σ(o - v) ≥ d/γ`, where `o = optPos S t` is the comparator's position after its walk at the
service's time `t` (the comparator walks before `ALG`'s services at the same time), and an
*away service* otherwise.

**Towards services**: `M_tow ≤ OPT_move + M_away`. This is the page-migration argument with
potential `|o - v|`. We telescope over the service loop the potential `Ψ = M(now) - |o(now) - v|`,
where `M(t)` is the distance the comparator has travelled by time `t`: an arrival does not
decrease it, a towards service raises it by at least `d/γ`, an away service lowers it by at most
`d/γ`.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

/-- The distance `d` of a service. -/
def serviceDist (service : State n × Time) : ℝ :=
  criticalDistance service.1 (side service.1 service.2) service.2

theorem virtualStep_eq (service : State n × Time) :
    virtualStep service = serviceDist service / reluctance n := rfl

theorem serviceDist_nonneg (service : State n × Time) : 0 ≤ serviceDist service := by
  unfold serviceDist; exact_mod_cast criticalDistance_nonneg _ _ _

/-- A service is a **towards service** if, just before it, the comparator is on its side at
distance at least `d/γ` from the virtual home: `σ(o - v) ≥ d/γ`. Otherwise it is an *away
service*. -/
def Towards (input : Instance n) (S : Schedule n) (service : State n × Time) : Prop :=
  virtualStep service ≤ side service.1 service.2 * (optPos S service.2 - service.1.virtualHome)

/-- `M_tow`: the virtual home motion of the towards services. -/
def towardsMotion (input : Instance n) (S : Schedule n) : ℝ :=
  (((allServices input).filter fun service => Towards input S service).map virtualStep).sum

/-- `M_away`: the virtual home motion of the away services. -/
def awayMotion (input : Instance n) (S : Schedule n) : ℝ :=
  (((allServices input).filter fun service => ¬ Towards input S service).map virtualStep).sum

/-- `M_end = M_tow + M_away`. -/
theorem towardsMotion_add_awayMotion (input : Instance n) (S : Schedule n) :
    towardsMotion input S + awayMotion input S = totalVirtualMotion input :=
  List.sum_map_filter_add_sum_map_filter_not _ _ _

theorem sum_ite_eq {α : Type*} (l : List α) (p : α → Prop) (g : α → ℝ) :
    (l.map fun a => if p a then g a else -g a).sum =
      ((l.filter fun a => p a).map g).sum - ((l.filter fun a => ¬ p a).map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases hp : p a <;> simp [hp, ih] <;> ring

/-- A variant of `sum_services_le` in which arrivals may raise the potential. -/
theorem sum_services_le_of_arrival_le {input : Instance n} (Φ : State n → ℝ) (f : State n × Time → ℝ)
    (harr : ∀ state request, Inv input state → nextAction? state = some (.arrival request) →
      Φ state ≤ Φ (step input state (.arrival request)))
    (hev : ∀ state time, Inv input state → nextAction? state = some (.service time) →
      f (state, time) ≤ Φ (step input state (.service time)) - Φ state) :
    ∀ (fuel : ℕ) (state : State n), Inv input state →
      ((services input fuel state).map f).sum ≤ Φ (run input fuel state) - Φ state := by
  intro fuel
  induction fuel with
  | zero => intro state _; simp [services, run]
  | succ fuel ih =>
      intro state inv
      cases h : nextAction? state with
      | none => simp [services_succ_none h, run_succ_none h]
      | some action =>
          rw [run_succ_of_some h]
          obtain ⟨inv', -⟩ := inv_step inv h
          have := ih _ inv'
          cases action with
          | arrival request =>
              rw [services_succ_arrival h]
              have := harr state request inv h
              linarith
          | service time =>
              rw [services_succ_service h, List.map_cons, List.sum_cons]
              have := hev state time inv h
              linarith

/-- The potential for towards services: the comparator's travel so far minus `|o - v|`. -/
def followPotential (S : Schedule n) (state : State n) : ℝ :=
  optTravel S state.now - |optPos S state.now - state.virtualHome|

/-- **Towards services**: `M_tow ≤ OPT_move + M_away`. -/
theorem towardsMotion_le (input : Instance n) (hline : input.metric = uniformLine n)
    {S : Schedule n} (feasible : S.Feasible input) :
    towardsMotion input S ≤ S.moveCost input + awayMotion input S := by
  have hsorted := feasible.chronological
  have key := sum_services_le_of_arrival_le (input := input) (followPotential S)
    (fun service => if Towards input S service then virtualStep service
      else -virtualStep service) ?_ ?_ (2 * input.requests.length) (initialState input)
    (inv_initial input)
  · rw [sum_ite_eq] at key
    have hfinal : followPotential S (finalState input) ≤ S.moveCost input := by
      unfold followPotential
      linarith [optTravel_le_moveCost hline hsorted (finalState input).now,
        abs_nonneg (optPos S (finalState input).now - (finalState input).virtualHome)]
    have hinit : 0 ≤ followPotential S (initialState input) := by
      unfold followPotential
      have := abs_optPos_sub_start_le S (initialState input).now
      rw [feasible.start] at this
      simp only [initialState] at this ⊢
      linarith
    unfold towardsMotion awayMotion
    linarith
  · intro state request inv h
    obtain ⟨rest, hunseen, -⟩ := nextAction?_eq_arrival h
    have hle : state.now ≤ request.arrival := inv.unseen_late request (by simp [hunseen])
    have hmove := abs_optPos_sub_le hsorted hle
    show optTravel S state.now - |optPos S state.now - state.virtualHome| ≤
      optTravel S request.arrival - |optPos S request.arrival - state.virtualHome|
    have := abs_sub_le (optPos S request.arrival) (optPos S state.now) state.virtualHome
    linarith
  · intro state time inv h
    have hle : state.now ≤ time := now_le_of_nextServiceTime? (nextAction?_eq_service h).1
    have hmove := abs_optPos_sub_le hsorted hle
    show _ ≤ optTravel S time - |optPos S time - nextVirtualHome state time| -
      (optTravel S state.now - |optPos S state.now - state.virtualHome|)
    have htri := abs_sub_le (optPos S time) (optPos S state.now) state.virtualHome
    have hstep : nextVirtualHome state time =
        state.virtualHome + side state time * virtualStep (state, time) := by
      simp only [nextVirtualHome, virtualStep]; ring
    rw [hstep]
    have hvs := virtualStep_nonneg (state, time)
    set vs := virtualStep (state, time)
    set o := optPos S time
    set v := state.virtualHome
    split_ifs with hfol
    · -- towards service: `v` steps by `d/γ ≤ σ(o - v)` towards `o`
      change vs ≤ (side state time : ℝ) * (o - v) at hfol
      have : |o - (v + side state time * vs)| = |o - v| - vs := by
        rcases side_eq state time with hσ | hσ <;> rw [hσ] at hfol ⊢ <;> push_cast at hfol ⊢
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
      linarith
    · have : |o - (v + side state time * vs)| ≤ |o - v| + vs := by
        have := abs_sub_le o v (v + side state time * vs)
        have hσ : |v - (v + side state time * vs)| = vs := by
          rcases side_eq state time with hσ | hσ <;> rw [hσ] <;>
            simp [abs_of_nonneg hvs]
        linarith
      linarith

end

end ServiceWithDelay.ReluctantSweeper
