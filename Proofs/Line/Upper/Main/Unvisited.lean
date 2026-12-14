import Proofs.Line.Upper.Main.Follow
import Proofs.Line.Upper.Cost.WeightInvariant

/-!
# Cores, witnesses, and unvisited services

The *core* `R_e` of a service `e` on side `σ` with distance `d` consists of the requests pending
on side `σ` at distance in `(d/4, d]` from the home, just before `e`. The excursion of `e` serves
all of it, so the cores of different services are disjoint: formally, all cores together form a
sub-multiset of the requests (`cores_subperm`), as the request list may contain copies.

A service is *visited* if the comparator visits the point of some request `r` of its core at a
time between `r`'s arrival and the service, inclusive: a visit at the service's time comes before the
service on the timeline. Otherwise the comparator serves every request of the core after the
service, and pays at least the core's delay, which is at least `d/4`.

**Unvisited services** (`unvisitedDistance_le`): they have total distance at most `4 OPT_delay`.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

/-- The **core** `R_e` of a service: the pending requests on its side at distance in `(d/4, d]`
from the home. -/
def core (service : State n × Time) : List (Request n) :=
  service.1.pending.filter fun request =>
    criticalDistance service.1 (side service.1 service.2) service.2 <
        4 * sideDist service.1 (side service.1 service.2) request ∧
      sideDist service.1 (side service.1 service.2) request ≤
        criticalDistance service.1 (side service.1 service.2) service.2

/-- The delay `w_r(t)` of a request at time `t`. -/
def delayAt (t : Time) (request : Request n) : ℝ := request.delay (t - request.arrival)

/-- The delay of the core of a service, at the service's time. -/
def coreDelay (service : State n × Time) : ℝ := ((core service).map (delayAt service.2)).sum

/-- The service is **visited**: the comparator visits the point of a request of its core at some
time between the request's arrival and the service. -/
def Visited (S : Schedule n) (service : State n × Time) : Prop :=
  ∃ request ∈ core service, ∃ τ, request.arrival ≤ τ ∧ τ ≤ service.2 ∧
    S.Visits τ request.position

/-! ## The core is heavy -/

/-- The trigger is urgent: `Delay_σ(d) ≥ d/2`. -/
theorem criticalDistance_le_two_delayWithin {state : State n} {σ : ℤ} {t : Time}
    (h : 0 < criticalDistance state σ t) :
    (criticalDistance state σ t : ℝ) ≤ 2 * delayWithin state σ t (criticalDistance state σ t) := by
  have := foldr_max_mem_of_pos h
  simp only [List.mem_filter, decide_eq_true_eq] at this
  exact this.2.2

/-- `Delay_σ(d) = Delay_σ(d/4) + delay of the core`. -/
theorem delayWithin_eq_add_coreDelay (state : State n) (t : Time) :
    delayWithin state (side state t) t (criticalDistance state (side state t) t) =
      delayWithin state (side state t) t ((criticalDistance state (side state t) t : ℝ) / 4) +
        coreDelay (state, t) := by
  unfold delayWithin coreDelay core
  set σ := side state t
  set d := criticalDistance state σ t
  rw [← sum_map_filter_add_not _ _ (fun request => decide (4 * sideDist state σ request ≤ d)),
    List.filter_filter, List.filter_filter]
  congr 3
  · refine List.filter_congr fun request _ => ?_
    have h4 : ((sideDist state σ request : ℝ) ≤ (d : ℝ) / 4) ↔ 4 * sideDist state σ request ≤ d := by
      rw [le_div_iff₀ (by norm_num), mul_comm]; norm_cast
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, h4, Int.cast_le]
    constructor <;> intro <;> omega
  · refine List.filter_congr fun request _ => ?_
    have := criticalDistance_nonneg state σ t
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_le, Int.cast_le]
    constructor <;> intro <;> omega

/-- **The core is heavy**: its delay is at least `d/4`, since `Delay_σ(d) ≥ d/2` (urgency of the
trigger) and `Delay_σ(d/4) ≤ d/4` (delay invariant). -/
theorem serviceDist_le_four_coreDelay {input : Instance n} {state : State n} {time : Time}
    (inv : Inv input state) (h : nextAction? state = some (.service time))
    (hb : DelayBounded state time) :
    serviceDist (state, time) ≤ 4 * coreDelay (state, time) := by
  obtain ⟨hσ, hdpos, -⟩ := service_basics inv h
  have hurgent := criticalDistance_le_two_delayWithin hdpos
  have hsplit := delayWithin_eq_add_coreDelay state time
  have hquarter := hb.le hσ (x := (criticalDistance state (side state time) time : ℝ) / 4)
    (by positivity)
  unfold serviceDist
  simp only at hurgent hsplit hquarter ⊢
  linarith

/-! ## The cores are disjoint -/

theorem subperm_sum_le {α : Type*} {l₁ l₂ : List α} (h : l₁.Subperm l₂) {g : α → ℝ}
    (hg : ∀ a ∈ l₂, 0 ≤ g a) : (l₁.map g).sum ≤ (l₂.map g).sum := by
  obtain ⟨l, hperm, hsub⟩ := h
  rw [← (hperm.map g).sum_eq]
  exact (hsub.map g).sum_le_sum (by simpa using hg)

/-- The core of a service, together with the requests the service leaves pending, is a
sub-multiset of the pending requests: the excursion serves the core. -/
theorem core_append_subperm {input : Instance n} {state : State n} {time : Time}
    (inv : Inv input state) :
    (core (state, time) ++ (step input state (.service time)).pending).Subperm state.pending := by
  set pass : Request n → Bool := fun request =>
    decide (Passes (state.home :: walk state time) request.position)
  have hpending : (step input state (.service time)).pending =
      state.pending.filter fun request => !pass request := by
    show state.pending.filter _ = _
    congr 1
  rw [hpending]
  refine List.Subperm.trans ?_ (List.filter_append_perm pass state.pending).subperm
  refine List.Subperm.append ?_ (List.Subperm.refl _)
  refine List.Sublist.subperm ?_
  have hcore : core (state, time) = (state.pending.filter pass).filter fun request =>
      criticalDistance state (side state time) time < 4 * sideDist state (side state time) request ∧
        sideDist state (side state time) request ≤ criticalDistance state (side state time) time := by
    unfold core
    rw [List.filter_filter]
    refine List.filter_congr fun request hmem => ?_
    have := criticalDistance_nonneg state (side state time) time
    by_cases hc : criticalDistance state (side state time) time <
        4 * sideDist state (side state time) request ∧
          sideDist state (side state time) request ≤ criticalDistance state (side state time) time
    · simp [hc, pass, passes_of_sideDist_le (time := time) (request := request) inv (by omega) (by omega)]
    · simp [hc]
  rw [hcore]
  exact List.filter_sublist

/-- **The cores are disjoint**: the cores of all services, together, form a sub-multiset of the
requests. -/
theorem cores_subperm (input : Instance n) :
    ∀ (fuel : ℕ) (state : State n) (acc : List (Request n)), Inv input state →
      (acc ++ state.pending ++ state.unseen).Subperm input.requests →
      (acc ++ (services input fuel state).flatMap core).Subperm input.requests := by
  intro fuel
  induction fuel with
  | zero =>
      intro state acc _ hsub
      simpa [services] using ((List.sublist_append_left _ _).trans
        (List.sublist_append_left _ _)).subperm.trans hsub
  | succ fuel ih =>
      intro state acc inv hsub
      cases h : nextAction? state with
      | none =>
          rw [services_succ_none h]
          simpa using ((List.sublist_append_left _ _).trans
            (List.sublist_append_left _ _)).subperm.trans hsub
      | some action =>
          have inv' := (inv_step inv h).1
          cases action with
          | arrival request =>
              rw [services_succ_arrival h]
              refine ih _ acc inv' (List.Subperm.trans ?_ hsub)
              obtain ⟨rest, hunseen, -⟩ := nextAction?_eq_arrival h
              show (acc ++ (if (request.position : ℤ) = state.home then state.pending
                else state.pending ++ [request]) ++ state.unseen.tail).Subperm _
              rw [hunseen, List.tail_cons]
              split_ifs
              · refine List.Sublist.subperm ?_
                simp only [List.append_assoc]
                exact List.Sublist.append_left (List.Sublist.append_left
                  (List.sublist_cons_self _ _) _) _
              · simp only [List.append_assoc, List.singleton_append]
                exact List.Subperm.refl _
          | service time =>
              rw [services_succ_service h, List.flatMap_cons, ← List.append_assoc]
              refine ih _ _ inv' (List.Subperm.trans ?_ hsub)
              have hunseen : (step input state (.service time)).unseen = state.unseen := rfl
              rw [hunseen]
              simp only [List.append_assoc]
              refine List.Subperm.append (List.Subperm.refl _) ?_
              rw [← List.append_assoc]
              exact List.Subperm.append (core_append_subperm (time := _) inv) (List.Subperm.refl _)

/-- A request of the core of an unvisited service is served by the comparator no earlier than the
service, so the comparator pays at least its delay at the service. -/
theorem delayAt_le_delay {input : Instance n} {S : Schedule n} (feasible : S.Feasible input)
    {request : Request n} (hmem : request ∈ input.requests) {t : Time}
    (hnot : ∀ τ, request.arrival ≤ τ → τ ≤ t → ¬ S.Visits τ request.position) :
    delayAt t request ≤ request.delay (S.serviceTime request - request.arrival) := by
  unfold delayAt
  have hne : {τ | request.arrival ≤ τ ∧ S.Visits τ request.position}.Nonempty :=
    feasible.served request hmem
  have hle : t ≤ S.serviceTime request :=
    le_csInf hne fun τ ⟨harr, hvis⟩ => le_of_not_ge fun hτ => hnot τ harr hτ hvis
  exact_mod_cast request.delay_mono (tsub_le_tsub_right hle _)

/-- **Unvisited services**: the unvisited services have total distance at most
`4 OPT_delay`. -/
theorem unvisitedDistance_le (input : Instance n) {S : Schedule n} (feasible : S.Feasible input) :
    (((allServices input).filter fun service => ¬ Visited S service).map serviceDist).sum ≤
      4 * (S.delayCost input : ℝ) := by
  set g : Request n → ℝ := fun request => request.delay (S.serviceTime request - request.arrival)
  have hg : ∀ request, 0 ≤ g request := fun _ => NNReal.coe_nonneg _
  have hsub := cores_subperm input (2 * input.requests.length) (initialState input) []
    (inv_initial input) (by simpa [initialState] using List.Subperm.refl _)
  simp only [List.nil_append] at hsub
  -- each unvisited service: `d ≤ 4 · delay of the core ≤ 4 · OPT's delay for the core`
  have hstep : ∀ service ∈ (allServices input).filter fun service => ¬ Visited S service,
      serviceDist service ≤ 4 * ((core service).map g).sum := by
    intro service hmem
    obtain ⟨hmem, hnv⟩ := List.mem_filter.1 hmem
    simp only [decide_eq_true_eq] at hnv
    obtain ⟨inv, h, hb⟩ := delayBounded_services input (inv_initial input)
      (delayBounded_initial input) service hmem
    have := serviceDist_le_four_coreDelay inv h hb
    have hcore : coreDelay service ≤ ((core service).map g).sum := by
      unfold coreDelay
      refine sum_map_le_sum_map fun request hr => delayAt_le_delay feasible ?_ ?_
      · exact hsub.subset (List.mem_flatMap.2 ⟨service, hmem, hr⟩)
      · intro τ harr hτ hvis
        exact hnv ⟨request, hr, τ, harr, hτ, hvis⟩
    linarith
  calc (((allServices input).filter fun service => ¬ Visited S service).map serviceDist).sum
      ≤ (((allServices input).filter fun service => ¬ Visited S service).map
          fun service => 4 * ((core service).map g).sum).sum := sum_map_le_sum_map hstep
    _ ≤ ((allServices input).map fun service => 4 * ((core service).map g).sum).sum := by
        refine ((List.filter_sublist).map _).sum_le_sum fun x hx => ?_
        obtain ⟨service, -, rfl⟩ := List.mem_map.1 hx
        exact mul_nonneg (by norm_num) (List.sum_nonneg (by simp [hg]))
    _ = 4 * (((allServices input).flatMap core).map g).sum := by
        rw [sum_map_flatMap, List.sum_map_mul_left]
    _ ≤ 4 * ((input.requests).map g).sum := by
        gcongr
        exact subperm_sum_le hsub fun r _ => hg r
    _ = 4 * (S.delayCost input : ℝ) := by
        unfold Schedule.delayCost
        rw [NNReal.coe_list_sum, List.map_map]
        rfl

end

end ServiceWithDelay.ReluctantSweeper
