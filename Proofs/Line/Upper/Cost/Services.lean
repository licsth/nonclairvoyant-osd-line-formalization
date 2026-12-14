import Proofs.Line.Upper.EventLoop.Run

/-!
# The services of ReluctantSweeper's run

The cost analysis sums over the services of the run. `services` lists them,
each as the state at its start and its time. Along the run:

* the moves only grow, by moves at times from now on (`run_moves_extend`);
* the move cost splits over the services: each service walks from the home through its stops
  (`pathLength_run`);
* a sum over the services of a quantity bounded by the change of a potential telescopes
  (`sum_services_le`).
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

/-- The services of the run with `fuel` actions from `state`: for each, the state at its start
and its time. -/
def services (input : Instance n) : ℕ → State n → List (State n × Time)
  | 0, _ => []
  | fuel + 1, state =>
      match nextAction? state with
      | none => []
      | some (.arrival request) => services input fuel (step input state (.arrival request))
      | some (.service time) => (state, time) :: services input fuel (step input state (.service time))

/-- The services of ReluctantSweeper's run on an instance. -/
abbrev allServices (input : Instance n) : List (State n × Time) :=
  services input (2 * input.requests.length) (initialState input)

/-! ## Unfolding one step -/

theorem run_succ_of_some {input : Instance n} {fuel : ℕ} {state : State n} {action : Action n}
    (h : nextAction? state = some action) :
    run input (fuel + 1) state = run input fuel (step input state action) := by
  simp [run, h]

theorem services_succ_arrival {input : Instance n} {fuel : ℕ} {state : State n} {request : Request n}
    (h : nextAction? state = some (.arrival request)) :
    services input (fuel + 1) state = services input fuel (step input state (.arrival request)) := by
  simp [services, h]

theorem services_succ_service {input : Instance n} {fuel : ℕ} {state : State n} {time : Time}
    (h : nextAction? state = some (.service time)) :
    services input (fuel + 1) state =
      (state, time) :: services input fuel (step input state (.service time)) := by
  simp [services, h]

theorem services_succ_none {input : Instance n} {fuel : ℕ} {state : State n}
    (h : nextAction? state = none) : services input (fuel + 1) state = [] := by
  simp [services, h]

theorem run_succ_none {input : Instance n} {fuel : ℕ} {state : State n}
    (h : nextAction? state = none) : run input (fuel + 1) state = state := by
  simp [run, h]

/-- An action does not go back in time. -/
theorem now_le_step {input : Instance n} {state : State n} (inv : Inv input state)
    {action : Action n}
    (h : nextAction? state = some action) : state.now ≤ (step input state action).now := by
  cases action with
  | arrival request =>
      obtain ⟨rest, hunseen, -⟩ := nextAction?_eq_arrival h
      exact inv.unseen_late request (by simp [hunseen])
  | service time => exact now_le_of_nextServiceTime? (nextAction?_eq_service h).1

/-! ## The moves grow -/

/-- The moves of an action: none for an arrival, the walk for a service. -/
theorem step_moves_extend {input : Instance n} {state : State n} {action : Action n}
    (h : nextAction? state = some action) :
    ∃ extra, (step input state action).moves = state.moves ++ extra ∧
      ∀ move ∈ extra, (step input state action).now ≤ move.time := by
  cases action with
  | arrival request => exact ⟨[], by simp [step], by simp⟩
  | service time =>
      refine ⟨serviceMoves input state time, rfl, ?_⟩
      intro move hmove
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hmove
      exact le_rfl

/-- The moves of the run extend the current moves by moves from now on. -/
theorem run_moves_extend (input : Instance n) :
    ∀ (fuel : ℕ) (state : State n), Inv input state →
      ∃ extra, (run input fuel state).moves = state.moves ++ extra ∧
        ∀ move ∈ extra, state.now ≤ move.time := by
  intro fuel
  induction fuel with
  | zero => intro state _; exact ⟨[], by simp [run], by simp⟩
  | succ fuel ih =>
      intro state inv
      cases h : nextAction? state with
      | none => exact ⟨[], by rw [run_succ_none h]; simp, by simp⟩
      | some action =>
          rw [run_succ_of_some h]
          obtain ⟨inv', -⟩ := inv_step inv h
          obtain ⟨extra, hextra, hlate⟩ := step_moves_extend (input := input) h
          obtain ⟨extra', hextra', hlate'⟩ := ih _ inv'
          have hnow := now_le_step inv h
          refine ⟨extra ++ extra', by rw [hextra', hextra, List.append_assoc], fun move hmove => ?_⟩
          rcases List.mem_append.1 hmove with hm | hm
          exacts [hnow.trans (hlate move hm), hnow.trans (hlate' move hm)]

/-- A visit by the moves so far, at a time up to now, is a visit by the final schedule. -/
theorem visits_run {input : Instance n} {fuel : ℕ} {state : State n} (inv : Inv input state)
    {t : Time} (ht : t ≤ state.now) {x : Fin n} (hvis : (state.schedule input).Visits t x) :
    (⟨input.start, (run input fuel state).moves⟩ : Schedule n).Visits t x := by
  obtain ⟨extra, hextra, hlate⟩ := run_moves_extend input fuel state inv
  rw [hextra]
  exact Schedule.visits_append (fun move hmove => ht.trans (hlate move hmove)) hvis

/-! ## The move cost splits over the services -/

/-- A path through `b` splits at `b`. -/
theorem pathLength_split (a b : ℝ) (rest : List ℝ) :
    ∀ init : List ℝ, pathLength (a :: (init ++ b :: rest)) =
      pathLength (a :: (init ++ [b])) + pathLength (b :: rest) := by
  intro init
  simpa using pathLength_cons_append a (init ++ [b]) rest

/-- The length of a service's walk, from the home through its stops. -/
def serviceMoveCost (service : State n × Time) : ℝ :=
  pathLength ((service.1.home : ℝ) :: (walk service.1 service.2).map (Int.cast : ℤ → ℝ))

section ServiceMoves

variable {input : Instance n} {state : State n}

/-- The moves of a service, as reals: the unit walk through its stops. -/
theorem map_coord_serviceMoves (t : Time) :
    (serviceMoves input state t).map (fun move => coord move.target) =
      (unitPath (index n state.home) ((walk state t).map (index n))).map (Nat.cast : ℕ → ℝ) := by
  unfold serviceMoves
  rw [List.map_map]
  refine List.map_congr_left fun k hk => ?_
  have hle := le_of_mem_unitPath (index_le state.home) (fun y hy => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy; exact index_le w) k hk
  simp [coord, point_val input hle]

theorem home_eq_index (inv : Inv input state) : (state.home : ℝ) = (index n state.home : ℕ) := by
  have := index_eq inv.home_nonneg inv.home_le
  exact_mod_cast this.symm

/-- The moves of a service are as long as its walk: a unit walk is as long as the path through
its stops. -/
theorem pathLength_serviceMoves (inv : Inv input state) (t : Time) :
    (pathLength ((state.home : ℝ) ::
      (serviceMoves input state t).map (fun move => coord move.target)) : ℝ) =
        serviceMoveCost (state, t) := by
  have hb := walk_bounds inv t
  rw [map_coord_serviceMoves, home_eq_index inv, ← List.map_cons, pathLength_unitPath, serviceMoveCost,
    home_eq_index inv, List.map_cons, List.map_map]
  congr 3
  refine List.map_congr_left fun w hw => ?_
  have := index_eq (hb w (List.mem_cons_of_mem _ hw)).1 (hb w (List.mem_cons_of_mem _ hw)).2
  simp only [Function.comp_apply]
  exact_mod_cast this

/-- The moves of a service end at the new home. -/
theorem getLastD_serviceMoves (inv : Inv input state) (t : Time) :
    ((serviceMoves input state t).map (fun move => coord move.target)).getLastD state.home =
      (nextHome state t : ℝ) := by
  obtain ⟨init, hinit⟩ := walk_eq_append state t
  have hb := nextHome_bounds inv t
  rw [map_coord_serviceMoves, home_eq_index inv, List.getLastD_map, getLastD_unitPath, hinit,
    List.map_append, List.map_singleton, List.getLastD_concat]
  exact_mod_cast index_eq hb.1 hb.2

end ServiceMoves

/-- The moves of the run extend the moves so far, and the path from the home through the new
moves has the total length of the services' walks. -/
theorem pathLength_run (input : Instance n) :
    ∀ (fuel : ℕ) (state : State n), Inv input state →
      ∃ extra, (run input fuel state).moves = state.moves ++ extra ∧
        (pathLength ((state.home : ℝ) :: extra.map (fun move => coord move.target)) : ℝ) =
          ((services input fuel state).map serviceMoveCost).sum := by
  intro fuel
  induction fuel with
  | zero => intro state _; exact ⟨[], by simp [run], by simp [services, pathLength]⟩
  | succ fuel ih =>
      intro state inv
      cases h : nextAction? state with
      | none => exact ⟨[], by rw [run_succ_none h]; simp, by simp [services_succ_none h, pathLength]⟩
      | some action =>
          rw [run_succ_of_some h]
          obtain ⟨inv', -⟩ := inv_step inv h
          obtain ⟨extra', hextra', hlen⟩ := ih _ inv'
          cases action with
          | arrival request =>
              refine ⟨extra', hextra', ?_⟩
              rw [services_succ_arrival h, ← hlen]
              rfl
          | service time =>
              refine ⟨serviceMoves input state time ++ extra',
                by rw [hextra', ← List.append_assoc]; rfl, ?_⟩
              rw [services_succ_service h, List.map_cons, List.sum_cons, ← hlen, List.map_append,
                coe_pathLength_cons_append, pathLength_serviceMoves inv, getLastD_serviceMoves inv]
              rfl

/-- **The move cost splits over the services**: on the uniform line, ReluctantSweeper travels exactly
the walks of its services. -/
theorem moveCost_schedule (input : Instance n) (hline : input.metric = uniformLine n) :
    ((schedule input).moveCost input : ℝ) = ((allServices input).map serviceMoveCost).sum := by
  obtain ⟨extra, hextra, hlen⟩ :=
    pathLength_run input (2 * input.requests.length) (initialState input) (inv_initial input)
  rw [← hlen, Line.moveCost_eq _ hline]
  simp only [schedule, hextra, List.map_cons, List.map_map]
  simp [initialState, Function.comp_def]

/-! ## Telescoping sums over the services -/

/-- A sum over the services of quantities bounded by the change of a potential, which arrivals
do not change, is bounded by the total change of the potential. -/
theorem sum_services_le {input : Instance n} (Φ : State n → ℝ) (f : State n × Time → ℝ)
    (harr : ∀ state request, Inv input state → nextAction? state = some (.arrival request) →
      Φ (step input state (.arrival request)) = Φ state)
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
              rwa [harr state request inv h] at this
          | service time =>
              rw [services_succ_service h, List.map_cons, List.sum_cons]
              have := hev state time inv h
              linarith

/-- A property of every state at the start of a service, which holds initially and which each
action preserves together with the invariants. -/
theorem services_forall {input : Instance n} (P : State n → Prop)
    (hstep : ∀ state action, Inv input state → P state → nextAction? state = some action →
      P (step input state action)) :
    ∀ (fuel : ℕ) (state : State n), Inv input state → P state →
      ∀ service ∈ services input fuel state, Inv input service.1 ∧ P service.1 ∧
        nextAction? service.1 = some (.service service.2) := by
  intro fuel
  induction fuel with
  | zero => intro state _ _; simp [services]
  | succ fuel ih =>
      intro state inv hP
      cases h : nextAction? state with
      | none => simp [services_succ_none h]
      | some action =>
          obtain ⟨inv', -⟩ := inv_step inv h
          have hP' := hstep state action inv hP h
          cases action with
          | arrival request =>
              rw [services_succ_arrival h]
              exact ih _ inv' hP'
          | service time =>
              rw [services_succ_service h]
              intro service hmem
              rcases List.mem_cons.1 hmem with rfl | hmem
              · exact ⟨inv, hP, h⟩
              · exact ih _ inv' hP' service hmem

end

end ServiceWithDelay.ReluctantSweeper
