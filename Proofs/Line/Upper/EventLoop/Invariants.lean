import Proofs.Line.Upper.EventLoop.Rounding
import Proofs.Line.Upper.EventLoop.Visits

/-!
# Invariants of ReluctantSweeper's service loop

`Inv` collects what holds after every action: the home is a point of the line that trails the
virtual home by less than `1`, no pending request is at the home, the moves are chronological and end at the home, and every request has not arrived,
is pending, or has been served. Every action preserves `Inv` and decreases the `measure`
`2 · #unseen + #pending`: an arrival removes an unseen request, a service serves its trigger.

A service serves every pending request its walk passes: the stops of the walk lie on the line
`[0, n - 1]`, and the server walks between them in unit steps, so it stops at every point in
between (`visits_of_passes`).
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

/-- Every request lies on the line `{0, …, n - 1}`. -/
theorem position_le (request : Request n) : (request.position : ℕ) ≤ n - 1 := val_le _

/-- The schedule made of the moves so far. -/
def State.schedule (input : Instance n) (state : State n) : Schedule n :=
  ⟨input.start, state.moves⟩

/-- The invariants of the service loop. -/
structure Inv (input : Instance n) (state : State n) : Prop where
  unseen_eq : ∃ k, state.unseen = input.requests.drop k
  unseen_late : ∀ request ∈ state.unseen, state.now ≤ request.arrival
  pending_arrived : ∀ request ∈ state.pending, request.arrival ≤ state.now
  /-- No pending request is at the home. -/
  pending_away : ∀ request ∈ state.pending, (request.position : ℤ) ≠ state.home
  home_nonneg : 0 ≤ state.home
  home_le : state.home ≤ (n - 1 : ℕ)
  /-- The home trails the virtual home by less than `1`. -/
  gap : |state.virtualHome - state.home| < 1
  moves_le : ∀ move ∈ state.moves, move.time ≤ state.now
  chronological : state.moves.Pairwise fun earlier later => earlier.time ≤ later.time
  last : ((((state.moves.map Move.target).getLastD input.start : Fin n) : ℕ) : ℤ) = state.home
  served : ∀ request ∈ input.requests, request ∈ state.unseen ∨ request ∈ state.pending ∨
    ∃ t, request.arrival ≤ t ∧ t ≤ state.now ∧
      (state.schedule input).Visits t request.position

/-- The number of actions still to come is at most `2 · #unseen + #pending`. -/
def measure (state : State n) : ℕ := 2 * state.unseen.length + state.pending.length

theorem inv_initial (input : Instance n) : Inv input (initialState input) where
  unseen_eq := ⟨0, rfl⟩
  unseen_late _ _ := bot_le
  pending_arrived _ h := by simp [initialState] at h
  pending_away _ h := by simp [initialState] at h
  home_nonneg := by simp [initialState]
  home_le := by simpa [initialState] using val_le input.start
  gap := by simp [initialState]
  moves_le _ h := by simp [initialState] at h
  chronological := by simp [initialState]
  last := by simp [initialState]
  served request h := Or.inl (by simpa [initialState] using h)

namespace Inv

variable {input : Instance n} {state : State n}

theorem unseen_pairwise (inv : Inv input state) :
    state.unseen.Pairwise fun earlier later => earlier.arrival ≤ later.arrival := by
  obtain ⟨k, hk⟩ := inv.unseen_eq
  rw [hk]
  exact input.chronological.sublist (List.drop_sublist _ _)

theorem mem_requests_of_unseen (inv : Inv input state) {request : Request n}
    (h : request ∈ state.unseen) : request ∈ input.requests := by
  obtain ⟨k, hk⟩ := inv.unseen_eq
  rw [hk] at h
  exact List.mem_of_mem_drop h

/-- The home is a stop of the server at every time from now on. -/
theorem visits_home (inv : Inv input state) {t : Time} (ht : state.now ≤ t) {x : Fin n}
    (hx : ((x : ℕ) : ℤ) = state.home) : (state.schedule input).Visits t x := by
  have := Schedule.lastTarget_mem_stopsAt (start := input.start) (t := t)
    fun move hmem => (inv.moves_le move hmem).trans ht
  have hlast := inv.last
  rw [show (state.moves.map Move.target).getLastD input.start = x from
    Fin.ext (by rw [← hx] at hlast; exact_mod_cast hlast)] at this
  exact Schedule.visits_iff_mem_stopsAt.mpr this

end Inv

/-! ## Arrivals -/

theorem inv_arrival {input : Instance n} {state : State n} (inv : Inv input state)
    {request : Request n} (h : nextAction? state = some (.arrival request)) :
    Inv input (step input state (.arrival request)) ∧
      measure (step input state (.arrival request)) < measure state := by
  obtain ⟨rest, hunseen, -⟩ := nextAction?_eq_arrival h
  have hpair := inv.unseen_pairwise
  rw [hunseen, List.pairwise_cons] at hpair
  have hnow : state.now ≤ request.arrival := inv.unseen_late request (by simp [hunseen])
  have hreq : request ∈ input.requests := inv.mem_requests_of_unseen (by simp [hunseen])
  -- the new pending requests: the old ones, and the arrived request unless it is at the home
  have hpend : ∀ other ∈ (step input state (.arrival request)).pending,
      other ∈ state.pending ∨ other = request ∧ (request.position : ℤ) ≠ state.home := by
    intro other hother
    simp only [step] at hother
    split_ifs at hother with hhome
    · exact Or.inl hother
    · simpa [hhome] using hother
  refine ⟨⟨?_, ?_, ?_, ?_, inv.home_nonneg, inv.home_le, inv.gap, ?_, inv.chronological,
    inv.last, ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := inv.unseen_eq
    refine ⟨k + 1, ?_⟩
    simp only [step, hunseen, List.tail_cons]
    rw [← List.tail_drop, ← hk, hunseen, List.tail_cons]
  · simp only [step, hunseen, List.tail_cons]
    exact hpair.1
  · intro other hother
    rcases hpend other hother with hold | ⟨rfl, -⟩
    exacts [(inv.pending_arrived other hold).trans hnow, le_rfl]
  · intro other hother
    rcases hpend other hother with hold | ⟨rfl, hhome⟩
    exacts [inv.pending_away other hold, hhome]
  · simp only [step]
    exact fun move hmem => (inv.moves_le move hmem).trans hnow
  · simp only [step]
    intro other hother
    rcases inv.served other hother with hun | hpend | ⟨t, hat, htnow, hvis⟩
    · rw [hunseen] at hun
      rcases List.mem_cons.1 hun with rfl | hrest
      · by_cases hhome : (other.position : ℤ) = state.home
        · exact Or.inr (Or.inr ⟨other.arrival, le_rfl, le_rfl, inv.visits_home hnow hhome⟩)
        · simp [hhome]
      · exact Or.inl (by simpa [hunseen] using hrest)
    · refine Or.inr (Or.inl ?_)
      split_ifs <;> simp [hpend]
    · exact Or.inr (Or.inr ⟨t, hat, htnow.trans hnow, hvis⟩)
  · simp only [measure, step, hunseen, List.tail_cons, List.length_cons]
    split_ifs <;> simp; omega

/-! ## Services -/

theorem index_le (x : ℤ) : index n x ≤ n - 1 := min_le_right _ _

/-- On the line, `index` is the identity. -/
theorem index_eq {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ (n - 1 : ℕ)) : ((index n x : ℕ) : ℤ) = x := by
  unfold index; omega

theorem point_val (input : Instance n) {k : ℕ} (hk : k ≤ n - 1) : (point input k : ℕ) = k := by
  simp [point, hk]

/-- The home moves in direction `σ`: `h' = h + σℓ`. -/
theorem nextHome_eq {input : Instance n} {state : State n} (inv : Inv input state) (t : Time) :
    nextHome state t = state.home + side state t * homeMoveLength state t := by
  have := towards_eq_side (v := state.virtualHome) (h := state.home) (d := critDist state t)
    (γ := reluctance n) (side_eq state t) (criticalDistance_nonneg _ _ _) (reluctance_pos n)
    inv.gap
  unfold nextHome homeMoveLength nextVirtualHome
  convert this using 2 <;> ring_nf

/-- The home move has length at most the critical distance `d`, and the home trails the
virtual home by less than `1` afterwards. -/
theorem homeMoveLength_le {input : Instance n} {state : State n} (inv : Inv input state)
    (t : Time) : (homeMoveLength state t : ℤ) ≤ critDist state t ∧
      |nextVirtualHome state t - nextHome state t| < 1 := by
  obtain ⟨h1, h2⟩ := rounding (v := state.virtualHome) (h := state.home)
    (d := critDist state t) (γ := reluctance n) (side_eq state t)
    (criticalDistance_nonneg _ _ _) (one_le_reluctance n) inv.gap
  refine ⟨h1, ?_⟩
  rw [nextHome_eq inv]
  unfold nextVirtualHome
  convert h2 using 3
  unfold homeMoveLength nextVirtualHome
  ring_nf

/-- The home after a service lies on the line: it moves towards the critical request, by at
most its distance. -/
theorem nextHome_bounds {input : Instance n} {state : State n} (inv : Inv input state)
    (t : Time) : 0 ≤ nextHome state t ∧ nextHome state t ≤ (n - 1 : ℕ) := by
  have hℓle : (homeMoveLength state t : ℤ) ≤ criticalDistance state (side state t) t :=
    (homeMoveLength_le inv t).1
  have h0 := inv.home_nonneg
  have hn := inv.home_le
  rw [nextHome_eq inv]
  rcases (criticalDistance_nonneg state (side state t) t).eq_or_lt with hd | hd
  · have : (homeMoveLength state t : ℤ) = 0 := by omega
    rw [this]; omega
  · obtain ⟨trigger, -, hoff⟩ := exists_trigger hd
    have hp := position_le trigger
    unfold sideDist at hoff
    rcases side_eq state t with hσ | hσ <;> rw [hσ] at hoff hℓle ⊢ <;> omega

/-- All stops of a service's walk lie on the line `[0, n - 1]`. -/
theorem walk_bounds {input : Instance n} {state : State n} (inv : Inv input state) (t : Time) :
    ∀ w ∈ state.home :: walk state t, 0 ≤ w ∧ w ≤ (n - 1 : ℕ) := by
  have hclip : ∀ x, 0 ≤ clip n x ∧ clip n x ≤ (n - 1 : ℕ) := fun x => by
    unfold clip; omega
  have hh := nextHome_bounds inv t
  have hhome : 0 ≤ state.home ∧ state.home ≤ (n - 1 : ℕ) := ⟨inv.home_nonneg, inv.home_le⟩
  intro w hw
  simp only [walk, sweeps, excursionEnd, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.not_mem_nil, or_false] at hw
  rcases hw with rfl | ((rfl | rfl) | ⟨k, -, rfl | rfl | rfl⟩) | rfl <;>
    first | exact hhome | exact hclip _ | exact hh

/-- A point passed by the walk of a service at time `t` is visited at `t`, by the schedule with
the service's moves: the walk is made in unit steps, and its stops lie on the line. -/
theorem visits_of_passes {input : Instance n} {state : State n} (inv : Inv input state)
    {t : Time} (ht : state.now ≤ t) {x : Fin n}
    (hpass : Passes (state.home :: walk state t) ((x : ℕ) : ℤ)) :
    (⟨input.start, state.moves ++ serviceMoves input state t⟩ : Schedule n).Visits t x := by
  obtain ⟨y, hy, z, hz, hmem⟩ := hpass
  have hb := walk_bounds inv t
  have hidx : ∀ w ∈ state.home :: walk state t,
      index n w ∈ index n state.home :: (walk state t).map (index n) := fun w hw => by
    rw [← List.map_cons]; exact List.mem_map_of_mem hw
  have hy' := index_eq (hb y hy).1 (hb y hy).2
  have hz' := index_eq (hb z hz).1 (hb z hz).2
  have hx : (x : ℕ) ∈ index n state.home ::
      unitPath (index n state.home) ((walk state t).map (index n)) := by
    rcases Set.mem_uIcc.1 hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_unitPath_of_between _ _ (hidx y hy) (hidx z hz) (by omega) (by omega)
    · exact mem_unitPath_of_between _ _ (hidx z hz) (hidx y hy) (by omega) (by omega)
  rcases List.mem_cons.1 hx with hhome | hpath
  · -- the home, where the server stands before the service
    refine Schedule.visits_append (fun move hmove => ?_) (inv.visits_home ht ?_)
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hmove; exact le_rfl
    · rw [hhome]; exact index_eq inv.home_nonneg inv.home_le
  · have hmove : (⟨t, x⟩ : Move n) ∈ serviceMoves input state t :=
      List.mem_map.2 ⟨x, hpath, by rw [Fin.ext (point_val input (val_le x))]⟩
    exact .inr ⟨_, List.mem_append_right _ hmove, rfl, rfl⟩

/-- The moves of a service end at the new home. -/
theorem last_service {input : Instance n} {state : State n} (inv : Inv input state) (t : Time) :
    (((((state.moves ++ serviceMoves input state t).map Move.target).getLastD input.start :
      Fin n) : ℕ) : ℤ) = nextHome state t := by
  have hprev : (state.moves.map Move.target).getLastD input.start =
      point input (index n state.home) := Fin.ext (by
    rw [point_val input (index_le _)]
    exact_mod_cast inv.last.trans (index_eq inv.home_nonneg inv.home_le).symm)
  obtain ⟨init, hinit⟩ := walk_eq_append state t
  have hb := nextHome_bounds inv t
  rw [List.map_append, getLastD_append, hprev, serviceMoves, List.map_map,
    show (Move.target ∘ fun k => (⟨t, point input k⟩ : Move n)) = point input from rfl,
    List.getLastD_map, getLastD_unitPath, hinit, List.map_append, List.map_singleton,
    List.getLastD_concat, point_val input (index_le _), index_eq hb.1 hb.2]

/-- The excursion of a service serves every pending request on its side within distance `2d`. -/
theorem passes_of_sideDist_le {input : Instance n} {state : State n} {time : Time}
    (inv : Inv input state) {request : Request n}
    (hpos : 0 < sideDist state (side state time) request)
    (hle : sideDist state (side state time) request ≤
      2 * criticalDistance state (side state time) time) :
    Passes (state.home :: walk state time) request.position := by
  refine ⟨state.home, List.mem_cons_self, _,
    List.mem_cons_of_mem _ (excursionEnd_mem_walk state time), ?_⟩
  have hp := position_le request
  have h0 := inv.home_nonneg
  have hn := inv.home_le
  have hd := criticalDistance_nonneg state (side state time) time
  unfold sideDist at hpos hle
  rw [Set.mem_uIcc]
  unfold excursionEnd clip critDist
  rcases side_eq state time with hσ | hσ <;> rw [hσ] at hpos hle hd ⊢ <;> omega

theorem inv_service {input : Instance n} {state : State n} (inv : Inv input state)
    {time : Time} (h : nextAction? state = some (.service time)) :
    Inv input (step input state (.service time)) ∧
      measure (step input state (.service time)) < measure state := by
  obtain ⟨hnext, hhead⟩ := nextAction?_eq_service h
  have hnow : state.now ≤ time := now_le_of_nextServiceTime? hnext
  have hfull := full_side hnext
  have hdpos := criticalDistance_pos_of_full hfull
  obtain ⟨trigger, htrigger, hoff⟩ := exists_trigger hdpos
  -- the service serves its trigger
  have hpass := passes_of_sideDist_le (input := input) (time := time) (request := trigger) inv (by omega)
    (by omega)
  set σ := side state time with hσdef
  set d := criticalDistance state σ time
  have hσ : σ = 1 ∨ σ = -1 := side_eq state time
  have hgap := (homeMoveLength_le inv time).2
  have hhome := nextHome_bounds inv time
  have hstep : step input state (.service time) = service input state time := rfl
  rw [hstep, service_eq]
  refine ⟨⟨inv.unseen_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- the next arrival comes after the service
    intro request hmem
    obtain ⟨first, rest, hfr⟩ : ∃ first rest, state.unseen = first :: rest := by
      cases hu : state.unseen with
      | nil => rw [hu] at hmem; cases hmem
      | cons first rest => exact ⟨first, rest, rfl⟩
    have hfirst : time < first.arrival := hhead first (by simp [hfr])
    have hpair := inv.unseen_pairwise
    rw [hfr, List.pairwise_cons] at hpair
    dsimp only at hmem ⊢
    rw [hfr] at hmem
    rcases List.mem_cons.1 hmem with rfl | hrest
    · exact hfirst.le
    · exact hfirst.le.trans (hpair.1 request hrest)
  · intro request hmem
    exact (inv.pending_arrived request (List.mem_of_mem_filter hmem)).trans hnow
  · -- the walk ends at the new home, so nothing is pending there
    intro request hmem heq
    simp only [List.mem_filter, decide_eq_true_eq] at hmem
    refine hmem.2 ⟨_, List.mem_cons_of_mem _ (nextHome_mem_walk state time), _,
      List.mem_cons_of_mem _ (nextHome_mem_walk state time), ?_⟩
    dsimp only at heq
    rw [heq]; simp
  · exact hhome.1
  · exact hhome.2
  · exact hgap
  · intro move hmem
    rcases List.mem_append.1 hmem with hold | hnew
    · exact (inv.moves_le move hold).trans hnow
    · obtain ⟨w, _, rfl⟩ := List.mem_map.1 hnew
      exact le_rfl
  · refine List.pairwise_append.2 ⟨inv.chronological, ?_, ?_⟩
    · exact List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => le_rfl)
    · intro old hold new hnew
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hnew
      exact (inv.moves_le old hold).trans hnow
  · exact last_service inv time
  · intro request hreq
    rcases inv.served request hreq with hun | hpend | ⟨t, hat, ht, hvis⟩
    · exact Or.inl hun
    · by_cases hp : Passes (state.home :: walk state time) request.position
      · refine Or.inr (Or.inr ⟨time, (inv.pending_arrived request hpend).trans hnow, le_rfl, ?_⟩)
        exact visits_of_passes inv hnow hp
      · exact Or.inr (Or.inl (List.mem_filter.2 ⟨hpend, by simpa using hp⟩))
    · refine Or.inr (Or.inr ⟨t, hat, ht.trans hnow, ?_⟩)
      refine Schedule.visits_append (fun move hmove => ?_) hvis
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hmove
      exact ht.trans hnow
  · simp only [measure]
    have : (state.pending.filter fun request =>
        ¬ Passes (state.home :: walk state time) request.position).length <
          state.pending.length :=
      List.length_filter_lt_length_iff_exists.2 ⟨trigger, htrigger, by simpa using hpass⟩
    omega

/-- Every action preserves the invariants and decreases the measure. -/
theorem inv_step {input : Instance n} {state : State n} (inv : Inv input state) {action : Action n}
    (h : nextAction? state = some action) :
    Inv input (step input state action) ∧ measure (step input state action) < measure state := by
  cases action with
  | arrival request => exact inv_arrival inv h
  | service time => exact inv_service inv h

end

end ServiceWithDelay.ReluctantSweeper
