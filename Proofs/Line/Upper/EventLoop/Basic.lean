import Proofs.Line.Upper.UnitWalk
import Proofs.Line.Upper.Parameters

/-!
# Basic facts about ReluctantSweeper's service loop

ReluctantSweeper runs on the uniform line with the `n` points `0, …, L`, where `L = n - 1` is the
length of the line. Requests lie at the naturals `r.position ≤ n - 1`, and the
home is an integer.

* the pieces of a service, named (`side`, `walk`, …), its moves (`serviceMoves`: the walk through
  the stops `walk`, in unit steps), and `service_eq`, which unfolds a service;
* the largest element `foldr max 0` of a list, used for the service distance;
* a side is full iff some pending request `r` on it has `dist_r ≤ Delay_σ(dist_r)`, and is then
  urgent;
* the set of times at which a side is full is closed, so the next service time is attained;
* while a request is pending away from the home, some side becomes full eventually, because
  delays are unbounded;
* what `nextAction?` returns.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

/-! ## The pieces of a service -/

/-- The side of a service at time `t`: `+1` if it is full, else `-1`. -/
def side (state : State n) (t : Time) : ℤ := if Full state 1 t then 1 else -1

/-- The critical distance `d` of a service at time `t`. -/
abbrev critDist (state : State n) (t : Time) : ℤ := criticalDistance state (side state t) t

/-- The virtual home after the virtual home move of a service at `t`. -/
def nextVirtualHome (state : State n) (t : Time) : ℝ :=
  state.virtualHome + side state t * critDist state t / reluctance n

/-- The length `ℓ` of the home move of a service at `t` (`0` if there is none). -/
def homeMoveLength (state : State n) (t : Time) : ℕ :=
  ⌊|nextVirtualHome state t - state.home|⌋₊

/-- The home after a service at `t`. -/
def nextHome (state : State n) (t : Time) : ℤ :=
  if (state.home : ℝ) ≤ nextVirtualHome state t then state.home + homeMoveLength state t
  else state.home - homeMoveLength state t

/-- The end `clip(h + 2σd)` of the excursion of a service at `t`. -/
def excursionEnd (state : State n) (t : Time) : ℤ :=
  clip n (state.home + 2 * side state t * critDist state t)

/-- The scales at which a service at `t` sweeps. -/
def serviceScales (state : State n) (t : Time) : List ℕ :=
  sweptScales n state.virtualMotion (critDist state t / reluctance n)

/-- The stops of the sweeps of a service at `t`. -/
def sweeps (state : State n) (t : Time) : List ℤ :=
  (serviceScales state t).flatMap fun k =>
    [clip n (state.home + sweepReach n k), clip n (state.home - sweepReach n k), state.home]

/-- The stops of the walk of a service at `t`, after the home. -/
def walk (state : State n) (t : Time) : List ℤ :=
  [excursionEnd state t, state.home] ++ sweeps state t ++ [nextHome state t]

/-- The moves of a service at `t`: its walk from the home, in unit steps. -/
def serviceMoves (input : Instance n) (state : State n) (t : Time) : List (Move n) :=
  (unitPath (index n state.home) ((walk state t).map (index n))).map
    fun k => ⟨t, point input k⟩

theorem service_eq (input : Instance n) (state : State n) (t : Time) :
    service input state t =
      { state with
        now := t
        home := nextHome state t
        virtualHome := nextVirtualHome state t
        virtualMotion := state.virtualMotion + critDist state t / reluctance n
        pending := state.pending.filter fun request =>
          ¬ Passes (state.home :: walk state t) request.position
        moves := state.moves ++ serviceMoves input state t } :=
  rfl

/-- A sweep reaches a nonnegative distance. -/
theorem sweepReach_nonneg (n k : ℕ) : 0 ≤ sweepReach n k :=
  Int.floor_nonneg.2 (by have := two_le_pow_scaleBase n k; linarith)

theorem side_eq (state : State n) (t : Time) : side state t = 1 ∨ side state t = -1 := by
  unfold side; split_ifs <;> simp

theorem home_mem_walk (state : State n) (t : Time) :
    state.home ∈ walk state t := by
  simp [walk]

theorem excursionEnd_mem_walk (state : State n) (t : Time) :
    excursionEnd state t ∈ walk state t := by
  simp [walk]

theorem nextHome_mem_walk (state : State n) (t : Time) :
    nextHome state t ∈ walk state t := by
  simp [walk]

/-- The walk of a service ends at the new home. -/
theorem walk_eq_append (state : State n) (t : Time) :
    ∃ init, walk state t = init ++ [nextHome state t] :=
  ⟨_, rfl⟩

/-! ## The largest element of a list -/

theorem foldr_max_nonneg (l : List ℤ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih => exact le_max_of_le_right ih

theorem le_foldr_max {l : List ℤ} {a : ℤ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
      rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih h)

theorem foldr_max_mem_of_pos {l : List ℤ} (h : 0 < l.foldr max 0) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
      simp only [List.foldr_cons] at h ⊢
      rcases max_choice b (l.foldr max 0) with hb | hb
      · rw [hb]; exact List.mem_cons_self
      · rw [hb] at h ⊢; exact List.mem_cons_of_mem _ (ih h)

/-! ## Weights and full sides -/

theorem delayWithin_nonneg (state : State n) (σ : ℤ) (t : Time) (x : ℝ) :
    0 ≤ delayWithin state σ t x :=
  List.sum_nonneg fun _ hmem => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hmem
    exact NNReal.coe_nonneg _

/-- The delay of a single pending request on side `σ` within `x` is at most `Delay_σ(x)`. -/
theorem delay_le_delayWithin {state : State n} {σ : ℤ} {t : Time} {x : ℝ} {request : Request n}
    (hmem : request ∈ state.pending) (hpos : 0 < sideDist state σ request)
    (hle : (sideDist state σ request : ℝ) ≤ x) :
    (request.delay (t - request.arrival) : ℝ) ≤ delayWithin state σ t x := by
  refine List.single_le_sum (fun _ hmem => ?_) _ (List.mem_map.2 ⟨request, ?_, rfl⟩)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hmem
    exact NNReal.coe_nonneg _
  · simp [List.mem_filter, hmem, hpos, hle]

/-- `Delay_σ(x)` only depends on which pending requests on side `σ` lie within `x`. -/
theorem delayWithin_congr {state : State n} {σ : ℤ} {t : Time} {x y : ℝ}
    (h : ∀ request ∈ state.pending, 0 < sideDist state σ request →
      ((sideDist state σ request : ℝ) ≤ x ↔ (sideDist state σ request : ℝ) ≤ y)) :
    delayWithin state σ t x = delayWithin state σ t y := by
  unfold delayWithin
  congr 2
  refine List.filter_congr fun request hmem => ?_
  by_cases hpos : 0 < sideDist state σ request
  · simp [hpos, h request hmem hpos]
  · simp [hpos]

/-- A side is full iff some pending request `r` on it has `dist_r ≤ Delay_σ(dist_r)`. -/
theorem full_iff {state : State n} {σ : ℤ} {t : Time} :
    Full state σ t ↔ ∃ request ∈ state.pending, 0 < sideDist state σ request ∧
      (sideDist state σ request : ℝ) ≤ delayWithin state σ t (sideDist state σ request) := by
  constructor
  · rintro ⟨x, hx, hle⟩
    -- the offsets of the pending requests on side `σ` within `x`; the largest one works
    set dists := ((state.pending.filter fun request =>
      0 < sideDist state σ request ∧ (sideDist state σ request : ℝ) ≤ x).map (sideDist state σ))
    have hdists : ∀ a ∈ dists, ∃ request ∈ state.pending, sideDist state σ request = a ∧
        0 < a ∧ (a : ℝ) ≤ x := by
      intro a ha
      obtain ⟨request, hmem, rfl⟩ := List.mem_map.1 ha
      simp only [List.mem_filter, decide_eq_true_eq] at hmem
      exact ⟨request, hmem.1, rfl, hmem.2⟩
    have hne : dists ≠ [] := by
      intro hnil
      have : delayWithin state σ t x = 0 := by
        unfold delayWithin
        rw [List.map_eq_nil_iff.1 hnil]; simp
      linarith
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil dists hne
    obtain ⟨_, _, _, hapos, _⟩ := hdists a ha
    have hmax_pos : 0 < dists.foldr max 0 := lt_of_lt_of_le hapos (le_foldr_max ha)
    obtain ⟨request, hmem, hoff, hpos, hlex⟩ := hdists _ (foldr_max_mem_of_pos hmax_pos)
    rw [← hoff] at hpos hlex
    refine ⟨request, hmem, hpos, ?_⟩
    have hsame : delayWithin state σ t (sideDist state σ request) = delayWithin state σ t x := by
      refine delayWithin_congr fun other hother hopos => ⟨fun h => h.trans hlex, fun h => ?_⟩
      rw [hoff]
      exact_mod_cast le_foldr_max (List.mem_map.2 ⟨other, by simp [hother, hopos, h], rfl⟩)
    rw [hsame]
    exact hlex.trans hle
  · rintro ⟨request, _, hpos, hle⟩
    exact ⟨_, by exact_mod_cast hpos, hle⟩

/-! ## The service distance -/

/-- The service distance is never negative. -/
theorem criticalDistance_nonneg (state : State n) (σ : ℤ) (t : Time) :
    0 ≤ criticalDistance state σ t :=
  foldr_max_nonneg _

/-- A positive service distance is the distance of an urgent pending request on side `σ`, the
trigger. -/
theorem exists_trigger {state : State n} {σ : ℤ} {t : Time} (h : 0 < criticalDistance state σ t) :
    ∃ request ∈ state.pending, sideDist state σ request = criticalDistance state σ t :=
  List.mem_map.1 (List.mem_filter.1 (foldr_max_mem_of_pos h)).1

/-- On a full side, the service distance is positive: the side contains an urgent request. -/
theorem criticalDistance_pos_of_full {state : State n} {σ : ℤ} {t : Time} (h : Full state σ t) :
    0 < criticalDistance state σ t := by
  obtain ⟨request, hmem, hpos, hle⟩ := full_iff.1 h
  refine lt_of_lt_of_le hpos (le_foldr_max ?_)
  refine List.mem_filter.2 ⟨List.mem_map.2 ⟨request, hmem, rfl⟩, ?_⟩
  have := delayWithin_nonneg state σ t (sideDist state σ request)
  simp only [decide_eq_true_eq]
  exact ⟨hpos, by linarith⟩

/-! ## The next service time is attained -/

theorem continuous_delayWithin (state : State n) (σ : ℤ) (x : ℝ) :
    Continuous fun t => delayWithin state σ t x := by
  unfold delayWithin
  exact continuous_list_sum _ fun request _ =>
    NNReal.continuous_coe.comp (request.delay_continuous.comp (continuous_id.sub continuous_const))

theorem isClosed_full (state : State n) (σ : ℤ) : IsClosed {t | Full state σ t} := by
  have : {t | Full state σ t} = ⋃ request ∈ {request | request ∈ state.pending},
      {t | 0 < sideDist state σ request ∧
        (sideDist state σ request : ℝ) ≤ delayWithin state σ t (sideDist state σ request)} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, full_iff, exists_prop]
  rw [this]
  refine Set.Finite.isClosed_biUnion state.pending.finite_toSet fun request _ => ?_
  by_cases hpos : 0 < sideDist state σ request
  · simpa [hpos] using isClosed_le continuous_const (continuous_delayWithin state σ _)
  · simp [hpos]

theorem isClosed_fullTimes (state : State n) : IsClosed (fullTimes state) :=
  (isClosed_le continuous_const continuous_id).inter
    ((isClosed_full state 1).union (isClosed_full state (-1)))

theorem nextServiceTime?_eq_some {state : State n} {time : Time}
    (h : nextServiceTime? state = some time) :
    time ∈ fullTimes state ∧ ∀ other ∈ fullTimes state, time ≤ other := by
  unfold nextServiceTime? at h
  split_ifs at h with hne
  cases h
  exact ⟨(isClosed_fullTimes state).csInf_mem hne (OrderBot.bddBelow _),
    fun other hother => csInf_le (OrderBot.bddBelow _) hother⟩

theorem nextServiceTime?_eq_none {state : State n} :
    nextServiceTime? state = none ↔ fullTimes state = ∅ := by
  unfold nextServiceTime?
  split_ifs with hne
  · exact ⟨fun h => (by cases h), fun h => absurd h (Set.nonempty_iff_ne_empty.1 hne)⟩
  · exact ⟨fun _ => Set.not_nonempty_iff_eq_empty.1 hne, fun _ => rfl⟩

/-- A service happens no earlier than now. -/
theorem now_le_of_nextServiceTime? {state : State n} {time : Time}
    (h : nextServiceTime? state = some time) : state.now ≤ time :=
  (nextServiceTime?_eq_some h).1.1

/-- The side of a service at its time is full. -/
theorem full_side {state : State n} {time : Time} (h : nextServiceTime? state = some time) :
    Full state (side state time) time := by
  unfold side
  split_ifs with h1
  exacts [h1, (nextServiceTime?_eq_some h).1.2.resolve_left h1]

/-! ## A pending request makes a side full eventually -/

/-- While a request is pending away from the home, some side becomes full eventually: its own
delay grows beyond its distance, as delays are unbounded. -/
theorem fullTimes_nonempty {state : State n} {request : Request n} (hmem : request ∈ state.pending)
    (hhome : (request.position : ℤ) ≠ state.home) : (fullTimes state).Nonempty := by
  -- the side of the request, and its distance
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ 0 < sideDist state σ request := by
    rcases lt_or_gt_of_ne hhome with hlt | hgt
    · exact ⟨-1, Or.inr rfl, by simp [sideDist]; omega⟩
    · exact ⟨1, Or.inl rfl, by simp [sideDist]; omega⟩
  obtain ⟨wait, hwait⟩ := request.delay_unbounded (sideDist state σ request).toNat
  set t := max state.now (request.arrival + wait)
  have hfull : Full state σ t := by
    refine full_iff.2 ⟨request, hmem, hpos, ?_⟩
    refine le_trans ?_ (delay_le_delayWithin hmem hpos le_rfl)
    have : ((sideDist state σ request).toNat : ℝ≥0) ≤ request.delay (t - request.arrival) :=
      hwait.trans (request.delay_mono (le_tsub_of_add_le_left (le_max_right _ _)))
    rw [← Int.toNat_of_nonneg hpos.le]
    exact_mod_cast this
  refine ⟨t, le_max_left _ _, ?_⟩
  rcases hσ with rfl | rfl
  · exact Or.inl hfull
  · exact Or.inr hfull

/-! ## The next action -/

theorem nextAction?_eq_none {state : State n} :
    nextAction? state = none ↔ state.unseen = [] ∧ nextServiceTime? state = none := by
  unfold nextAction?
  rcases state.unseen with _ | ⟨request, rest⟩ <;>
    rcases nextServiceTime? state with _ | time
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h.2)⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  · refine ⟨fun h => ?_, fun h => (by cases h.1)⟩
    dsimp only at h
    split_ifs at h

theorem nextAction?_eq_arrival {state : State n} {request : Request n}
    (h : nextAction? state = some (.arrival request)) :
    ∃ rest, state.unseen = request :: rest ∧
      ∀ time, nextServiceTime? state = some time → request.arrival ≤ time := by
  unfold nextAction? at h
  rcases hu : state.unseen with _ | ⟨first, rest⟩ <;>
    rcases he : nextServiceTime? state with _ | time <;> simp only [hu, he] at h
  · cases h
  · cases h
  · cases h; exact ⟨rest, rfl, fun _ h => by cases h⟩
  · split_ifs at h with hle
    · cases h
      exact ⟨rest, rfl, fun other h => by cases h; exact hle⟩
    · cases h

theorem nextAction?_eq_service {state : State n} {time : Time}
    (h : nextAction? state = some (.service time)) :
    nextServiceTime? state = some time ∧ ∀ request ∈ state.unseen.head?, time < request.arrival := by
  unfold nextAction? at h
  rcases hu : state.unseen with _ | ⟨first, rest⟩ <;>
    rcases he : nextServiceTime? state with _ | other <;> simp only [hu, he] at h
  · cases h
  · cases h; exact ⟨rfl, fun _ h => by cases h⟩
  · cases h
  · split_ifs at h with hle
    · cases h
    · cases h
      exact ⟨rfl, fun request hr => by
        cases hr; exact lt_of_not_ge hle⟩

end

end ServiceWithDelay.ReluctantSweeper
