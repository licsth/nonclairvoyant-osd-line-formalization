import Proofs.Line.Upper.Cost.WeightInvariant

/-!
# The cost of a service, and ReluctantSweeper's delay

For a service, with home `h`, excursion end `c = clip(h + 2σd)` and sweep ends
`lo_k = clip(h - ⌊3b^(k+1)⌋)`, `hi_k = clip(h + ⌊3b^(k+1)⌋)` for the swept scales `k`:

* its walk has length `2|c - h| + 2(A + B) + ℓ` (`serviceMoveCost_eq`), where `A = Σ (h - lo_k)` and
  `B = Σ (hi_k - h)` are how far the sweeps reach below and above the home;
* the requests it serves have total delay at most `|c - h| + A + B`, half the cost of excursion
  and sweeps (`servedDelay_le`): all its stops lie in `[h - a, h + b]` with
  `a + b = |c - h| + A + B`, and the delay there is at most `a + b` by the delay invariant;
* every request is charged, as a list entry, to the service that serves it or costs `0`
  (`delaySum_le`), so the delay cost is at most the total delay the services serve.

We bound the delay that the whole service serves at once, rather than piece by piece.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

theorem sum_map_le_sum_map {α : Type*} {l : List α} {f g : α → ℝ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum :=
  List.sum_le_sum h

theorem single_le_sum_map {α : Type*} {l : List α} {f : α → ℤ} (hf : ∀ a ∈ l, 0 ≤ f a) {a : α}
    (ha : a ∈ l) : f a ≤ (l.map f).sum :=
  List.single_le_sum (by simpa using hf) _ (List.mem_map_of_mem ha)

theorem sum_map_nonneg {α : Type*} {l : List α} {f : α → ℤ} (hf : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ (l.map f).sum :=
  List.sum_nonneg (by simpa using hf)

theorem cast_sum_map {α : Type*} (l : List α) (f : α → ℤ) :
    (((l.map f).sum : ℤ) : ℝ) = (l.map fun a => (f a : ℝ)).sum := by
  induction l <;> simp [*]

/-! ## The pieces of a service -/

/-- The lower end `clip(h - ⌊3b^(k+1)⌋)` of the sweep at scale `k`. -/
def sweepLow (state : State n) (k : ℕ) : ℤ := clip n (state.home - sweepReach n k)

/-- The upper end `clip(h + ⌊3b^(k+1)⌋)` of the sweep at scale `k`. -/
def sweepHigh (state : State n) (k : ℕ) : ℤ := clip n (state.home + sweepReach n k)

/-- `A = Σ (h - lo_k)`: how far the sweeps of a service reach below the home, summed. -/
def sweepReachBelow (state : State n) (t : Time) : ℤ :=
  ((serviceScales state t).map fun k => state.home - sweepLow state k).sum

/-- `B = Σ (hi_k - h)`: how far the sweeps of a service reach above the home, summed. -/
def sweepReachAbove (state : State n) (t : Time) : ℤ :=
  ((serviceScales state t).map fun k => sweepHigh state k - state.home).sum

/-- The delay that a service at `t` serves: the total delay at `t` of the pending requests its
walk passes. -/
def servedDelay (service : State n × Time) : ℝ :=
  ((service.1.pending.filter fun request =>
      decide (Passes (service.1.home :: walk service.1 service.2) request.position)).map
    fun request => (request.delay (service.2 - request.arrival) : ℝ)).sum

theorem sweepLow_le {input : Instance n} {state : State n} (inv : Inv input state) (k : ℕ) :
    sweepLow state k ≤ state.home ∧ state.home - sweepLow state k ≤ sweepReach n k := by
  have h0 := inv.home_nonneg
  have hn := inv.home_le
  have := sweepReach_nonneg n k
  unfold sweepLow clip
  constructor <;> omega

theorem le_sweepHigh {input : Instance n} {state : State n} (inv : Inv input state) (k : ℕ) :
    state.home ≤ sweepHigh state k ∧ sweepHigh state k - state.home ≤ sweepReach n k := by
  have h0 := inv.home_nonneg
  have hn := inv.home_le
  have := sweepReach_nonneg n k
  unfold sweepHigh clip
  constructor <;> omega

theorem sweepReachBelow_nonneg {input : Instance n} {state : State n} (inv : Inv input state)
    (t : Time) : 0 ≤ sweepReachBelow state t :=
  sum_map_nonneg fun k _ => by have := (sweepLow_le inv k).1; omega

theorem sweepReachAbove_nonneg {input : Instance n} {state : State n} (inv : Inv input state)
    (t : Time) : 0 ≤ sweepReachAbove state t :=
  sum_map_nonneg fun k _ => by have := (le_sweepHigh inv k).1; omega

/-- `A + B ≤ Σ 2⌊3b^(k+1)⌋` over the swept scales. -/
theorem sweepReach_le {input : Instance n} {state : State n} (inv : Inv input state) (t : Time) :
    sweepReachBelow state t + sweepReachAbove state t ≤
      ((serviceScales state t).map fun k => 2 * sweepReach n k).sum := by
  unfold sweepReachBelow sweepReachAbove
  rw [← List.sum_map_add]
  refine List.sum_le_sum fun k _ => ?_
  have := (sweepLow_le inv k).2
  have := (le_sweepHigh inv k).2
  linarith

/-! ## The length of a service's walk -/

/-- The sweeps, and then a last stop `h'`. -/
theorem pathLength_sweeps (state : State n) (h' : ℝ) :
    ∀ ks : List ℕ,
      (pathLength ((state.home : ℝ) :: (((ks.flatMap fun k =>
        [clip n (state.home + sweepReach n k), clip n (state.home - sweepReach n k),
          state.home]).map (Int.cast : ℤ → ℝ)) ++ [h'])) : ℝ) =
        (ks.map fun k => |(state.home : ℝ) - sweepHigh state k| +
          |(sweepHigh state k : ℝ) - sweepLow state k| +
          |(sweepLow state k : ℝ) - state.home|).sum + |(state.home : ℝ) - h'| := by
  intro ks
  induction ks with
  | nil => simp [pathLength, Real.dist_eq]
  | cons k ks ih =>
      simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append,
        List.sum_cons]
      rw [coe_pathLength_cons_cons, coe_pathLength_cons_cons, coe_pathLength_cons_cons]
      rw [ih]
      unfold sweepLow sweepHigh
      ring

/-- **The length of a service's walk**: `2|c - h| + 2(A + B) + ℓ`, where `c` is the end of its
excursion. -/
theorem serviceMoveCost_eq {input : Instance n} {state : State n} {time : Time}
    (inv : Inv input state) (h : nextAction? state = some (.service time)) :
    serviceMoveCost (state, time) =
      2 * |(excursionEnd state time : ℝ) - state.home| +
        2 * (sweepReachBelow state time + sweepReachAbove state time : ℤ) +
        homeMoveLength state time := by
  obtain ⟨hσ, -, -⟩ := service_basics inv h
  unfold serviceMoveCost
  simp only [walk, List.map_cons, List.cons_append, List.nil_append, List.map_append,
    List.map_singleton]
  rw [coe_pathLength_cons_cons, coe_pathLength_cons_cons]
  unfold sweeps
  rw [show ((nextHome state time : ℝ) :: List.map (Int.cast : ℤ → ℝ) []) =
    [(nextHome state time : ℝ)] from rfl, pathLength_sweeps]
  have hsum : ∀ k, |(state.home : ℝ) - sweepHigh state k| +
      |(sweepHigh state k : ℝ) - sweepLow state k| +
      |(sweepLow state k : ℝ) - state.home| =
      2 * ((state.home - sweepLow state k : ℤ) : ℝ) +
        2 * ((sweepHigh state k - state.home : ℤ) : ℝ) := by
    intro k
    have h1 := (sweepLow_le inv k).1
    have h2 := (le_sweepHigh inv k).1
    have h1' : (sweepLow state k : ℝ) ≤ state.home := by exact_mod_cast h1
    have h2' : (state.home : ℝ) ≤ sweepHigh state k := by exact_mod_cast h2
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonpos (by linarith)]
    push_cast; ring
  simp only [hsum]
  have hhome : |(state.home : ℝ) - ((nextHome state time : ℤ) : ℝ)| =
      homeMoveLength state time := by
    rw [nextHome_eq inv]
    rcases hσ with hσ | hσ <;> rw [hσ] <;> push_cast <;> simp
  rw [hhome]
  unfold sweepReachBelow sweepReachAbove
  rw [Int.cast_add, cast_sum_map, cast_sum_map, List.sum_map_add, List.sum_map_mul_left,
    List.sum_map_mul_left, abs_sub_comm]
  ring

/-! ## The delay a service serves -/

/-- All stops of a service lie in `[h - a, h + b]`, where `a = A + max (h - c) 0` and
`b = B + max (c - h) 0`. -/
theorem stops_mem {input : Instance n} {state : State n} {time : Time} (inv : Inv input state)
    (h : nextAction? state = some (.service time)) {y : ℤ}
    (hy : y ∈ state.home :: walk state time) :
    state.home - (sweepReachBelow state time +
        max (state.home - excursionEnd state time) 0) ≤ y ∧
      y ≤ state.home + (sweepReachAbove state time +
        max (excursionEnd state time - state.home) 0) := by
  obtain ⟨hσ, hdpos, hℓd⟩ := service_basics inv h
  obtain ⟨inv', -⟩ := inv_step inv h
  have hA := sweepReachBelow_nonneg inv time
  have hB := sweepReachAbove_nonneg inv time
  have h0 := inv.home_nonneg
  have hn := inv.home_le
  -- the new home lies between the home and the end of the excursion
  have h0' : 0 ≤ nextHome state time := inv'.home_nonneg
  have hn' : nextHome state time ≤ (n - 1 : ℕ) := inv'.home_le
  simp only [walk, List.cons_append, List.nil_append, List.mem_cons] at hy
  rcases hy with rfl | rfl | rfl | hy
  · omega
  · omega
  · omega
  · rcases List.mem_append.1 hy with hy | hy
    · unfold sweeps at hy
      obtain ⟨k, hk, hy⟩ := List.mem_flatMap.1 hy
      have hlow := single_le_sum_map (f := fun k => state.home - sweepLow state k)
        (fun k _ => by have := (sweepLow_le inv k).1; omega) hk
      have hhigh := single_le_sum_map (f := fun k => sweepHigh state k - state.home)
        (fun k _ => by have := (le_sweepHigh inv k).1; omega) hk
      have := (sweepLow_le inv k).1
      have := (le_sweepHigh inv k).1
      unfold sweepReachBelow sweepReachAbove
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      unfold sweepLow sweepHigh at *
      rcases hy with rfl | rfl | rfl <;> omega
    · rw [List.mem_singleton] at hy
      subst hy
      rw [nextHome_eq inv] at h0' hn' ⊢
      unfold excursionEnd clip critDist
      rcases hσ with hσ | hσ <;> rw [hσ] at hℓd hdpos h0' hn' ⊢ <;> omega

/-- **Served delay**, for one service: it serves delay at most `|c - h| + A + B`, half the
cost of its excursion and sweeps. -/
theorem servedDelay_le {input : Instance n} {state : State n} {time : Time} (inv : Inv input state)
    (h : nextAction? state = some (.service time)) (hb : DelayBounded state time) :
    servedDelay (state, time) ≤
      |(excursionEnd state time : ℝ) - state.home| +
        (sweepReachBelow state time + sweepReachAbove state time : ℤ) := by
  set a := sweepReachBelow state time + max (state.home - excursionEnd state time) 0
  set b := sweepReachAbove state time + max (excursionEnd state time - state.home) 0
  have hA := sweepReachBelow_nonneg inv time
  have hB := sweepReachAbove_nonneg inv time
  have ha : 0 ≤ a := by omega
  have hb' : 0 ≤ b := by omega
  have hsplit : servedDelay (state, time) ≤
      delayWithin state (-1) time a + delayWithin state 1 time b := by
    unfold servedDelay delayWithin
    refine sum_map_filter_le_add (fun _ _ => NNReal.coe_nonneg _) fun request hmem hpass => ?_
    simp only [decide_eq_true_eq] at hpass ⊢
    obtain ⟨y, hy, z, hz, hyz⟩ := hpass
    have hy' := stops_mem inv h hy
    have hz' := stops_mem inv h hz
    have haway := inv.pending_away request hmem
    rw [Set.mem_uIcc] at hyz
    unfold sideDist
    by_cases hlt : (request.position : ℤ) < state.home
    · left
      refine ⟨by omega, ?_⟩
      have : -1 * ((request.position : ℤ) - state.home) ≤ a := by omega
      exact_mod_cast this
    · right
      refine ⟨by omega, ?_⟩
      have : 1 * ((request.position : ℤ) - state.home) ≤ b := by omega
      exact_mod_cast this
  have hwa := hb.le (σ := -1) (Or.inr rfl) (x := a) (by exact_mod_cast ha)
  have hwb := hb.le (σ := 1) (Or.inl rfl) (x := b) (by exact_mod_cast hb')
  have hab : a + b = |excursionEnd state time - state.home| +
      (sweepReachBelow state time + sweepReachAbove state time) := by
    rcases le_total (excursionEnd state time) state.home with hc | hc
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have hab' : ((a : ℤ) : ℝ) + ((b : ℤ) : ℝ) = |(excursionEnd state time : ℝ) - state.home| +
      ((sweepReachBelow state time + sweepReachAbove state time : ℤ) : ℝ) := by
    exact_mod_cast hab
  linarith

/-! ## Every request is charged to the service that serves it -/

/-- The delay a request costs in the final schedule. -/
abbrev finalDelay (input : Instance n) (fuel : ℕ) (state : State n) (request : Request n) : ℝ :=
  request.delay
    ((⟨input.start, (run input fuel state).moves⟩ : Schedule n).serviceTime request -
      request.arrival)

/-- A request visited at time `t ≥` its arrival costs at most its delay at `t`. -/
theorem delay_serviceTime_le {schedule : Schedule n} {request : Request n} {t : Time}
    (hat : request.arrival ≤ t) (hvis : schedule.Visits t request.position) :
    request.delay (schedule.serviceTime request - request.arrival) ≤
      request.delay (t - request.arrival) := by
  refine request.delay_mono (tsub_le_tsub_right ?_ _)
  exact csInf_le (OrderBot.bddBelow _) ⟨hat, hvis⟩

/-- **The delay is charged to the services**: the requests not
served yet cost at most the delay that the remaining services serve. A request that arrives at
the home costs `0`. Sums are over list entries, so equal requests are counted separately. -/
theorem delaySum_le (input : Instance n) :
    ∀ (fuel : ℕ) (state : State n), Inv input state → measure state ≤ fuel →
      ((state.unseen ++ state.pending).map (finalDelay input fuel state)).sum ≤
        ((services input fuel state).map servedDelay).sum := by
  intro fuel
  induction fuel with
  | zero =>
      intro state _ hmeasure
      obtain ⟨hunseen, hpending⟩ : state.unseen = [] ∧ state.pending = [] := by
        simpa [measure] using hmeasure
      simp [hunseen, hpending, services]
  | succ fuel ih =>
      intro state inv hmeasure
      cases h : nextAction? state with
      | none =>
          obtain ⟨hunseen, hpending⟩ := done_of_none inv h
          simp [hunseen, hpending, services_succ_none h]
      | some action =>
          obtain ⟨inv', hlt⟩ := inv_step inv h
          have hrun := run_succ_of_some (input := input) (fuel := fuel) h
          have ih' := ih _ inv' (by omega)
          have hfd : finalDelay input (fuel + 1) state =
              finalDelay input fuel (step input state action) := by
            funext request; unfold finalDelay; rw [hrun]
          rw [hfd]
          cases action with
          | arrival request =>
              rw [services_succ_arrival h]
              refine le_trans (le_of_eq ?_) ih'
              obtain ⟨rest, hunseen, -⟩ := nextAction?_eq_arrival h
              have hunseen' : (step input state (.arrival request)).unseen = rest := by
                simp [step, hunseen]
              rw [hunseen, hunseen']
              by_cases hhome : (request.position : ℤ) = state.home
              · -- served on arrival, at cost `0`
                have hpend : (step input state (.arrival request)).pending = state.pending := by
                  simp [step, hhome]
                have hzero : finalDelay input fuel (step input state (.arrival request))
                    request = 0 := by
                  have hvis : ((step input state (.arrival request)).schedule input).Visits
                      request.arrival request.position := inv'.visits_home le_rfl hhome
                  have hvis' := visits_run (fuel := fuel) inv' le_rfl hvis
                  have := delay_serviceTime_le le_rfl hvis'
                  simp only [tsub_self, request.delay_zero, nonpos_iff_eq_zero] at this
                  simp [finalDelay, this]
                rw [hpend]
                simp [hzero]
              · have hpend : (step input state (.arrival request)).pending =
                    state.pending ++ [request] := by
                  simp [step, hhome]
                rw [hpend]
                simp only [List.cons_append, List.map_cons, List.sum_cons, List.map_append,
                  List.sum_append, List.map_nil, List.sum_nil]
                ring
          | service time =>
              rw [services_succ_service h, List.map_cons, List.sum_cons]
              obtain ⟨hnext, -⟩ := nextAction?_eq_service h
              have hnow := now_le_of_nextServiceTime? hnext
              set pass : Request n → Bool := fun request =>
                decide (Passes (state.home :: walk state time) request.position)
              have hpend : (step input state (.service time)).pending =
                  state.pending.filter fun request => !pass request := by
                simp [step, service_eq, pass]
              have hunseen : (step input state (.service time)).unseen = state.unseen := rfl
              rw [hpend, hunseen] at ih'
              -- the requests the service serves cost at most their delay now
              have hserved : ((state.pending.filter pass).map
                  (finalDelay input fuel (step input state (.service time)))).sum ≤
                  servedDelay (state, time) := by
                unfold servedDelay
                refine sum_map_le_sum_map fun request hmem => ?_
                obtain ⟨hmem, hp⟩ := List.mem_filter.1 hmem
                have hp' : Passes (state.home :: walk state time) request.position := by
                  simpa [pass] using hp
                have hvis := visits_of_passes (input := input) inv hnow hp'
                have hvis' := visits_run (fuel := fuel) inv' le_rfl hvis
                exact_mod_cast delay_serviceTime_le
                  ((inv.pending_arrived request hmem).trans hnow) hvis'
              have hsplit := sum_map_filter_add_not state.pending
                (finalDelay input fuel (step input state (.service time))) pass
              simp only [List.map_append, List.sum_append] at ih' ⊢
              linarith

/-- **Delay cost**: ReluctantSweeper's delay cost is at most the total delay its services
serve. -/
theorem delayCost_le (input : Instance n) :
    ((schedule input).delayCost input : ℝ) ≤ ((allServices input).map servedDelay).sum := by
  have := delaySum_le input (2 * input.requests.length) (initialState input) (inv_initial input)
    (measure_initial input).le
  have hinit : (initialState input).unseen ++ (initialState input).pending = input.requests := by
    simp [initialState]
  rw [hinit] at this
  refine le_trans (le_of_eq ?_) this
  unfold Schedule.delayCost
  rw [NNReal.coe_list_sum, List.map_map]
  rfl

end

end ServiceWithDelay.ReluctantSweeper
