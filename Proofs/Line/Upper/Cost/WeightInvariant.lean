import Proofs.Line.Upper.Cost.Services

/-!
# The delay invariant

`DelayBounded state t`: at time `t`, `Delay_σ(x) ≤ x` for both sides `σ` and all `x > 0`.

ReluctantSweeper keeps this at the time of its last action (`delayBounded_step`), and then it holds
until the next service (`delayBounded_until`): before the next service no side is full, and the
delays are continuous in time. In particular it holds at the start of every service
(`delayBounded_services`). A service preserves it (`delayBounded_service`): on its own side, the
requests it leaves are beyond `2d` and not urgent; on the other side, the home move only pushes
the requests away.

We use only the non-strict bound `Delay_σ(x) ≤ x`; a strict bound is not needed, since the service
loop ends anyway.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

/-! ## Sums over filtered lists -/

theorem sum_map_filter_le_of_imp {α : Type*} {l : List α} {f : α → ℝ} {p q : α → Bool}
    (hf : ∀ a ∈ l, 0 ≤ f a) (h : ∀ a ∈ l, p a = true → q a = true) :
    ((l.filter p).map f).sum ≤ ((l.filter q).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ih' := ih (fun b hb => hf b (by simp [hb])) (fun b hb => h b (by simp [hb]))
      have ha := hf a (by simp)
      have hpq := h a (by simp)
      by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq] at hpq ⊢ <;>
        linarith

theorem sum_map_filter_le_add {α : Type*} {l : List α} {f : α → ℝ} {p q r : α → Bool}
    (hf : ∀ a ∈ l, 0 ≤ f a) (h : ∀ a ∈ l, p a = true → q a = true ∨ r a = true) :
    ((l.filter p).map f).sum ≤ ((l.filter q).map f).sum + ((l.filter r).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ih' := ih (fun b hb => hf b (by simp [hb])) (fun b hb => h b (by simp [hb]))
      have ha := hf a (by simp)
      have hpq := h a (by simp)
      by_cases hp : p a <;> by_cases hq : q a <;> by_cases hr : r a <;>
        simp [hp, hq, hr] at hpq ⊢ <;> linarith

theorem sum_map_filter_add_not {α : Type*} (l : List α) (f : α → ℝ) (p : α → Bool) :
    ((l.filter p).map f).sum + ((l.filter fun a => !p a).map f).sum = (l.map f).sum := by
  simpa using List.sum_map_filter_add_sum_map_filter_not (fun a => p a = true) f l

/-! ## Delays -/

/-- `Delay_σ(x) = 0` for `x ≤ 0`. -/
theorem delayWithin_of_nonpos (state : State n) (σ : ℤ) (t : Time) {x : ℝ} (hx : x ≤ 0) :
    delayWithin state σ t x = 0 := by
  unfold delayWithin
  rw [List.filter_eq_nil_iff.2 fun request _ => ?_]
  · simp
  · simp only [decide_eq_true_eq, not_and, not_le]
    intro hpos
    have : (0 : ℝ) < sideDist state σ request := by exact_mod_cast hpos
    linarith

/-- **Delay invariant**: at time `t`, `Delay_σ(x) ≤ x` for both sides `σ` and all `x > 0`. -/
def DelayBounded (state : State n) (t : Time) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ x : ℝ, 0 < x → delayWithin state σ t x ≤ x

theorem DelayBounded.le {state : State n} {t : Time} (hb : DelayBounded state t) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (hx : 0 ≤ x) : delayWithin state σ t x ≤ x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [delayWithin_of_nonpos _ _ _ le_rfl]
  · exact hb σ hσ x hx

/-- Before the next service, no side is full; by continuity, the delays are bounded up to and
including the time of the next service. -/
theorem delayBounded_until {state : State n} (hb : DelayBounded state state.now) {t : Time}
    (hnow : state.now ≤ t) (hnext : ∀ time, nextServiceTime? state = some time → t ≤ time) :
    DelayBounded state t := by
  intro σ hσ x hx
  have hbefore : ∀ u, state.now ≤ u → u < t → delayWithin state σ u x < x := by
    intro u hu hut
    by_contra hge
    push Not at hge
    have hmem : u ∈ fullTimes state := by
      refine ⟨hu, ?_⟩
      rcases hσ with rfl | rfl
      · exact Or.inl ⟨x, hx, hge⟩
      · exact Or.inr ⟨x, hx, hge⟩
    have hne : (fullTimes state).Nonempty := ⟨u, hmem⟩
    have hsome : nextServiceTime? state = some (sInf (fullTimes state)) := ite_eq_left hne
    have hfirst := (nextServiceTime?_eq_some hsome).2 u hmem
    exact absurd ((hnext _ hsome).trans hfirst) (not_le.2 hut)
  rcases hnow.eq_or_lt with heq | hlt
  · rw [← heq]; exact hb σ hσ x hx
  · have hclosed : IsClosed {u | delayWithin state σ u x ≤ x} :=
      isClosed_le (continuous_delayWithin state σ x) continuous_const
    have hsub : Set.Ico state.now t ⊆ {u | delayWithin state σ u x ≤ x} :=
      fun u hu => (hbefore u hu.1 hu.2).le
    have hcl := hclosed.closure_subset_iff.2 hsub
    rw [closure_Ico hlt.ne] at hcl
    exact hcl ⟨hnow, le_rfl⟩

/-- At the time of the next action, the delays are bounded. -/
theorem delayBounded_action {input : Instance n} {state : State n} (inv : Inv input state)
    (hb : DelayBounded state state.now) {action : Action n} (h : nextAction? state = some action) :
    DelayBounded state (step input state action).now := by
  cases action with
  | arrival request =>
      obtain ⟨rest, hunseen, hnext⟩ := nextAction?_eq_arrival h
      exact delayBounded_until hb (inv.unseen_late request (by simp [hunseen])) hnext
  | service time =>
      obtain ⟨hnext, -⟩ := nextAction?_eq_service h
      refine delayBounded_until hb (now_le_of_nextServiceTime? hnext) fun other hother => ?_
      rw [hnext] at hother
      cases hother
      exact le_rfl

/-! ## Arrivals -/

/-- A request arrives with delay `0`, so an arrival does not change the delays. -/
theorem delayWithin_arrival (input : Instance n) (state : State n) (request : Request n) (σ : ℤ)
    (x : ℝ) :
    delayWithin (step input state (.arrival request)) σ request.arrival x =
      delayWithin state σ request.arrival x := by
  simp only [step]
  split_ifs
  · rfl
  · unfold delayWithin sideDist
    simp only [List.filter_append, List.map_append, List.sum_append, List.filter_singleton]
    simp only [cond_eq_ite]
    split_ifs <;> simp [request.delay_zero]

/-! ## Services -/

/-- The basic facts about a service: its side is `±1`, its distance `d` is positive, and the
length `ℓ` of its home move is at most `d` (rounding the home). -/
theorem service_basics {input : Instance n} {state : State n} (inv : Inv input state) {time : Time}
    (h : nextAction? state = some (.service time)) :
    (side state time = 1 ∨ side state time = -1) ∧
      0 < criticalDistance state (side state time) time ∧
      (homeMoveLength state time : ℤ) ≤ criticalDistance state (side state time) time := by
  obtain ⟨hnext, -⟩ := nextAction?_eq_service h
  have hdpos := criticalDistance_pos_of_full (full_side hnext)
  exact ⟨side_eq state time, hdpos, (homeMoveLength_le inv time).1⟩

/-- **Delay invariant** (a service preserves it): if `Delay_σ(x) ≤ x` for both sides
at the start of a service, then also right after it, measured from the new home. -/
theorem delayBounded_service {input : Instance n} {state : State n} (inv : Inv input state)
    {time : Time} (h : nextAction? state = some (.service time)) (hb : DelayBounded state time) :
    DelayBounded (step input state (.service time)) time := by
  obtain ⟨hσ, hdpos, hℓd⟩ := service_basics inv h
  set σ := side state time
  set d := criticalDistance state σ time
  set ℓ := homeMoveLength state time
  set pass : Request n → Prop := fun request =>
    Passes (state.home :: walk state time) request.position
  -- a pending request that the service leaves is on the other side, or beyond `2d`
  have hleft : ∀ request ∈ state.pending, ¬ pass request →
      sideDist state σ request < 0 ∨ 2 * d < sideDist state σ request := by
    intro request hmem hnot
    have haway := inv.pending_away request hmem
    by_contra hcon
    push Not at hcon
    have hne : sideDist state σ request ≠ 0 := by
      unfold sideDist; rcases hσ with hσ | hσ <;> rw [hσ] <;> omega
    exact hnot (passes_of_sideDist_le inv (lt_of_le_of_ne hcon.1 hne.symm) hcon.2)
  -- offsets from the new home
  have hshift : ∀ request : Request n,
      sideDist (step input state (.service time)) σ request = sideDist state σ request - ℓ ∧
        sideDist (step input state (.service time)) (-σ) request = sideDist state (-σ) request + ℓ := by
    intro request
    change σ * (request.position - nextHome state time) = _ ∧
      -σ * (request.position - nextHome state time) = _
    rw [nextHome_eq inv]
    change σ * (request.position - (state.home + σ * (ℓ : ℤ))) = _ ∧
      -σ * (request.position - (state.home + σ * (ℓ : ℤ))) = _
    unfold sideDist; rcases hσ with hσ1 | hσ1 <;> rw [hσ1] <;> constructor <;> ring
  have hweight : ∀ (σ' : ℤ) (x : ℝ), delayWithin (step input state (.service time)) σ' time x =
      ((state.pending.filter fun request =>
        decide (0 < sideDist (step input state (.service time)) σ' request ∧
          (sideDist (step input state (.service time)) σ' request : ℝ) ≤ x) &&
          decide (¬ pass request)).map
        fun request => (request.delay (time - request.arrival) : ℝ)).sum := by
    intro σ' x
    simp only [delayWithin]
    have hpend : (step input state (.service time)).pending =
        state.pending.filter fun request => decide (¬ pass request) := rfl
    rw [hpend, List.filter_filter]
  have hnonneg : ∀ request ∈ state.pending, 0 ≤ (request.delay (time - request.arrival) : ℝ) :=
    fun _ _ => NNReal.coe_nonneg _
  intro σ' hσ' x hx
  rw [hweight]
  have hσσ' : σ' = σ ∨ σ' = -σ := by
    rcases hσ with h1 | h1 <;> rcases hσ' with h2 | h2 <;> rw [h1, h2] <;> simp
  rcases hσσ' with rfl | rfl
  · -- the side of the service: the requests left on it are beyond `2d`, hence not urgent
    set counted := state.pending.filter fun request =>
      decide (0 < sideDist (step input state (.service time)) σ request ∧
        (sideDist (step input state (.service time)) σ request : ℝ) ≤ x) && decide (¬ pass request)
    by_cases hempty : counted = []
    · rw [hempty]; simp only [List.map_nil, List.sum_nil]; exact hx.le
    obtain ⟨far, hfar, hmax⟩ := counted.toFinset.exists_max_image (sideDist state σ)
      (List.toFinset_nonempty_iff _ |>.2 hempty)
    rw [List.mem_toFinset] at hfar
    simp only [List.mem_toFinset] at hmax
    have hfar' := List.mem_filter.1 hfar
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfar'
    obtain ⟨hfarmem, ⟨hfarpos, hfarle⟩, hfarnot⟩ := hfar'
    set M := sideDist state σ far
    have hfaroff : sideDist (step input state (.service time)) σ far = M - ℓ := (hshift far).1
    have hMbig : 2 * d < M := by
      rcases hleft far hfarmem hfarnot with hneg | hbig
      · rw [hfaroff] at hfarpos; omega
      · exact hbig
    -- the delay left within `x` is at most the old `Delay_σ(M)`
    have hle : ((counted.map fun request => (request.delay (time - request.arrival) : ℝ)).sum) ≤
        delayWithin state σ time M := by
      unfold delayWithin
      refine sum_map_filter_le_of_imp hnonneg fun request hmem hreq => ?_
      have hc : request ∈ counted := List.mem_filter.2 ⟨hmem, hreq⟩
      have hreq' := hreq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq'
      obtain ⟨⟨hpos', -⟩, hnot⟩ := hreq'
      have hoffr := (hshift request).1
      simp only [decide_eq_true_eq]
      refine ⟨by omega, by exact_mod_cast hmax request hc⟩
    -- `far` is not urgent, as it lies beyond the trigger
    have hnoturgent : ¬ ((M : ℝ) ≤ 2 * delayWithin state σ time M) := by
      intro hurg
      have : M ≤ d := le_foldr_max (List.mem_filter.2 ⟨List.mem_map.2 ⟨far, hfarmem, rfl⟩,
        by simp only [decide_eq_true_eq]; exact ⟨by omega, hurg⟩⟩)
      omega
    have hMx : (M : ℝ) ≤ x + ℓ := by
      rw [hfaroff] at hfarle; push_cast at hfarle; linarith
    have hℓx : (ℓ : ℝ) ≤ x := by
      have h1 : (ℓ : ℤ) + 1 ≤ M - ℓ := by omega
      have h2 : ((ℓ : ℤ) : ℝ) + 1 ≤ (M : ℝ) - ((ℓ : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h2 hMx
      linarith
    push Not at hnoturgent
    linarith
  · -- the other side: the home move only pushes the requests away
    have hle : ((state.pending.filter fun request =>
        decide (0 < sideDist (step input state (.service time)) (-σ) request ∧
          (sideDist (step input state (.service time)) (-σ) request : ℝ) ≤ x) &&
          decide (¬ pass request)).map
        fun request => (request.delay (time - request.arrival) : ℝ)).sum ≤
        delayWithin state (-σ) time (x - ℓ) := by
      unfold delayWithin
      refine sum_map_filter_le_of_imp hnonneg fun request hmem hreq => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq
      obtain ⟨⟨hpos', hle'⟩, hnot⟩ := hreq
      have hoffr := (hshift request).2
      have hneg : sideDist state (-σ) request = - sideDist state σ request := by
        unfold sideDist; ring
      have hpos : 0 < sideDist state (-σ) request := by
        rcases hleft request hmem hnot with h1 | h1 <;> omega
      simp only [decide_eq_true_eq]
      refine ⟨hpos, ?_⟩
      rw [hoffr] at hle'
      push_cast at hle'
      linarith
    refine hle.trans ?_
    by_cases hxℓ : 0 ≤ x - ℓ
    · have := hb.le (σ := -σ) (by rcases hσ with h1 | h1 <;> rw [h1] <;> simp) hxℓ
      have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
      linarith
    · rw [delayWithin_of_nonpos _ _ _ (by linarith)]; exact hx.le

/-- An action preserves the delay invariant at the time of the last action. -/
theorem delayBounded_step {input : Instance n} {state : State n} (inv : Inv input state)
    (hb : DelayBounded state state.now) {action : Action n} (h : nextAction? state = some action) :
    DelayBounded (step input state action) (step input state action).now := by
  have hb' := delayBounded_action inv hb h
  cases action with
  | arrival request =>
      intro σ hσ x hx
      have := hb' σ hσ x hx
      have hnow : (step input state (.arrival request)).now = request.arrival := rfl
      rw [hnow] at this ⊢
      rwa [delayWithin_arrival]
  | service time => exact delayBounded_service inv h hb'

theorem delayBounded_initial (input : Instance n) :
    DelayBounded (initialState input) (initialState input).now := by
  intro σ _ x hx
  simp [delayWithin, initialState, hx.le]

/-- **Delay invariant**: at the start of every service, `Delay_σ(x) ≤ x` for both sides `σ` and all
`x > 0`. -/
theorem delayBounded_services (input : Instance n) {fuel : ℕ} {state : State n}
    (inv : Inv input state) (hb : DelayBounded state state.now) :
    ∀ service ∈ services input fuel state, Inv input service.1 ∧
      nextAction? service.1 = some (.service service.2) ∧ DelayBounded service.1 service.2 := by
  intro service hmem
  obtain ⟨inv', hb', h⟩ := services_forall (input := input)
    (fun state => DelayBounded state state.now)
    (fun _ _ inv hb h => delayBounded_step inv hb h) fuel state inv hb service hmem
  have hnow : (step input service.1 (.service service.2)).now = service.2 := rfl
  exact ⟨inv', h, hnow ▸ delayBounded_action inv' hb' h⟩

end

end ServiceWithDelay.ReluctantSweeper
