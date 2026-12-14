import Proofs.Line.Upper.Cost.Delay

/-!
# The cost in terms of the total virtual home movement

`M_end = Σ d/γ` is the total virtual home movement, summed over the services. On the uniform
line:

* the delay costs at most the movement (`delayCost_le_moveCost`);
* the excursions have total length at most `4γ M_end` (`excursions_le`);
* the home moves have total length at most `M_end` (`homeMoves_le`);
* the sweeps have total length at most `12 ⌈log_b n⌉ M_end` (`sweeps_le`): at scale `k`, a
  service sweeps only if `(M, M + d/γ]` contains a multiple of `b^(k+1)`, so there are at most
  `M_end / b^(k+1)` sweeps at scale `k`, each of length at most `12 b^(k+1)`;
* so ReluctantSweeper costs at most `2 (4γ + 12 ⌈log_b n⌉ + 1) M_end` (`cost_le`).

The sums over the services telescope (`sum_services_le`).
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

/-- The virtual home move `d/γ` of a service. -/
def virtualStep (service : State n × Time) : ℝ :=
  (critDist service.1 service.2 : ℝ) / reluctance n

/-- `M_end = Σ d/γ`: the total virtual home movement. -/
def totalVirtualMotion (input : Instance n) : ℝ :=
  ((allServices input).map virtualStep).sum

/-- The length `2|c - h|` of the excursion of a service, where `c` is its end. -/
def excursionLength (service : State n × Time) : ℝ :=
  2 * |(excursionEnd service.1 service.2 : ℝ) - service.1.home|

/-- The total length `2(A + B)` of the sweeps of a service. -/
def sweepLength (service : State n × Time) : ℝ :=
  2 * ((sweepReachBelow service.1 service.2 + sweepReachAbove service.1 service.2 : ℤ) : ℝ)

/-- The length `ℓ` of the home move of a service. -/
def homeMove (service : State n × Time) : ℝ :=
  homeMoveLength service.1 service.2

theorem sum_map_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem virtualStep_nonneg (service : State n × Time) : 0 ≤ virtualStep service :=
  div_nonneg (by exact_mod_cast criticalDistance_nonneg _ _ _) (reluctance_pos n).le

theorem totalVirtualMotion_nonneg (input : Instance n) : 0 ≤ totalVirtualMotion input :=
  List.sum_nonneg fun x hx => by
    obtain ⟨service, -, rfl⟩ := List.mem_map.1 hx
    exact virtualStep_nonneg service

/-- A service moves along its excursion, its sweeps and its home move. -/
theorem serviceMoveCost_eq_add {input : Instance n} {state : State n} {time : Time}
    (inv : Inv input state) (h : nextAction? state = some (.service time)) :
    serviceMoveCost (state, time) = excursionLength (state, time) + sweepLength (state, time) +
      homeMove (state, time) := by
  rw [serviceMoveCost_eq inv h]; rfl

/-- The services of the run start in states with the invariants, the delay bound, and the
service as the next action. -/
theorem services_spec {input : Instance n} {service : State n × Time}
    (hmem : service ∈ allServices input) :
    Inv input service.1 ∧ nextAction? service.1 = some (.service service.2) ∧
      DelayBounded service.1 service.2 := by
  obtain ⟨inv, h, hb⟩ := delayBounded_services input (inv_initial input)
    (delayBounded_initial input) service hmem
  exact ⟨inv, h, hb⟩

/-! ## Delay -/

/-- **Delay**: on the uniform line, ReluctantSweeper's delay cost is at most its movement cost.
Each service serves delay at most half the length of its excursion and sweeps. -/
theorem delayCost_le_moveCost (input : Instance n) (hline : input.metric = uniformLine n) :
    ((schedule input).delayCost input : ℝ) ≤ (schedule input).moveCost input := by
  rw [moveCost_schedule input hline]
  refine (delayCost_le input).trans (sum_map_le_sum_map fun service hmem => ?_)
  obtain ⟨inv, h, hb⟩ := services_spec hmem
  have hserved := servedDelay_le inv h hb
  have hmove := serviceMoveCost_eq inv h
  have h1 := sweepReachBelow_nonneg inv service.2
  have h2 := sweepReachAbove_nonneg inv service.2
  have h12 : (0 : ℝ) ≤ ((sweepReachBelow service.1 service.2 +
      sweepReachAbove service.1 service.2 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ _)
  have := abs_nonneg ((excursionEnd service.1 service.2 : ℝ) - service.1.home)
  have : (0 : ℝ) ≤ homeMoveLength service.1 service.2 := Nat.cast_nonneg _
  rw [hmove]
  linarith

/-! ## Excursions and home moves -/

/-- **Excursions**: the excursions have total length at most `4γ M_end`, as each walks at most
`2d` out and back. -/
theorem excursions_le (input : Instance n) :
    ((allServices input).map excursionLength).sum ≤ 4 * reluctance n * totalVirtualMotion input := by
  unfold totalVirtualMotion
  rw [← List.sum_map_mul_left]
  refine sum_map_le_sum_map fun service hmem => ?_
  obtain ⟨inv, h, -⟩ := services_spec hmem
  obtain ⟨hσ, hdpos, -⟩ := service_basics inv h
  have h0 := inv.home_nonneg
  have hn := inv.home_le
  have hexc : |excursionEnd service.1 service.2 - service.1.home| ≤
      2 * critDist service.1 service.2 := by
    unfold excursionEnd clip critDist
    rw [abs_le]
    rcases hσ with hσ | hσ <;> rw [hσ] <;> rw [hσ] at hdpos <;> constructor <;> omega
  have hexc' : |(excursionEnd service.1 service.2 : ℝ) - service.1.home| ≤
      2 * critDist service.1 service.2 := by exact_mod_cast hexc
  have hγ := reluctance_pos n
  have : reluctance n * virtualStep service = critDist service.1 service.2 := by
    unfold virtualStep; field_simp
  unfold excursionLength
  nlinarith

/-- **Home moves**: the home follows the virtual home, so the home moves have total length at
most `M_end`. -/
theorem homeMoves_le (input : Instance n) :
    ((allServices input).map homeMove).sum ≤ totalVirtualMotion input := by
  have := sum_services_le (input := input) (fun state => -|state.virtualHome - state.home|)
    (fun service => homeMove service - virtualStep service)
    (fun _ _ _ _ => rfl)
    (fun state time inv h => by
      obtain ⟨hσ, hdpos, -⟩ := service_basics inv h
      have := rounding_gap (v := state.virtualHome) (h := state.home)
        (γ := reluctance n) hσ hdpos.le (reluctance_pos n) inv.gap
      simp only [homeMove, virtualStep]
      have hv : (step input state (.service time)).virtualHome =
        nextVirtualHome state time := rfl
      have hh : (step input state (.service time)).home = nextHome state time := rfl
      rw [hv, hh, nextHome_eq inv]
      unfold homeMoveLength
      unfold nextVirtualHome at this ⊢
      linarith)
    (2 * input.requests.length) (initialState input) (inv_initial input)
  rw [sum_map_sub] at this
  have hinit : -|(initialState input).virtualHome - (initialState input).home| = 0 := by
    simp [initialState]
  rw [hinit] at this
  unfold totalVirtualMotion
  have := abs_nonneg ((finalState input).virtualHome - (finalState input).home)
  linarith

/-! ## Sweeps -/

/-- `Σ b^(k+1)` over the scales at which a service sweeps. -/
def sweepScaleSum (service : State n × Time) : ℝ :=
  ((serviceScales service.1 service.2).map fun k => scaleBase n ^ (k + 1)).sum

/-- The sweeps of a service have total length at most `12 Σ b^(k+1)` over its scales. -/
theorem sweepLength_le {input : Instance n} {state : State n} {time : Time}
    (inv : Inv input state) : sweepLength (state, time) ≤ 12 * sweepScaleSum (state, time) := by
  have := sweepReach_le inv time
  have hc : ((sweepReachBelow state time + sweepReachAbove state time : ℤ) : ℝ) ≤
      ((((serviceScales state time).map fun k => 2 * sweepReach n k).sum : ℤ) : ℝ) := by
    exact_mod_cast this
  rw [cast_sum_map] at hc
  have hk : ∀ k, ((2 * sweepReach n k : ℤ) : ℝ) ≤ 6 * scaleBase n ^ (k + 1) := fun k => by
    push_cast
    have := Int.floor_le (3 * scaleBase n ^ (k + 1))
    unfold sweepReach; linarith
  have hsum := sum_map_le_sum_map (l := serviceScales state time) fun k _ => hk k
  rw [List.sum_map_mul_left] at hsum
  unfold sweepLength sweepScaleSum
  linarith

/-- The potential for the sweeps: `Σ_k b^(k+1) ⌊M / b^(k+1)⌋` over the scales `k`. -/
def sweepPotential (state : State n) : ℝ :=
  ((List.range (scaleCount n)).map fun k =>
    scaleBase n ^ (k + 1) * ⌊state.virtualMotion / scaleBase n ^ (k + 1)⌋).sum

/-- The total virtual home movement at the end is `M_end`, at most. -/
theorem virtualMotion_final_le (input : Instance n) :
    (finalState input).virtualMotion ≤ totalVirtualMotion input := by
  have := sum_services_le (input := input) (fun state => -state.virtualMotion)
    (fun service => -virtualStep service) (fun _ _ _ _ => rfl)
    (fun state time _ _ => by
      have hM : (step input state (.service time)).virtualMotion =
        state.virtualMotion + critDist state time / reluctance n := rfl
      simp [hM, virtualStep])
    (2 * input.requests.length) (initialState input) (inv_initial input)
  have hinit : (initialState input).virtualMotion = 0 := rfl
  have hneg := sum_map_sub (allServices input) (fun _ => 0) virtualStep
  simp only [zero_sub, List.map_const', List.sum_replicate, smul_zero] at hneg
  rw [hinit, hneg] at this
  unfold totalVirtualMotion
  linarith

/-- If `(M, M + δ]` contains a multiple of `B > 0`, then `⌊(M + δ)/B⌋ ≥ ⌊M/B⌋ + 1`. -/
theorem floor_add_one_le {M δ B : ℝ} (hB : 0 < B) (h : ∃ z : ℤ, M < z * B ∧ z * B ≤ M + δ) :
    ⌊M / B⌋ + 1 ≤ ⌊(M + δ) / B⌋ := by
  obtain ⟨z, h1, h2⟩ := h
  have hz1 : M / B < z := by rw [div_lt_iff₀ hB]; linarith
  have hz2 : (z : ℝ) ≤ (M + δ) / B := by rw [le_div_iff₀ hB]; linarith
  have : ⌊M / B⌋ < z := Int.floor_lt.2 hz1
  have : z ≤ ⌊(M + δ) / B⌋ := Int.le_floor.2 hz2
  omega

/-- **Sweeps**: the sweeps have total length at most `12 ⌈log_b n⌉ M_end`. At a fixed scale `k`,
each sweep comes from a service whose interval `(M, M + d/γ]` contains a multiple of `b^(k+1)`;
these intervals are disjoint, so there are at most `M_end / b^(k+1)` sweeps at scale `k`, each of
length at most `12 b^(k+1)`. -/
theorem sweeps_le (input : Instance n) :
    ((allServices input).map sweepLength).sum ≤ 12 * scaleCount n * totalVirtualMotion input := by
  have hcount := sum_services_le (input := input) sweepPotential sweepScaleSum
    (fun _ _ _ _ => rfl)
    (fun state time _ _ => by
      set M := state.virtualMotion
      set δ := critDist state time / reluctance n
      have hδ : 0 ≤ δ :=
        div_nonneg (by exact_mod_cast criticalDistance_nonneg _ _ _) (reluctance_pos n).le
      have hM : (step input state (.service time)).virtualMotion = M + δ := rfl
      unfold sweepPotential
      rw [hM, ← sum_map_sub]
      set g : ℕ → ℝ := fun k =>
        scaleBase n ^ (k + 1) * ⌊(M + δ) / scaleBase n ^ (k + 1)⌋ -
          scaleBase n ^ (k + 1) * ⌊M / scaleBase n ^ (k + 1)⌋
      have hB : ∀ k, 0 < scaleBase n ^ (k + 1) := fun k => pow_pos (scaleBase_pos n) _
      have hg : ∀ k, 0 ≤ g k := by
        intro k
        simp only [g, sub_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ (hB k).le
        exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (hB k).le)
      unfold sweepScaleSum serviceScales sweptScales
      refine le_trans (sum_map_le_sum_map fun k hk => ?_)
        (le_trans (sum_map_filter_le_of_imp (q := fun _ => true) (fun k _ => hg k)
          fun _ _ _ => rfl) (by simp))
      obtain ⟨-, hk⟩ := List.mem_filter.1 hk
      simp only [decide_eq_true_eq] at hk
      have hle := floor_add_one_le (hB k) hk
      have hle' : ((⌊M / scaleBase n ^ (k + 1)⌋ : ℤ) : ℝ) + 1 ≤
          ((⌊(M + δ) / scaleBase n ^ (k + 1)⌋ : ℤ) : ℝ) := by exact_mod_cast hle
      simp only [g]
      nlinarith [hB k])
    (2 * input.requests.length) (initialState input) (inv_initial input)
  have hinit : sweepPotential (initialState input) = 0 := by
    simp [sweepPotential, initialState]
  have hfin : sweepPotential (finalState input) ≤ scaleCount n * (finalState input).virtualMotion := by
    unfold sweepPotential
    refine le_trans (sum_map_le_sum_map (g := fun _ => (finalState input).virtualMotion)
      fun k _ => ?_) (by simp)
    have hB : 0 < scaleBase n ^ (k + 1) := pow_pos (scaleBase_pos n) _
    have := Int.floor_le ((finalState input).virtualMotion / scaleBase n ^ (k + 1))
    calc scaleBase n ^ (k + 1) * ⌊(finalState input).virtualMotion / scaleBase n ^ (k + 1)⌋
        ≤ scaleBase n ^ (k + 1) * ((finalState input).virtualMotion / scaleBase n ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left this hB.le
      _ = (finalState input).virtualMotion := by field_simp
  rw [hinit] at hcount
  have hM := virtualMotion_final_le input
  have hK : (0 : ℝ) ≤ scaleCount n := Nat.cast_nonneg _
  have hlen : ((allServices input).map sweepLength).sum ≤
      ((allServices input).map fun service => 12 * sweepScaleSum service).sum :=
    sum_map_le_sum_map fun service hmem => sweepLength_le (services_spec hmem).1
  rw [List.sum_map_mul_left] at hlen
  have hfinal : (finalState input).virtualMotion ≤ totalVirtualMotion input := hM
  nlinarith

/-! ## The cost -/

/-- **The cost in terms of `M_end`**: on the uniform line, ReluctantSweeper costs at most
`2 (4γ + 12 ⌈log_b n⌉ + 1) M_end`. -/
theorem cost_le (input : Instance n) (hline : input.metric = uniformLine n) :
    ((schedule input).cost input : ℝ) ≤
      2 * (4 * reluctance n + 12 * scaleCount n + 1) * totalVirtualMotion input := by
  have hcost : ((schedule input).cost input : ℝ) =
      (schedule input).moveCost input + (schedule input).delayCost input := by
    simp [Schedule.cost]
  have hmove : ((schedule input).moveCost input : ℝ) =
      ((allServices input).map excursionLength).sum + ((allServices input).map sweepLength).sum +
        ((allServices input).map homeMove).sum := by
    rw [moveCost_schedule input hline, ← List.sum_map_add, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun service hmem => ?_
    obtain ⟨inv, h, -⟩ := services_spec hmem
    exact serviceMoveCost_eq_add inv h
  have hdelay := delayCost_le_moveCost input hline
  have h1 := excursions_le input
  have h2 := sweeps_le input
  have h3 := homeMoves_le input
  rw [hcost]
  rw [hmove] at hdelay ⊢
  linarith

end

end ServiceWithDelay.ReluctantSweeper
