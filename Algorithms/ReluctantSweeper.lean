import Mathlib.Analysis.SpecialFunctions.Log.Base
import Model.Algorithms

/-!
# The algorithm ReluctantSweeper

The algorithm of the upper bound, on the uniform line with the `n` points `0, 1, …, n - 1`.

The server rests at its *home* `h`. Side `σ = ±1` of the home is *full* when the pending requests
on it within some distance `x > 0` of the home have total delay at least `x`. Then the algorithm
performs a *service* on that side. Its *critical request* is the farthest request on that side
at whose distance `d` the side is *half-full* (total delay within `d` at least `d/2`). The service
1. walks the *excursion* `h → h + 2σd → h`;
2. *sweeps* at every scale `k < ⌈log_b n⌉` for which the interval `(M, M + d/γ]` contains a
   multiple of `b^(k+1)`, where `M` is the total virtual home movement so far: it walks
   `h → h + 3b^(k+1) → h - 3b^(k+1) → h`;
3. moves the *virtual home* `v` by `d/γ` towards side `σ`, and adds `d/γ` to `M`;
4. moves the home by `ℓ = ⌊|v - h|⌋` towards `v`.

Walks stop at the points of the line: their ends are rounded towards the home and cut off at the
ends of the line. The server walks in unit steps, so it stops at, and serves, every point it
passes.

ReluctantSweeper is written as an event loop: it repeatedly performs the next *action*, either the
arrival of a request or a service, whichever comes first (arrivals first on ties). It is
`noncomputable`, since the first time at which a side is full is the infimum of a set of reals.
-/

namespace ServiceWithDelay.ReluctantSweeper

open scoped NNReal Classical

noncomputable section

variable {n : ℕ}

/-! ## Parameters, for the uniform line with `n` points -/

/-- The scale base `b = log n / log log n` (logarithms to base 2) if `n ≥ 16`, and `b = 2`
otherwise. -/
def scaleBase (n : ℕ) : ℝ :=
  if 16 ≤ n then Real.logb 2 n / Real.logb 2 (Real.logb 2 n) else 2

/-- The reluctance `γ = 336 b`. -/
def reluctance (n : ℕ) : ℝ := 336 * scaleBase n

/-- The number of scales, `⌈log_b n⌉`. -/
def scaleCount (n : ℕ) : ℕ := ⌈Real.logb (scaleBase n) n⌉₊

/-! ## State -/

/-- ReluctantSweeper's state between two actions. -/
structure State (n : ℕ) where
  /-- The time of the last action. -/
  now : Time
  /-- The home `h`, where the server rests. -/
  home : ℤ
  /-- The virtual home `v`, which the home follows in integer steps. -/
  virtualHome : ℝ
  /-- The total virtual home movement `M` so far. -/
  virtualMotion : ℝ
  /-- The requests that have not arrived yet, in order of arrival. -/
  unseen : List (Request n)
  /-- The requests that have arrived and are not served yet. -/
  pending : List (Request n)
  /-- The moves so far, in chronological order. -/
  moves : List (Move n)

/-- At the start, home and virtual home are the start point, and no request has arrived. -/
def initialState (input : Instance n) : State n where
  now := 0
  home := (input.start : ℕ)
  virtualHome := (input.start : ℕ)
  virtualMotion := 0
  unseen := input.requests
  pending := []
  moves := []

/-! ## Delay near the home -/

/-- The signed distance `σ (p - h)` of a request from the home: its distance from the home if it
lies on side `σ`, and negative or zero otherwise. -/
def sideDist (state : State n) (σ : ℤ) (request : Request n) : ℤ :=
  σ * ((request.position : ℕ) - state.home)

/-- The delay `Delay_σ(x)` within distance `x` on side `σ` at time `t`: the total delay that the
pending requests on side `σ` at distance at most `x` from the home have accumulated by `t`. -/
def delayWithin (state : State n) (σ : ℤ) (t : Time) (x : ℝ) : ℝ :=
  ((state.pending.filter fun request =>
      0 < sideDist state σ request ∧ (sideDist state σ request : ℝ) ≤ x).map
    fun request => (request.delay (t - request.arrival) : ℝ)).sum

/-- Side `σ` is full at time `t`: for some distance `x > 0`, the delay within `x` is at
least `x`. -/
def Full (state : State n) (σ : ℤ) (t : Time) : Prop :=
  ∃ x : ℝ, 0 < x ∧ x ≤ delayWithin state σ t x

/-- The distance `d` of the critical request on side `σ` at time `t`: the largest distance of a
pending request on side `σ` at whose distance the side is half-full, i.e. at a distance `dist`
with `Delay_σ(dist) ≥ dist / 2`. -/
def criticalDistance (state : State n) (σ : ℤ) (t : Time) : ℤ :=
  ((state.pending.map (sideDist state σ)).filter fun dist : ℤ =>
      0 < dist ∧ (dist : ℝ) ≤ 2 * delayWithin state σ t dist).foldr max 0

/-! ## The next action -/

/-- The times from now on at which some side is full, with the current pending requests. -/
def fullTimes (state : State n) : Set Time :=
  {t | state.now ≤ t ∧ (Full state 1 t ∨ Full state (-1) t)}

/-- The time of the next service, if there is one: the first time from now on at which some
side is full. -/
def nextServiceTime? (state : State n) : Option Time :=
  if (fullTimes state).Nonempty then some (sInf (fullTimes state)) else none

/-- An action of the event loop: the arrival of a request, or a service at a time. -/
inductive Action (n : ℕ) where
  | arrival (request : Request n)
  | service (time : Time)

/-- The next action: the next arrival or the next service, whichever comes first. Arrivals come
first on ties. -/
def nextAction? (state : State n) : Option (Action n) :=
  match state.unseen, nextServiceTime? state with
  | [], none => none
  | request :: _, none => some (.arrival request)
  | [], some time => some (.service time)
  | request :: _, some time =>
      if request.arrival ≤ time then some (.arrival request) else some (.service time)

/-! ## Walks -/

/-- The point `x`, cut off at the ends `0` and `n - 1` of the line. -/
def clip (n : ℕ) (x : ℤ) : ℤ := max 0 (min (n - 1 : ℕ) x)

/-- The scales `k < ⌈log_b n⌉` at which a service sweeps, if the total virtual home movement is
`M` before it and its virtual home move has length `δ`: those for which the interval `(M, M + δ]`
contains a multiple of `b^(k+1)`. -/
def sweptScales (n : ℕ) (M δ : ℝ) : List ℕ :=
  (List.range (scaleCount n)).filter fun k =>
    ∃ z : ℤ, M < z * scaleBase n ^ (k + 1) ∧ z * scaleBase n ^ (k + 1) ≤ M + δ

/-- The reach `⌊3 b^(k+1)⌋` of a sweep at scale `k`, rounded to a point of the line. -/
def sweepReach (n k : ℕ) : ℤ := ⌊3 * scaleBase n ^ (k + 1)⌋

/-- A walk on the line passes the point `x` if `x` lies between two of its stops. -/
def Passes (stops : List ℤ) (x : ℤ) : Prop :=
  ∃ y ∈ stops, ∃ z ∈ stops, x ∈ Set.uIcc y z

/-- The unit steps from `a` to `b` on the line, without `a`. -/
def unitSteps (a b : ℕ) : List ℕ :=
  if a < b then (a + 1) :: unitSteps (a + 1) b
  else if b < a then (a - 1) :: unitSteps (a - 1) b
  else []
termination_by if a ≤ b then b - a else a - b
decreasing_by all_goals split_ifs <;> omega

/-- The walk from `a` through the stops `stops` in unit steps, without `a`. -/
def unitPath : ℕ → List ℕ → List ℕ
  | _, [] => []
  | a, b :: stops => unitSteps a b ++ unitPath b stops

/-- The point `x` of `ℤ` as a natural in `{0, …, n - 1}`. ReluctantSweeper's stops lie on the
line; the clamp only makes this a total function. -/
def index (n : ℕ) (x : ℤ) : ℕ := min x.toNat (n - 1)

/-- The natural `k ≤ n - 1` as a point of the line. The start point witnesses `n > 0`. -/
def point (input : Instance n) (k : ℕ) : Fin n :=
  ⟨min k (n - 1), by have := input.start.isLt; omega⟩

/-! ## Services -/

/-- A service at time `t` on the first full side `σ` (side `+1` if it is full, else `-1`), with
critical distance `d`:
1. the excursion `h → h + 2σd → h`;
2. for every scale `k` to sweep, the sweep `h → h + 3b^(k+1) → h - 3b^(k+1) → h`;
3. the virtual home move `v ← v + σd/γ`, `M ← M + d/γ`;
4. the home move `h → h'`, by `ℓ = ⌊|v - h|⌋` towards `v`.

The server walks through these stops in unit steps, all at time `t`, and serves every pending
request it passes. -/
def service (input : Instance n) (state : State n) (t : Time) : State n :=
  let σ : ℤ := if Full state 1 t then 1 else -1
  let h := state.home
  let d := criticalDistance state σ t
  let excursion := [clip n (h + 2 * σ * d), h]
  let sweeps := (sweptScales n state.virtualMotion (d / reluctance n)).flatMap fun k =>
    [clip n (h + sweepReach n k), clip n (h - sweepReach n k), h]
  let v := state.virtualHome + σ * d / reluctance n
  let ℓ := ⌊|v - h|⌋₊
  let h' : ℤ := if h ≤ v then h + ℓ else h - ℓ
  let walk := excursion ++ sweeps ++ [h']
  { state with
    now := t
    home := h'
    virtualHome := v
    virtualMotion := state.virtualMotion + d / reluctance n
    pending := state.pending.filter fun request => ¬ Passes (h :: walk) (request.position : ℕ)
    moves := state.moves ++ (unitPath (index n h) (walk.map (index n))).map
      fun k => ⟨t, point input k⟩ }

/-! ## The event loop -/

/-- Perform an action. A request that arrives at the home is served at once. -/
def step (input : Instance n) (state : State n) : Action n → State n
  | .arrival request =>
      { state with
        now := request.arrival
        unseen := state.unseen.tail
        pending := if ((request.position : ℕ) : ℤ) = state.home then state.pending
          else state.pending ++ [request] }
  | .service t => service input state t

/-- Perform at most `fuel` actions, stopping when there is none left. -/
def run (input : Instance n) : ℕ → State n → State n
  | 0, state => state
  | fuel + 1, state =>
      match nextAction? state with
      | none => state
      | some action => run input fuel (step input state action)

/-- The schedule ReluctantSweeper produces on an instance. Twice the number of requests bounds
the number of actions: each request arrives once, and each service serves at least one
request. -/
def schedule (input : Instance n) : Schedule n :=
  ⟨input.start, (run input (2 * input.requests.length) (initialState input)).moves⟩

end

end ServiceWithDelay.ReluctantSweeper
