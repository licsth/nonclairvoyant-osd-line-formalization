import Model.MetricSpaces

/-!
# Online service with delay: the problem

Instances, schedules, their cost, and feasibility.

An instance lives on a finite metric space with the `n` points `0, 1, …, n - 1`. The server moves
between these points instantaneously, at finitely many times, pays the distance it travels, and
serves the requests at the points it stops at.
-/

namespace ServiceWithDelay

open scoped NNReal

abbrev Time := ℝ≥0
abbrev Cost := ℝ≥0

noncomputable section

variable {n : ℕ}

/-! ## Instances -/

/-- A request at one of the `n` points. Served after waiting for time `wait`, it costs
`delay wait`. -/
structure Request (n : ℕ) where
  position : Fin n
  arrival : Time
  delay : Time → Cost
  delay_continuous : Continuous delay
  delay_mono : Monotone delay
  delay_zero : delay 0 = 0
  delay_unbounded : ∀ bound : Cost, ∃ wait : Time, bound ≤ delay wait

/-- An instance on `n` points: the metric space, the server's start point and finitely many
requests. -/
structure Instance (n : ℕ) where
  metric : FiniteMetric n
  start : Fin n
  /-- The requests in order of arrival. -/
  requests : List (Request n)
  chronological : requests.Pairwise fun earlier later => earlier.arrival ≤ later.arrival

/-! ## Schedules and their cost -/

/-- At time `time`, the server moves to the point `target`. -/
structure Move (n : ℕ) where
  time : Time
  target : Fin n

/-- A start point and a list of moves. Several moves at the same time form a walk through their
targets. -/
structure Schedule (n : ℕ) where
  start : Fin n
  moves : List (Move n)

namespace Schedule

/-- The server's position before its moves at time `t`: where its last earlier move ended. -/
def positionBefore (schedule : Schedule n) (t : Time) : Fin n :=
  ((schedule.moves.filter fun move => move.time < t).map Move.target).getLastD schedule.start

/-- The server visits point `x` at time `t` if it is at `x` before its moves at time `t`, or one
of its moves at time `t` goes to `x`. -/
def Visits (schedule : Schedule n) (t : Time) (x : Fin n) : Prop :=
  schedule.positionBefore t = x ∨ ∃ move ∈ schedule.moves, move.time = t ∧ move.target = x

/-- A request is served the first time the server visits its point, at or after its arrival.
Arrivals at a time come before the moves at that time. -/
def serviceTime (schedule : Schedule n) (request : Request n) : Time :=
  sInf {t | request.arrival ≤ t ∧ schedule.Visits t request.position}

/-- The distance the server travels in the instance's metric space. -/
def moveCost (schedule : Schedule n) (input : Instance n) : Cost :=
  input.metric.pathLength (schedule.start :: schedule.moves.map Move.target)

/-- The delay cost of all requests. -/
def delayCost (schedule : Schedule n) (input : Instance n) : Cost :=
  (input.requests.map fun request =>
    request.delay (schedule.serviceTime request - request.arrival)).sum

def cost (schedule : Schedule n) (input : Instance n) : Cost :=
  schedule.moveCost input + schedule.delayCost input

/-- A schedule is feasible for an instance if it starts at the instance's start point, lists
its moves in chronological order, and serves every request. -/
structure Feasible (schedule : Schedule n) (input : Instance n) : Prop where
  start : schedule.start = input.start
  chronological : schedule.moves.Pairwise fun earlier later => earlier.time ≤ later.time
  served : ∀ request ∈ input.requests,
    ∃ t, request.arrival ≤ t ∧ schedule.Visits t request.position

end Schedule

end

end ServiceWithDelay
