import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Model.ProblemDefinition

/-!
# Online service with delay: algorithms

Deterministic and randomized algorithms, onlineness, nonclairvoyance, and competitiveness.

An algorithm is written for a class of metric spaces, such as the uniform lines. It needs to be feasible, and it is compared with other schedules, only on instances whose
metric space belongs to its class.
-/

namespace ServiceWithDelay

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

variable {n : ℕ}

/-! ## Algorithms, onlineness and nonclairvoyance

An *online* algorithm's moves up to time `t` depend only on the requests that have arrived by `t`.
A *nonclairvoyant* one's depend moreover only on the delay these requests have accumulated by `t`.
-/

/-- A deterministic algorithm for the metric spaces of the class `spaces`: it turns every
instance into a schedule, which is feasible whenever the instance's metric space belongs to the
class. What it does on other instances does not matter. -/
structure Algorithm (spaces : MetricClass) where
  run : {n : ℕ} → Instance n → Schedule n
  feasible : ∀ {n : ℕ} (input : Instance n), input.metric ∈ spaces n → (run input).Feasible input

variable {spaces : MetricClass}

/-- `algorithm input` means `algorithm.run input`. -/
instance : CoeFun (Algorithm spaces) fun _ => {n : ℕ} → Instance n → Schedule n :=
  ⟨fun algorithm => algorithm.run⟩

/-- The moves made by time `t`. -/
def Schedule.upTo (schedule : Schedule n) (t : Time) : Schedule n :=
  ⟨schedule.start, schedule.moves.filter fun move => move.time ≤ t⟩

/-- The requests that have arrived by time `t`. -/
def Instance.upTo (input : Instance n) (t : Time) : Instance n :=
  { input with
    requests := input.requests.filter fun request => request.arrival ≤ t
    chronological := input.chronological.filter _ }

/-- Two requests agree on what they have revealed by time `t`: position, arrival, and the delay
accumulated so far. -/
structure Request.AgreeUpTo (t : Time) (first second : Request n) : Prop where
  position : first.position = second.position
  arrival : first.arrival = second.arrival
  delay : ∀ wait ≤ t - first.arrival, first.delay wait = second.delay wait

/-- Two instances are indistinguishable at time `t`: same metric space and start point, and their
arrived requests agree up to `t`, one by one. -/
structure Instance.AgreeUpTo (first second : Instance n) (t : Time) : Prop where
  metric : first.metric = second.metric
  start : first.start = second.start
  requests : List.Forall₂ (Request.AgreeUpTo t) (first.upTo t).requests (second.upTo t).requests

/-- An algorithm is **online** if instances of its class with the same requests up to time `t`
receive the same moves up to `t`. -/
structure Algorithm.Online (algorithm : Algorithm spaces) : Prop where
  prefixDetermined : ∀ {n : ℕ} (first second : Instance n) (t : Time),
    first.metric ∈ spaces n → first.upTo t = second.upTo t →
      (algorithm first).upTo t = (algorithm second).upTo t

/-- An algorithm is **nonclairvoyant** if instances of its class indistinguishable at time `t`
receive the same moves up to `t`. -/
structure Algorithm.Nonclairvoyant (algorithm : Algorithm spaces) : Prop where
  observationDetermined : ∀ {n : ℕ} (first second : Instance n) (t : Time),
    first.metric ∈ spaces n → first.AgreeUpTo second t →
      (algorithm first).upTo t = (algorithm second).upTo t

/-! ## Randomized algorithms -/

/-- A randomized algorithm for the class `spaces`: a deterministic algorithm for each outcome `ω`
of the random bits, which are drawn from the probability space `Ω` independently of the instance
(an oblivious adversary). -/
structure RandomizedAlgorithm (spaces : MetricClass) (Ω : Type*) [MeasurableSpace Ω] where
  bits : Measure Ω
  isProbability : IsProbabilityMeasure bits
  run : Ω → Algorithm spaces
  /-- The cost on an instance of the class is a random variable, so its expectation is
  defined. -/
  measurable : ∀ {n : ℕ} (input : Instance n), input.metric ∈ spaces n →
    Measurable fun ω => (run ω input).cost input

namespace RandomizedAlgorithm

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A randomized algorithm is **nonclairvoyant** if it is so for every outcome of the bits. -/
def Nonclairvoyant (algorithm : RandomizedAlgorithm spaces Ω) : Prop :=
  ∀ ω, (algorithm.run ω).Nonclairvoyant

def expectedCost (algorithm : RandomizedAlgorithm spaces Ω) (input : Instance n) : ℝ≥0∞ :=
  ∫⁻ ω, (algorithm.run ω input).cost input ∂algorithm.bits

end RandomizedAlgorithm

/-! ## Competitiveness

An algorithm is compared, on every instance of its class, with every feasible schedule, i.e. with
`OPT`. Ratio and additive constant may depend on the number `n` of points.
-/

/-- `algorithm` is **`ratio`-competitive**: on every instance of its class with `n` points, it
costs at most `ratio n` times any feasible schedule, plus a constant depending only on `n`. -/
def Algorithm.Competitive (algorithm : Algorithm spaces) (ratio : ℕ → ℝ≥0) : Prop :=
  ∃ additive : ℕ → Cost, ∀ (n : ℕ) (input : Instance n), input.metric ∈ spaces n →
    ∀ comparator : Schedule n, comparator.Feasible input →
      (algorithm input).cost input ≤ ratio n * comparator.cost input + additive n

/-- A randomized algorithm is **`ratio`-competitive** if this holds for its expected cost. -/
def RandomizedAlgorithm.Competitive {Ω : Type*} [MeasurableSpace Ω]
    (algorithm : RandomizedAlgorithm spaces Ω) (ratio : ℕ → ℝ≥0) : Prop :=
  ∃ additive : ℕ → Cost, ∀ (n : ℕ) (input : Instance n), input.metric ∈ spaces n →
    ∀ comparator : Schedule n, comparator.Feasible input →
      algorithm.expectedCost input ≤ ↑(ratio n * comparator.cost input + additive n)

end

end ServiceWithDelay
