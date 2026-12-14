import Model.Algorithms
import Proofs.Line.Lower.Parameters
import Proofs.Line.Lower.Coins
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The random instance

The instance of the lower bound on the uniform line with the `n + 1` points `0, …, n`
(`uniformLine (n + 1)`), with `c = classes n` classes and arrival gaps `g_j = (c+1)^j`. The
server starts at point `0`. Step `t` is the time interval `[t, t+1)`. In each step `t ≤ n`:
* the **forced request** arrives at point `t`, with deadline `t`; these form the forced path;
* for each class `j < c` with `t ∈ {g_j, 2g_j, 3g_j, …}` and `t + c g_j ≤ n`, a **class request**
  arrives at point `t - g_j`, i.e. at gap `g_j` behind the forced path. It is **urgent** with
  probability `1/c`, independently of all others, and then its deadline is `t + c g_j`, when its
  gap is `(c+1) g_j = g_{j+1}`. Otherwise its deadline is `n + 1`, after the forced path.

**Index shift.** Point `p` here is point `p + 1` of the paper, step `t` here is the paper's step
`t + 1`, and class `j` here is the paper's class `j + 1`. So the paper's `n` is `n + 1` here, and
its condition `(c+1)^c ≤ (n-1)/2` is `2 (c+1)^c ≤ n`.

Two changes that the model forces:
* **Steep delays.** The model has only continuous delay, so a request with deadline `d` gets the
  delay function that is `0` up to `d` and then grows with slope `2n`.
* **Phases.** The model's competitive ratio allows an additive constant, so the instance is
  repeated in `m` phases with independent coins. Phase `k < m` occupies the steps `0, …, n+1`,
  which are the time intervals starting at `k(n+2), …, k(n+2) + n + 1`.

The coins are one `Bool` per class request (`true` = urgent); their law is `weight (urgentProb n)`
from `Coins.lean`, with `urgentProb n = 1/c`.
-/

namespace ServiceWithDelay.LowerBound

open scoped NNReal

noncomputable section

/-! ## Points and steep delay functions -/

/-- The natural `k ≤ n` as a point of the line `{0, …, n}` (larger naturals become `n`). -/
def point (n k : ℕ) : Fin (n + 1) := ⟨min k n, by omega⟩

theorem point_val {n k : ℕ} (h : k ≤ n) : (point n k : ℕ) = k := by simp [point, h]

/-- The distance between the points `a` and `a + d` of the uniform line. -/
theorem dist_point_add {n a d : ℕ} (h : a + d ≤ n) :
    (uniformLine (n + 1)).dist (point n a) (point n (a + d)) = d := by
  ext; simp [uniformLine, point_val h, point_val (le_of_add_le_left h), NNReal.coe_natCast]

/-- The delay function of a request whose deadline is `slack` after its arrival: `0` up to the
deadline, then slope `2n`. -/
def steepDelay (n : ℕ) (slack wait : Time) : Cost := 2 * n * (wait - slack)

theorem steepDelay_continuous (n : ℕ) (slack : Time) : Continuous (steepDelay n slack) :=
  continuous_const.mul (continuous_id.sub continuous_const)

theorem steepDelay_mono (n : ℕ) (slack : Time) : Monotone (steepDelay n slack) :=
  fun _ _ h => by unfold steepDelay; gcongr

theorem steepDelay_eq_zero {n : ℕ} {slack wait : Time} (h : wait ≤ slack) :
    steepDelay n slack wait = 0 := by
  simp [steepDelay, tsub_eq_zero_of_le h]

theorem steepDelay_unbounded {n : ℕ} (hn : 0 < n) (slack bound : Time) :
    ∃ wait, bound ≤ steepDelay n slack wait := by
  refine ⟨bound + slack, ?_⟩
  simp only [steepDelay, add_tsub_cancel_right]
  exact le_mul_of_one_le_left zero_le
    (one_le_mul_of_one_le_of_one_le one_le_two (by exact_mod_cast hn))

/-- A request at `position`, arriving at `arrival`, with deadline `slack` after its arrival. -/
def steepRequest (n : ℕ) (hn : 0 < n) (position : ℕ) (arrival slack : Time) : Request (n + 1) where
  position := point n position
  arrival := arrival
  delay := steepDelay n slack
  delay_continuous := steepDelay_continuous n slack
  delay_mono := steepDelay_mono n slack
  delay_zero := steepDelay_eq_zero zero_le
  delay_unbounded := steepDelay_unbounded hn slack

/-! ## Steps and requests -/

/-- The time of step `t` of phase `k`: phases occupy `n + 2` steps each. -/
def stepTime (n k t : ℕ) : Time := ((k * (n + 2) + t : ℕ) : Time)

theorem stepTime_le_stepTime {n k t k' t' : ℕ} (h : k * (n + 2) + t ≤ k' * (n + 2) + t') :
    stepTime n k t ≤ stepTime n k' t' := by
  unfold stepTime; exact_mod_cast h

/-- Steps of an earlier phase come before the steps of a later one. -/
theorem phase_lt {n k k' t t' : ℕ} (hk : k < k') (ht : t ≤ n + 1) :
    k * (n + 2) + t ≤ k' * (n + 2) + t' := by
  have : (k + 1) * (n + 2) ≤ k' * (n + 2) := Nat.mul_le_mul_right _ hk
  rw [add_mul] at this
  omega

/-- Items listed phase by phase and step by step, each at the time of its step, are listed in
chronological order. -/
theorem pairwise_flatMap_steps {α : Type*} {n m : ℕ} (time : α → Time) (f : Fin m → ℕ → List α)
    (hf : ∀ k t a, a ∈ f k t → time a = stepTime n k t) :
    ((List.finRange m).flatMap fun k => (List.range (n + 2)).flatMap (f k)).Pairwise
      fun earlier later => time earlier ≤ time later := by
  rw [List.pairwise_flatMap]
  refine ⟨fun k _ => ?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun t _ => List.pairwise_of_forall_mem_list fun a ha b hb => ?_, ?_⟩
    · rw [hf k t a ha, hf k t b hb]
    · refine List.pairwise_lt_range.imp_of_mem fun {t t'} _ _ htt' a ha b hb => ?_
      rw [hf k t a ha, hf k t' b hb]
      exact stepTime_le_stepTime (by omega)
  · refine (List.pairwise_lt_finRange m).imp_of_mem fun {k k'} _ _ hkk' a ha b hb => ?_
    obtain ⟨t, ht, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨t', _, hb⟩ := List.mem_flatMap.mp hb
    rw [hf k t a ha, hf k' t' b hb]
    exact stepTime_le_stepTime (phase_lt hkk' (by simp at ht; omega))

/-- The forced request of step `t ≤ n` of phase `k`: at point `t`, with deadline `t`, i.e. on
arrival. -/
def forcedRequest (n : ℕ) (hn : 0 < n) (k t : ℕ) : Request (n + 1) :=
  steepRequest n hn t (stepTime n k t) 0

/-- A class request of the random instance with `m` phases: its phase, its class `j < c` and its
index `i`; it arrives in step `(i+1) g_j` of its phase. -/
structure ClassRequest (n m : ℕ) where
  phase : Fin m
  cls : Fin (classes n)
  index : Fin (count (classes n) n cls)
  deriving DecidableEq, Fintype

namespace ClassRequest

variable {n m : ℕ}

/-- The arrival gap `g_j` of the request's class. -/
def gap (q : ClassRequest n m) : ℕ := LowerBound.gap (classes n) q.cls

/-- The step of its phase in which the request arrives: `a = (i+1) g_j`. -/
def arrivalStep (q : ClassRequest n m) : ℕ := (q.index + 1) * q.gap

/-- The step `a + c g_j` in which the request is due if it is urgent. -/
def dueStep (q : ClassRequest n m) : ℕ := q.arrivalStep + classes n * q.gap

/-- The point `a - g_j = i g_j` of the request. -/
def position (q : ClassRequest n m) : ℕ := q.index * q.gap

/-- The **gap** of the request in step `t`: `t - p`, how far it lies behind the forced path. -/
def gapAt (q : ClassRequest n m) (t : ℕ) : ℕ := t - q.position

/-- Every class request is due by step `n`: `a + c g_j ≤ n`. -/
theorem dueStep_le (q : ClassRequest n m) : q.dueStep ≤ n := by
  have hi := q.index.2
  unfold count at hi
  change _ < n / q.gap - classes n at hi
  have h1 : (q.index + 1 + classes n) * q.gap ≤ n / q.gap * q.gap :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 := Nat.div_mul_le_self n q.gap
  unfold dueStep arrivalStep
  rw [add_mul] at h1
  unfold gap at *
  linarith

theorem arrivalStep_le (q : ClassRequest n m) : q.arrivalStep ≤ n :=
  le_trans (Nat.le_add_right _ _) q.dueStep_le

/-- The request arrives at gap `g_j` behind the forced path: `p + g_j = a`. -/
theorem position_add_gap (q : ClassRequest n m) : q.position + q.gap = q.arrivalStep := by
  unfold position arrivalStep; ring

theorem position_le (q : ClassRequest n m) : q.position ≤ n := by
  have := q.position_add_gap; have := q.arrivalStep_le; omega

/-- In its due step, the gap of the request is `(c+1) g_j = g_{j+1}`. -/
theorem gapAt_dueStep (q : ClassRequest n m) :
    q.gapAt q.dueStep = LowerBound.gap (classes n) (q.cls + 1) := by
  have := q.position_add_gap
  unfold gapAt dueStep; rw [gap_succ]; unfold gap at *
  rw [add_mul, one_mul]; omega

/-- Class requests are determined by their phase, class and index. -/
theorem ext' {q q' : ClassRequest n m} (hp : q.phase = q'.phase)
    (hc : q.cls = q'.cls) (hi : (q.index : ℕ) = q'.index) : q = q' := by
  obtain ⟨p, c, i⟩ := q
  obtain ⟨p', c', i'⟩ := q'
  simp only at hp hc hi
  subst hp hc
  rw [Fin.ext hi]

/-- The time at which the request arrives. -/
def arrival (q : ClassRequest n m) : Time := stepTime n q.phase q.arrivalStep

/-- The time at which the request is due if it is urgent. -/
def due (q : ClassRequest n m) : Time := stepTime n q.phase q.dueStep

/-- The request's deadline, measured from its arrival: `c g_j` if it is urgent, and up to step
`n + 1` of its phase otherwise. -/
def slack (ω : ClassRequest n m → Bool) (q : ClassRequest n m) : Time :=
  if ω q then ((classes n * q.gap : ℕ) : Time) else ((n + 1 - q.arrivalStep : ℕ) : Time)

/-- The class request `q` as a request of the instance with coins `ω`. -/
def request (hn : 0 < n) (ω : ClassRequest n m → Bool) (q : ClassRequest n m) : Request (n + 1) :=
  steepRequest n hn q.position q.arrival (slack ω q)

end ClassRequest

/-- The class requests as the triples (phase, class, index). -/
def ClassRequest.equivSigma {n m : ℕ} :
    ClassRequest n m ≃ (_ : Fin m) × (j : Fin (classes n)) × Fin (count (classes n) n j) where
  toFun q := ⟨q.phase, q.cls, q.index⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The class requests arriving in step `t` of phase `k`, in any fixed order. -/
def classRequestsAt (n m : ℕ) (k : Fin m) (t : ℕ) : List (ClassRequest n m) :=
  (Finset.univ.filter fun q : ClassRequest n m => q.phase = k ∧ q.arrivalStep = t).toList

theorem mem_classRequestsAt {n m : ℕ} {k : Fin m} {t : ℕ} {q : ClassRequest n m} :
    q ∈ classRequestsAt n m k t ↔ q.phase = k ∧ q.arrivalStep = t := by
  simp [classRequestsAt]

/-- The requests arriving in step `t` of phase `k`: the forced request (for `t ≤ n`) and the class
requests. -/
def requestsAt (n m : ℕ) (hn : 0 < n) (ω : ClassRequest n m → Bool) (k : Fin m) (t : ℕ) :
    List (Request (n + 1)) :=
  (if t ≤ n then [forcedRequest n hn k t] else []) ++
    (classRequestsAt n m k t).map (ClassRequest.request hn ω)

/-- All requests, in order of arrival: phase by phase, step by step. -/
def requests (n m : ℕ) (hn : 0 < n) (ω : ClassRequest n m → Bool) : List (Request (n + 1)) :=
  (List.finRange m).flatMap fun k => (List.range (n + 2)).flatMap fun t => requestsAt n m hn ω k t

/-- Every request arriving in step `t` of phase `k` arrives at time `stepTime n k t`. -/
theorem arrival_of_mem_requestsAt {n m : ℕ} {hn : 0 < n} {ω : ClassRequest n m → Bool}
    {k : Fin m} {t : ℕ} {r : Request (n + 1)} (hr : r ∈ requestsAt n m hn ω k t) :
    r.arrival = stepTime n k t := by
  unfold requestsAt at hr
  rcases List.mem_append.mp hr with h | h
  · split_ifs at h <;> simp_all [forcedRequest, steepRequest]
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    obtain ⟨hk, ht⟩ := mem_classRequestsAt.mp hq
    simp [ClassRequest.request, steepRequest, ClassRequest.arrival, hk, ht]

/-- The requests are listed in order of arrival. -/
theorem requests_chronological (n m : ℕ) (hn : 0 < n) (ω : ClassRequest n m → Bool) :
    (requests n m hn ω).Pairwise fun earlier later => earlier.arrival ≤ later.arrival :=
  pairwise_flatMap_steps Request.arrival _ fun _ _ _ => arrival_of_mem_requestsAt

/-- A request of the instance is a forced request or a class request. -/
theorem mem_requests {n m : ℕ} {hn : 0 < n} {ω : ClassRequest n m → Bool} {r : Request (n + 1)} :
    r ∈ requests n m hn ω ↔
      (∃ (k : Fin m) (t : ℕ), t ≤ n ∧ r = forcedRequest n hn k t) ∨
        ∃ q : ClassRequest n m, r = q.request hn ω := by
  unfold requests requestsAt
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_range, true_and, List.mem_append,
    List.mem_map, mem_classRequestsAt]
  constructor
  · rintro ⟨k, t, ht, h | ⟨q, ⟨-, -⟩, rfl⟩⟩
    · split_ifs at h with htn
      · exact Or.inl ⟨k, t, htn, by simpa using h⟩
      · simp at h
    · exact Or.inr ⟨q, rfl⟩
  · rintro (⟨k, t, ht, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨k, t, by omega, Or.inl (by simp [ht])⟩
    · exact ⟨q.phase, q.arrivalStep, by have := q.arrivalStep_le; omega,
        Or.inr ⟨q, ⟨rfl, rfl⟩, rfl⟩⟩

/-- **The random instance** with `m` phases and coins `ω`, on the uniform line with the `n + 1`
points `0, …, n`, starting at `0`. -/
def randomInstance (n m : ℕ) (hn : 0 < n) (ω : ClassRequest n m → Bool) : Instance (n + 1) where
  metric := uniformLine (n + 1)
  start := point n 0
  requests := requests n m hn ω
  chronological := requests_chronological n m hn ω

/-- The probability `1/c` that a class request is urgent. -/
def urgentProb (n : ℕ) : ℝ≥0 := 1 / classes n

theorem urgentProb_le_one (n : ℕ) : urgentProb n ≤ 1 := by
  unfold urgentProb
  rcases Nat.eq_zero_or_pos (classes n) with h | h
  · simp [h]
  · rw [div_le_one (by positivity)]
    exact_mod_cast h

/-- The expectation of `f` over the coins of the random instance. -/
def expectation {n m : ℕ} (f : (ClassRequest n m → Bool) → ℝ≥0) : ℝ≥0 :=
  ∑ ω, weight (urgentProb n) ω * f ω

end

end ServiceWithDelay.LowerBound
