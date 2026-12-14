import Proofs.Line.Lower.Travel
import Proofs.Line.Shared.PathLength

/-!
# The reach of a schedule

Fix a feasible schedule `S` of the random instance; in the lower bound, it is the schedule of a
deterministic nonclairvoyant algorithm. The **reach** of step `t` (of phase `k`) is
`t - min {p : S visits p during step t}`: how far `S` goes back behind the forced path.

**Lemma reach** has two parts:
* a class request that `S` visits in step `t` has gap at most the reach of step `t`
  (`gapAt_le_reach`);
* the reaches of all steps add up to at most the cost of `S` (`sum_reach_add_urgentDelay_le_cost`).
  In the delay model this needs one more argument: if `S` does not visit the point `t` of the
  forced path during step `t`, the forced request of step `t` pays delay at least `2n`, which is
  at least the reach. The delays of the class requests are not used, so the delay of the urgent
  class requests can be added on the left; the late-service lemma needs it.

Also the late and early class requests.
-/

namespace ServiceWithDelay.LowerBound

open scoped NNReal
open Classical

noncomputable section

variable {n m : ℕ}

/-! ## Visits and reach -/

/-- The server visits the point `x` at some time in `[a, b)`. -/
def VisitedIn (S : Schedule (n + 1)) (x : ℕ) (a b : Time) : Prop :=
  ∃ τ : Time, a ≤ τ ∧ τ < b ∧ S.Visits τ (point n x)

/-- The server visits the point `x` during step `t` of phase `k`. -/
def VisitedInStep (S : Schedule (n + 1)) (x k t : ℕ) : Prop :=
  VisitedIn S x (stepTime n k t) (stepTime n k t + 1)

/-- The **reach** of step `t` of phase `k`: `t - p` for the smallest point `p` that the server
visits during the step (`0` if `p ≥ t`). -/
def reach (S : Schedule (n + 1)) (k t : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun x => VisitedInStep S x k t).sup fun x => t - x

/-- Every point `x` visited during step `t` has `t - x ≤ reach`. -/
theorem sub_le_reach {S : Schedule (n + 1)} {x k t : ℕ} (hx : x ≤ n)
    (h : VisitedInStep S x k t) : t - x ≤ reach S k t :=
  Finset.le_sup (f := fun x => t - x)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hx), h⟩)

/-- **Lemma reach, first part**: a class request visited in step `t` of its phase has gap at most
the reach of step `t`. -/
theorem gapAt_le_reach {S : Schedule (n + 1)} {q : ClassRequest n m} {t : ℕ}
    (h : VisitedInStep S q.position q.phase t) : q.gapAt t ≤ reach S q.phase t :=
  sub_le_reach q.position_le h

/-- The reach of step `t` is at most `t`. -/
theorem reach_le (S : Schedule (n + 1)) (k t : ℕ) : reach S k t ≤ t :=
  Finset.sup_le fun _ _ => Nat.sub_le _ _

/-! ## The reach is paid by travel or by the forced request -/

/-- The delay that request `r` pays in schedule `S`. -/
def paidDelay (S : Schedule (n + 1)) (r : Request (n + 1)) : ℝ≥0 :=
  r.delay (S.serviceTime r - r.arrival)

/-- The reach of step `t ≤ n` is at most the distance travelled during the step plus the delay of
the forced request of the step: if the server visits the forced point `t`, it travels from the
smallest visited point to `t` (or back); otherwise the forced request pays delay `2n ≥ t`. -/
theorem reach_le_travel_add_forcedDelay (hn : 0 < n) {S : Schedule (n + 1)}
    {ω : ClassRequest n m → Bool} (hS : S.Feasible (randomInstance n m hn ω)) (k : Fin m) {t : ℕ}
    (ht : t ≤ n) :
    (reach S k t : ℝ≥0) ≤
      travel S (uniformLine (n + 1)) (k * (n + 2) + t) + paidDelay S (forcedRequest n hn k t) := by
  by_cases hv : VisitedInStep S t k t
  · -- the server visits `t`, so it travels at least `t - x` for every visited `x`
    refine le_add_right ?_
    rcases ((Finset.range (n + 1)).filter fun x => VisitedInStep S x k t).eq_empty_or_nonempty
      with hempty | hne
    · simp [reach, hempty]
    obtain ⟨x, hx, hreach⟩ := Finset.exists_mem_eq_sup _ hne fun x => t - x
    rw [reach, hreach]
    obtain ⟨hxn, τ, h1, h2, h3⟩ := Finset.mem_filter.mp hx
    obtain ⟨τ', h1', h2', h3'⟩ := hv
    rcases le_total x t with hxt | htx
    · have hd := dist_le_travel (uniformLine (n + 1)) hS.chronological (s := k * (n + 2) + t)
        ⟨h1, by simpa [stepTime] using h2⟩ ⟨h1', by simpa [stepTime] using h2'⟩ h3 h3'
      have := dist_point_add (n := n) (a := x) (d := t - x) (by omega)
      rw [show x + (t - x) = t by omega] at this
      rwa [this] at hd
    · simp [Nat.sub_eq_zero_of_le htx]
  · -- otherwise the forced request of step `t` pays delay at least `2n`
    refine le_add_left (le_trans ?_ (two_mul_le_delay (σ := 0) rfl
      (hS.served _ (mem_requests.mpr (Or.inl ⟨k, t, ht, rfl⟩))) ?_))
    · have := reach_le S k t
      exact_mod_cast (by omega : reach S k t ≤ 2 * n)
    · intro τ h1 h2 hτ
      exact hv ⟨τ, h1, by simpa [forcedRequest, steepRequest] using h2,
        by simpa [forcedRequest, steepRequest] using hτ⟩

/-! ## Summing over all steps -/

theorem sum_map_range (N : ℕ) (f : ℕ → ℝ≥0) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- Global steps are pairs (phase, step of the phase). -/
theorem sum_range_mul (m n : ℕ) (g : ℕ → ℕ → ℝ≥0) :
    ∑ s ∈ Finset.range (m * (n + 2)), g (s / (n + 2)) (s % (n + 2)) =
      ∑ k ∈ Finset.range m, ∑ t ∈ Finset.range (n + 2), g k t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_mul, one_mul, Finset.sum_range_add (fun s => g (s / (n + 2)) (s % (n + 2))), ih,
      Finset.sum_range_succ (fun k => ∑ t ∈ Finset.range (n + 2), g k t) m]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < n + 2 := Finset.mem_range.mp ht
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt ht',
      Nat.mod_eq_of_lt ht', add_zero]

/-- The travel in the steps `0, …, n` of all phases is at most the move cost. -/
theorem sum_travel_steps_le_moveCost (hn : 0 < n) {S : Schedule (n + 1)}
    {ω : ClassRequest n m → Bool} (hS : S.Feasible (randomInstance n m hn ω)) :
    ∑ k : Fin m, ∑ t ∈ Finset.range (n + 1), travel S (uniformLine (n + 1)) (k * (n + 2) + t) ≤
      S.moveCost (randomInstance n m hn ω) := by
  refine le_trans ?_ (sum_travel_le_moveCost _ hS.chronological (m * (n + 2)))
  change _ ≤ ∑ s ∈ Finset.range (m * (n + 2)), travel S (uniformLine (n + 1)) s
  have h := sum_range_mul m n fun k t => travel S (uniformLine (n + 1)) (k * (n + 2) + t)
  simp only [Nat.div_add_mod'] at h
  rw [h, Fin.sum_univ_eq_sum_range (fun k => ∑ t ∈ Finset.range (n + 1),
    travel S (uniformLine (n + 1)) (k * (n + 2) + t))]
  exact Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))

/-- The delay cost, split into the forced requests and the class requests. -/
theorem delayCost_eq (hn : 0 < n) (S : Schedule (n + 1)) (ω : ClassRequest n m → Bool) :
    S.delayCost (randomInstance n m hn ω) =
      ∑ k : Fin m, ∑ t ∈ Finset.range (n + 1), paidDelay S (forcedRequest n hn k t) +
        ∑ q : ClassRequest n m, paidDelay S (q.request hn ω) := by
  change ((requests n m hn ω).map (paidDelay S)).sum = _
  unfold requests
  rw [sum_map_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  simp_rw [sum_map_flatMap, sum_map_range]
  unfold requestsAt
  simp_rw [List.map_append, List.sum_append, classRequestsAt, List.map_map, Function.comp_def,
    Finset.sum_map_toList, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_range_succ]
    simp only [show ¬ n + 1 ≤ n by omega, ite_false, List.map_nil, List.sum_nil, add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp [Nat.le_of_lt_succ (Finset.mem_range.mp ht)]
  · -- the class requests, by phase and arrival step
    rw [← Finset.sum_fiberwise_of_maps_to (g := ClassRequest.phase) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := ClassRequest.arrivalStep)
      (t := Finset.range (n + 2)) (s := Finset.univ.filter fun q => q.phase = k)
      (fun q _ => Finset.mem_range.mpr (by have := q.arrivalStep_le; omega))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.filter_filter]

/-- The delay of the urgent class requests. -/
def urgentDelay (hn : 0 < n) (S : Schedule (n + 1)) (ω : ClassRequest n m → Bool) : ℝ≥0 :=
  ∑ q : ClassRequest n m, if ω q then paidDelay S (q.request hn ω) else 0

/-- **Lemma reach, second part**: the reaches of all steps, plus the delay of the urgent class
requests, add up to at most the cost of a feasible schedule. -/
theorem sum_reach_add_urgentDelay_le_cost (hn : 0 < n) {S : Schedule (n + 1)}
    {ω : ClassRequest n m → Bool} (hS : S.Feasible (randomInstance n m hn ω)) :
    ((∑ k : Fin m, ∑ t ∈ Finset.range (n + 1), reach S k t : ℕ) : ℝ≥0) + urgentDelay hn S ω ≤
      S.cost (randomInstance n m hn ω) := by
  push_cast
  rw [Schedule.cost, delayCost_eq, ← add_assoc]
  refine add_le_add ?_ (Finset.sum_le_sum fun q _ => by split_ifs <;> simp)
  calc ∑ k : Fin m, ∑ t ∈ Finset.range (n + 1), (reach S k t : ℝ≥0)
      ≤ ∑ k : Fin m, ∑ t ∈ Finset.range (n + 1),
          (travel S (uniformLine (n + 1)) (k * (n + 2) + t) +
            paidDelay S (forcedRequest n hn k t)) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun t ht =>
          reach_le_travel_add_forcedDelay hn hS k (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
    _ = _ := by simp only [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add_left (sum_travel_steps_le_moveCost hn hS) _

/-! ## Late and early class requests -/

/-- A class request is **late** if the server does not visit it before the step in which it is
due if urgent (when its gap is `g_{j+1}`); otherwise it is **early**. -/
def late (S : Schedule (n + 1)) (q : ClassRequest n m) : Bool :=
  decide (¬ VisitedIn S q.position q.arrival q.due)

theorem late_eq_false_iff {S : Schedule (n + 1)} {q : ClassRequest n m} :
    late S q = false ↔ VisitedIn S q.position q.arrival q.due := by
  simp [late]

/-- For an early request, a step of its phase, before it is due, in which the server visits it. -/
def visitStep (S : Schedule (n + 1)) (q : ClassRequest n m) : ℕ :=
  if h : VisitedIn S q.position q.arrival q.due then ⌊h.choose⌋₊ - q.phase * (n + 2) else 0

theorem visitStep_spec {S : Schedule (n + 1)} {q : ClassRequest n m} (hq : late S q = false) :
    q.arrivalStep ≤ visitStep S q ∧ visitStep S q < q.dueStep ∧
      VisitedInStep S q.position q.phase (visitStep S q) := by
  have hv := late_eq_false_iff.mp hq
  have hs : visitStep S q = ⌊hv.choose⌋₊ - q.phase * (n + 2) := dite_eq_left hv
  obtain ⟨h1, h2, h3⟩ := hv.choose_spec
  set τ := hv.choose
  simp only [ClassRequest.arrival, ClassRequest.due, stepTime] at h1 h2
  have f1 : q.phase * (n + 2) + q.arrivalStep ≤ ⌊τ⌋₊ := Nat.le_floor h1
  have f2 : ⌊τ⌋₊ < q.phase * (n + 2) + q.dueStep := (Nat.floor_lt zero_le).mpr h2
  have e : q.phase * (n + 2) + (⌊τ⌋₊ - q.phase * (n + 2)) = ⌊τ⌋₊ := by omega
  rw [hs]
  refine ⟨by omega, by omega, τ, ?_, ?_, h3⟩
  · simp only [stepTime, e]; exact Nat.floor_le zero_le
  · simp only [stepTime, e]; exact Nat.lt_floor_add_one _

end

end ServiceWithDelay.LowerBound
