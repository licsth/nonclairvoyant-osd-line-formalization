import Proofs.Line.Upper.Main.Timeline
import Proofs.Line.Upper.Main.Pending
import Proofs.Line.Upper.Main.Downcrossings

/-!
# The setting: services by index, and the timeline of the run

The services of ReluctantSweeper's run on an instance are numbered `0, 1, …` (`ev j`). This file
collects what the analysis uses about them, by index:

* each service starts at a state of the run with the invariants, the delay invariant, and with
  the service as its next action (`ev_spec`); later services start at states of the run from
  earlier ones (`ev_run`), and come no earlier (`ev_time_mono`);
* the timeline of the run against a comparator `S` (`snap k`, the `k`-th snapshot), with the
  position `pos j` of the `j`-th service (`snap_pos`, `pos_strictMono`), the comparator's visits
  (`exists_visit_snaps`), and the travel of the offset (`pathLength_offsets_le`).
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

variable (input : Instance n) (S : Schedule n)

/-- The number of services of the run. -/
abbrev numServices : ℕ := (allServices input).length

/-- The `j`-th service of the run: the state at its start, and its time. -/
def ev (j : ℕ) : State n × Time := (allServices input).getD j (initialState input, 0)

theorem ev_eq {j : ℕ} (hj : j < numServices input) : ev input j = (allServices input)[j] :=
  List.getD_eq_getElem _ _ hj

theorem ev_mem {j : ℕ} (hj : j < numServices input) : ev input j ∈ allServices input := by
  rw [ev_eq input hj]; exact List.getElem_mem hj

variable {input} in
/-- Each service starts at a state with the invariants and the delay invariant, whose next action is
the service. -/
theorem ev_spec {j : ℕ} (hj : j < numServices input) :
    Inv input (ev input j).1 ∧ nextAction? (ev input j).1 = some (.service (ev input j).2) ∧
      DelayBounded (ev input j).1 (ev input j).2 :=
  delayBounded_services input (inv_initial input) (delayBounded_initial input) _
    (ev_mem input hj)

variable {input} in
/-- A later service starts at a state of the run from the end of an earlier one. -/
theorem ev_run_step {j₁ j₂ : ℕ} (h12 : j₁ < j₂) (hj₂ : j₂ < numServices input) :
    ∃ k, run input k (step input (ev input j₁).1 (.service (ev input j₁).2)) = (ev input j₂).1 := by
  have hpw := (services_run input (2 * input.requests.length) (initialState input)).2
  rw [List.pairwise_iff_getElem] at hpw
  rw [ev_eq input (h12.trans hj₂), ev_eq input hj₂]
  exact hpw j₁ j₂ (h12.trans hj₂) hj₂ h12

variable {input} in
/-- A later service starts at a state of the run from an earlier one. -/
theorem ev_run {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (hj₂ : j₂ < numServices input) :
    ∃ k, run input k (ev input j₁).1 = (ev input j₂).1 := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact ⟨0, rfl⟩
  · obtain ⟨k, hk⟩ := ev_run_step hlt hj₂
    refine ⟨1 + k, ?_⟩
    rw [run_add, run_succ_of_some (ev_spec (hlt.trans hj₂)).2.1]
    exact hk

variable {input} in
/-- Later services come no earlier. -/
theorem ev_time_mono {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (hj₂ : j₂ < numServices input) :
    (ev input j₁).2 ≤ (ev input j₂).2 := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hs := services_sorted (inv_initial input) (2 * input.requests.length)
    rw [List.pairwise_iff_getElem] at hs
    rw [ev_eq input (hlt.trans hj₂), ev_eq input hj₂]
    exact hs j₁ j₂ (hlt.trans hj₂) hj₂ hlt

/-! ## The timeline of the run -/

/-- The timeline of ReluctantSweeper's run against the comparator `S`. -/
def tl : List (ℝ × ℝ) :=
  timeline input (coord S.start) ((initialState input).home : ℝ) S.moves (allServices input)

/-- The `k`-th snapshot `(o, h)` of the timeline. -/
def snap (k : ℕ) : ℝ × ℝ := (tl input S).getD k (0, 0)

/-- The position on the timeline of the snapshot just before the `j`-th service. -/
def pos (j : ℕ) : ℕ := (servicePositions S.moves (allServices input)).getD j 0

/-- The offset `o - h` at the `k`-th snapshot. -/
def off (k : ℕ) : ℝ := offsetOf (snap input S k)

variable {input S}

theorem pos_lt_length {j : ℕ} (hj : j < numServices input) : pos input S j < (tl input S).length :=
  (servicePositions_spec input _ _ _ _ j hj).1

theorem pos_strictMono {j₁ j₂ : ℕ} (h12 : j₁ < j₂) (hj₂ : j₂ < numServices input) :
    pos input S j₁ < pos input S j₂ := by
  induction j₂ with
  | zero => omega
  | succ j ih =>
      have hj : j < numServices input := Nat.lt_of_succ_lt hj₂
      have hstep := (servicePositions_spec input _ (coord S.start) ((initialState input).home : ℝ)
        S.moves j
        hj).2 hj₂
      rcases Nat.lt_succ_iff_lt_or_eq.1 h12 with hlt | rfl
      · exact (ih hlt hj).trans hstep
      · exact hstep

theorem pos_mono {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (hj₂ : j₂ < numServices input) :
    pos input S j₁ ≤ pos input S j₂ := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (pos_strictMono hlt hj₂).le

/-- **The services on the timeline**: just before the `j`-th service, the comparator is at
`optPos S t_j` and the home at the service's home. -/
theorem snap_pos (feasible : S.Feasible input) {j : ℕ} (hj : j < numServices input) :
    snap input S (pos input S j) = (optPos S (ev input j).2, ((ev input j).1.home : ℝ)) := by
  unfold snap pos tl
  rw [getD_servicePositions input _ _ _ _ (homeChain_services input _ _)
    (services_sorted (inv_initial input) _) feasible.chronological j hj, ev_eq input hj]
  rfl

/-- **The comparator's visits on the timeline**: a point that the comparator visits at a time
`τ ≤ t_{j₀}` lies between the `o` of two snapshots that lie after the services before `τ` and no
later than the first service `j'` at or after `τ`, with the home of that service. -/
theorem exists_visit_snaps (feasible : S.Feasible input) {j₀ : ℕ} (hj₀ : j₀ < numServices input)
    {τ : Time} (hτ : τ ≤ (ev input j₀).2) {x : Fin n} (hvis : S.Visits τ x) :
    ∃ j' ≤ j₀, (∀ j < j', (ev input j).2 < τ) ∧ τ ≤ (ev input j').2 ∧
      ∃ k₁ k₂, coord x ∈ Set.uIcc (snap input S k₁).1 (snap input S k₂).1 ∧
        (snap input S k₁).2 = (ev input j').1.home ∧ (snap input S k₂).2 = (ev input j').1.home ∧
        (∀ j < j', pos input S j < k₁ ∧ pos input S j < k₂) ∧
        k₁ ≤ pos input S j' ∧ k₂ ≤ pos input S j' := by
  have hex : ∃ j, τ ≤ (ev input j).2 ∧ j < numServices input := ⟨j₀, hτ, hj₀⟩
  set j' := Nat.find hex
  obtain ⟨hj'τ, hj'⟩ := Nat.find_spec hex
  have hj'j₀ : j' ≤ j₀ := Nat.find_min' hex ⟨hτ, hj₀⟩
  have hbefore : ∀ j < j', (ev input j).2 < τ := fun j hj =>
    lt_of_not_ge fun hle => Nat.find_min hex hj ⟨hle, by omega⟩
  have key := fun w (hw : w ∈ (S.stopsAt τ).map coord) =>
    exists_snap_of_stop input (allServices input)
    (coord S.start) ((initialState input).home : ℝ) S.moves (homeChain_services input _ _)
    feasible.chronological τ j' hj'
    (fun j hj => by rw [← ev_eq input (by omega)]; exact hbefore j hj)
    (by rw [← ev_eq input hj']; exact hj'τ) w (by rw [stopsOf_eq]; exact hw)
  have hx := List.mem_map_of_mem (f := coord) (Schedule.visits_iff_mem_stopsAt.mp hvis)
  obtain ⟨k₁, hk₁, hb₁, ha₁⟩ := key (coord x) hx
  obtain ⟨k₂, hk₂, hb₂, ha₂⟩ := key (coord x) hx
  rw [← ev_eq input hj'] at hk₁ hk₂
  refine ⟨j', hj'j₀, hbefore, hj'τ, k₁, k₂, ?_, ?_, ?_, fun j hj => ⟨hb₁ j hj, hb₂ j hj⟩,
    ha₁, ha₂⟩
  · unfold snap tl; rw [hk₁, hk₂]; exact Set.left_mem_uIcc
  · unfold snap tl; rw [hk₁]
  · unfold snap tl; rw [hk₂]

/-- **The travel of the offset**: `len(o - h) ≤ OPT_move + M_end`. -/
theorem pathLength_offsets_le (hline : input.metric = uniformLine n)
    (feasible : S.Feasible input) :
    (pathLength ((tl input S).map offsetOf) : ℝ) ≤ S.moveCost input + totalVirtualMotion input := by
  have h := pathLength_timeline_le input (allServices input) (coord S.start)
    ((initialState input).home : ℝ) S.moves (homeChain_services input _ _) feasible.chronological
  have hsteps : ((allServices input).map fun e =>
      |(nextHome e.1 e.2 : ℝ) - e.1.home|).sum =
      ((allServices input).map (homeMove)).sum := by
    congr 1
    refine List.map_congr_left fun e he => ?_
    unfold homeMove
    rw [nextHome_eq (services_spec he).1]
    push_cast
    rcases side_eq e.1 e.2 with hσ | hσ <;> rw [hσ] <;> simp
  rw [hsteps] at h
  have := homeMoves_le input
  unfold tl
  rw [Line.moveCost_eq S hline, List.map_cons, List.map_map]
  exact h.trans (add_le_add (le_of_eq rfl) this)

theorem sum_range_offsets (input : Instance n) (S : Schedule n) :
    ∑ k ∈ Finset.range ((tl input S).length - 1), |off input S (k + 1) - off input S k| =
      pathLength ((tl input S).map offsetOf) := by
  rw [← sum_range_abs_eq_pathLength, List.length_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ n, (List.map offsetOf (tl input S)).getD n 0 =
      offsetOf ((tl input S).getD n (0, 0)) := by
    intro n
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (tl input S)[n]? <;> simp [offsetOf]
  unfold off snap
  rw [e, e]

end

end ServiceWithDelay.ReluctantSweeper
