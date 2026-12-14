import Proofs.Line.Upper.Main.Comparator
import Proofs.Line.Upper.Main.Run
import Proofs.Line.Upper.Cost.Reduction
import Mathlib.Data.List.GetD

/-!
# The timeline of moments

We stretch each time into *moments*: the arrivals, then `OPT`'s walk, then `ALG`'s services
one by one, the home moves being continuous walks. On this timeline the offset `o - h` of the
comparator from the home is continuous; downcrossings of the offset are defined on it.

## Design

Both schedules are finite move lists, so the timeline is a finite list of **snapshots** `(o, h)`,
read as the piecewise linear path through them. Consecutive snapshots differ in only one
coordinate:

* a step of the comparator: `o` moves to the target of its next move, `h` stays;
* a service of `ALG`: `h` moves from the service's home to the new home (the home move, a straight
  walk); the excursion and the sweeps are round trips from the home, so they do not change `h`.

The comparator's moves and `ALG`'s services are merged by time, the comparator first on ties
(`timeline`): before the service at time `t` come the comparator's remaining moves of times `≤ t`.
Arrivals change neither `o` nor `h`, so they have no snapshots.

What the analysis uses, all proved here:

* **services** (`getD_servicePositions`, `servicePositions_spec`): the snapshot at the position of the
  `j`-th service is `(optPos S t_j, h_j)`, the comparator after its walk at `t_j` and the home just
  before the service; the positions increase;
* **visits** (`exists_snap_of_stop`): every stop of the comparator at a time `τ` is the `o` of a
  snapshot that lies after every service of time `< τ` and no later than the first service of time
  `≥ τ`, with the home of that service;
* **travel** (`pathLength_timeline_le`): the offset `o - h` travels at most
  `OPT_move + Σ ℓ`, and `Σ ℓ ≤ M_end` since the home follows the virtual home.

`Setting.lean` instantiates all this for ReluctantSweeper's run (`snap`, `pos`, `off`).
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

/-! ## Construction -/

/-- The moves of `ms` at times `≤ t`. -/
abbrev upTo (ms : List (Move n)) (t : Time) : List (Move n) := ms.filter fun move => move.time ≤ t

/-- The moves of `ms` at times `> t`. -/
abbrev after (ms : List (Move n)) (t : Time) : List (Move n) :=
  ms.filter fun move => ¬ move.time ≤ t

/-- The snapshots while the comparator walks from `o` through `targets`, the home at `h`. -/
def optWalk (o h : ℝ) (targets : List ℝ) : List (ℝ × ℝ) := (o :: targets).map fun a => (a, h)

/-- The **timeline** from the comparator at `o` with remaining moves `ms` and the home at `h`
with remaining services `es`: before each service at time `t`, the comparator's moves of times `≤ t`,
then the service's home move. -/
def timeline (input : Instance n) (o h : ℝ) (ms : List (Move n)) :
    List (State n × Time) → List (ℝ × ℝ)
  | [] => optWalk o h (ms.map place)
  | e :: es => optWalk o h ((upTo ms e.2).map place) ++
      timeline input (((upTo ms e.2).map place).getLastD o)
        (nextHome e.1 e.2) (after ms e.2) es

/-- The positions of the snapshots just before the services. -/
def servicePositions (ms : List (Move n)) : List (State n × Time) → List ℕ
  | [] => []
  | e :: es => (upTo ms e.2).length ::
      (servicePositions (after ms e.2) es).map (· + ((upTo ms e.2).length + 1))

/-- The homes along the services: each service starts at the home the previous one ended at. -/
def HomeChain (input : Instance n) : ℝ → List (State n × Time) → Prop
  | _, [] => True
  | h, e :: es => (e.1.home : ℝ) = h ∧ HomeChain input (nextHome e.1 e.2) es

/-- The offset `o - h` of a snapshot. -/
def offsetOf (p : ℝ × ℝ) : ℝ := p.1 - p.2

/-! ## The services of the run -/

/-- The homes of the services of a run form a chain from the current home. -/
theorem homeChain_services (input : Instance n) :
    ∀ (fuel : ℕ) (state : State n),
      HomeChain input state.home (services input fuel state) := by
  intro fuel
  induction fuel with
  | zero => intro state; simp [services, HomeChain]
  | succ fuel ih =>
      intro state
      cases h : nextAction? state with
      | none => simp [services_succ_none h, HomeChain]
      | some action =>
          cases action with
          | arrival request =>
              rw [services_succ_arrival h]
              exact ih (step input state (.arrival request))
          | service time =>
              rw [services_succ_service h]
              exact ⟨rfl, ih (step input state (.service time))⟩

/-- The services of a run come in chronological order. -/
theorem services_sorted {input : Instance n} {state : State n} (inv : Inv input state) (fuel : ℕ) :
    (services input fuel state).Pairwise fun earlier later => earlier.2 ≤ later.2 := by
  have hall := services_forall (input := input) (fun _ => True) (fun _ _ _ _ _ => trivial) fuel
    state inv trivial
  refine (services_run input fuel state).2.imp_of_mem fun {e e'} he he' ⟨k, hk⟩ => ?_
  obtain ⟨inve, -, hnext⟩ := hall e he
  -- the earlier service ends at its time, and time does not go back along the run
  have h := now_le_run (inv_step inve hnext).1 k
  rw [hk] at h
  exact h.trans (now_le_of_nextServiceTime? (nextAction?_eq_service (hall e' he').2.2).1)

/-! ## Lists -/

theorem pathLength_map_sub (h : ℝ) : ∀ (a : ℝ) (l : List ℝ),
    (pathLength ((a - h) :: l.map fun x => x - h) : ℝ) = pathLength (a :: l)
  | _, [] => by simp [pathLength]
  | a, b :: l => by
      rw [List.map_cons, coe_pathLength_cons_cons, coe_pathLength_cons_cons, pathLength_map_sub h b l,
        sub_sub_sub_cancel_right]

theorem pathLength_append_cons (a b : ℝ) (A B : List ℝ) :
    (pathLength ((a :: A) ++ (b :: B)) : ℝ) =
      pathLength (a :: A) + |A.getLastD a - b| + pathLength (b :: B) := by
  rw [List.cons_append, coe_pathLength_cons_append, coe_pathLength_cons_cons]; ring

theorem getLastD_map_sub (h : ℝ) : ∀ (o : ℝ) (A : List ℝ),
    (A.map fun a => a - h).getLastD (o - h) = A.getLastD o - h
  | _, [] => rfl
  | o, a :: A => by
      simp only [List.map_cons, List.getLastD_cons]
      exact getLastD_map_sub h a A

/-- The path through a list, as a sum over consecutive pairs. -/
theorem sum_range_abs_eq_pathLength : ∀ l : List ℝ,
    ∑ k ∈ Finset.range (l.length - 1), |l.getD (k + 1) 0 - l.getD k 0| = pathLength l
  | [] => by simp [pathLength]
  | [_] => by simp [pathLength]
  | a :: b :: l => by
      have ih := sum_range_abs_eq_pathLength (b :: l)
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [Finset.sum_range_succ', coe_pathLength_cons_cons, ← ih]
      simp only [List.getD_cons_succ, List.getD_cons_zero, zero_add]
      rw [abs_sub_comm]; ring

/-- For chronological moves and `s ≤ t`: the moves after `s` up to `t`. -/
theorem upTo_after {ms : List (Move n)} {s t : Time} :
    upTo (after ms s) t = ms.filter fun move => s < move.time ∧ move.time ≤ t := by
  simp only [List.filter_filter]
  congr 1; funext move; simp [not_le, and_comm]

/-! ## Travel of the offset -/

theorem timeline_ne_nil (input : Instance n) (o h : ℝ) (ms : List (Move n)) :
    ∀ es, ∃ rest, timeline input o h ms es = (o, h) :: rest
  | [] => ⟨_, rfl⟩
  | _ :: _ => ⟨_, rfl⟩

/-- The offset travels at most the comparator's path plus the home moves. -/
theorem pathLength_timeline_le (input : Instance n) :
    ∀ (es : List (State n × Time)) (o h : ℝ) (ms : List (Move n)), HomeChain input h es →
      ms.Pairwise (fun earlier later => earlier.time ≤ later.time) →
      (pathLength ((timeline input o h ms es).map offsetOf) : ℝ) ≤
        pathLength (o :: ms.map place) +
          (es.map fun e => |(nextHome e.1 e.2 : ℝ) - e.1.home|).sum
  | [], o, h, ms, _, _ => by
      have := pathLength_map_sub h o (ms.map place)
      simp only [List.map_map, Function.comp_def] at this
      simp [timeline, optWalk, offsetOf, Function.comp_def, this]
  | e :: es, o, h, ms, ⟨hhome, hchain⟩, hsorted => by
      set A := (upTo ms e.2).map place
      set o' := A.getLastD o
      set h' : ℝ := (nextHome e.1 e.2 : ℝ)
      have ih := pathLength_timeline_le input es o' h' (after ms e.2) hchain
        (hsorted.sublist List.filter_sublist)
      obtain ⟨rest, hrest⟩ := timeline_ne_nil input o' h' (after ms e.2) es
      rw [hrest] at ih
      have hmap : (timeline input o h ms (e :: es)).map offsetOf =
          (o - h) :: (A.map fun a => a - h) ++ (o' - h') :: rest.map offsetOf := by
        have e1 : timeline input o h ms (e :: es) =
            optWalk o h A ++ timeline input o' h' (after ms e.2) es := rfl
        rw [e1, hrest]
        simp [optWalk, offsetOf, Function.comp_def]
      rw [hmap, pathLength_append_cons, getLastD_map_sub, pathLength_map_sub]
      -- the comparator's path splits at `t_e`
      have hms : (pathLength (o :: ms.map place) : ℝ) =
          pathLength (o :: A) + pathLength (o' :: (after ms e.2).map place) := by
        rw [← coe_pathLength_cons_append]
        conv_lhs => rw [filter_le_append_not hsorted e.2]
        rw [List.map_append]
      rw [hms, List.map_cons, List.sum_cons, sub_sub_sub_cancel_left, hhome]
      simp only [List.map_cons, offsetOf] at ih
      linarith

/-! ## The services on the timeline -/

theorem length_optWalk (o h : ℝ) (A : List ℝ) : (optWalk o h A).length = A.length + 1 := by
  simp [optWalk]

theorem getD_cons_length : ∀ (o : ℝ) (A : List ℝ), (o :: A).getD A.length 0 = A.getLastD o
  | _, [] => rfl
  | o, a :: A => by
      rw [List.length_cons, List.getD_cons_succ, getD_cons_length a A, List.getLastD_cons]

theorem getD_optWalk {o h : ℝ} {A : List ℝ} {k : ℕ} (hk : k ≤ A.length) :
    (optWalk o h A).getD k (0, 0) = ((o :: A).getD k 0, h) := by
  unfold optWalk
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
  cases k <;> simp

theorem getD_map_add {l : List ℕ} {c j : ℕ} (hj : j < l.length) :
    (l.map (· + c)).getD j 0 = l.getD j 0 + c := by
  rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getD_eq_getElem _ _ hj]

theorem length_servicePositions (ms : List (Move n)) :
    ∀ es : List (State n × Time), (servicePositions ms es).length = es.length
  | [] => rfl
  | e :: es => by simp [servicePositions, length_servicePositions _ es]

theorem getD_servicePositions_succ (ms : List (Move n)) (e : State n × Time)
    {es : List (State n × Time)}
    {j : ℕ} (hj : j < es.length) :
    (servicePositions ms (e :: es)).getD (j + 1) 0 =
      (servicePositions (after ms e.2) es).getD j 0 + ((upTo ms e.2).length + 1) := by
  rw [servicePositions, List.getD_cons_succ, getD_map_add (by rwa [length_servicePositions])]

/-- The positions of the services lie on the timeline and increase. -/
theorem servicePositions_spec (input : Instance n) :
    ∀ (es : List (State n × Time)) (o h : ℝ) (ms : List (Move n)) (j : ℕ), j < es.length →
      (servicePositions ms es).getD j 0 < (timeline input o h ms es).length ∧
      (j + 1 < es.length →
        (servicePositions ms es).getD j 0 < (servicePositions ms es).getD (j + 1) 0)
  | [], _, _, _, j, hj => by simp at hj
  | e :: es, o, h, ms, j, hj => by
      set A := (upTo ms e.2).map place
      have hlen : (upTo ms e.2).length = A.length := by simp [A]
      have htl : timeline input o h ms (e :: es) = optWalk o h A ++
          timeline input (A.getLastD o) (nextHome e.1 e.2) (after ms e.2) es := rfl
      rw [htl, List.length_append, length_optWalk]
      cases j with
      | zero =>
          refine ⟨by simp [servicePositions, hlen]; omega, fun h1 => ?_⟩
          rw [getD_servicePositions_succ ms e (by simpa using h1)]
          simp [servicePositions]; omega
      | succ j =>
          have hj : j < es.length := by simpa using hj
          have ih := servicePositions_spec input es (A.getLastD o) (nextHome e.1 e.2)
            (after ms e.2) j hj
          rw [getD_servicePositions_succ ms e hj, hlen]
          refine ⟨by omega, fun h1 => ?_⟩
          rw [getD_servicePositions_succ ms e (by simpa using h1)]
          have := ih.2 (by simpa using h1)
          omega

/-- **The services on the timeline**: the snapshot at the position of the `j`-th service is the
comparator after its moves of times `≤ t_j`, and the service's home. -/
theorem getD_servicePositions (input : Instance n) :
    ∀ (es : List (State n × Time)) (o h : ℝ) (ms : List (Move n)), HomeChain input h es →
      es.Pairwise (fun earlier later => earlier.2 ≤ later.2) →
      ms.Pairwise (fun earlier later => earlier.time ≤ later.time) →
      ∀ (j : ℕ) (hj : j < es.length),
        (timeline input o h ms es).getD ((servicePositions ms es).getD j 0) (0, 0) =
          (((upTo ms es[j].2).map place).getLastD o, (es[j].1.home : ℝ))
  | [], _, _, _, _, _, _, j, hj => by simp at hj
  | e :: es, o, h, ms, ⟨hhome, hchain⟩, hes, hms, j, hj => by
      set A := (upTo ms e.2).map place
      have hlen : (upTo ms e.2).length = A.length := by simp [A]
      have htl : timeline input o h ms (e :: es) = optWalk o h A ++
          timeline input (A.getLastD o) (nextHome e.1 e.2) (after ms e.2) es := rfl
      rw [htl]
      cases j with
      | zero =>
          show (optWalk o h A ++ _).getD (upTo ms e.2).length (0, 0) = _
          rw [hlen, List.getElem_cons_zero, List.getD_append _ _ _ _ (by rw [length_optWalk]; omega),
            getD_optWalk le_rfl, getD_cons_length, hhome]
      | succ j =>
          have hj' : j < es.length := by simpa using hj
          have ih := getD_servicePositions input es (A.getLastD o) (nextHome e.1 e.2)
            (after ms e.2) hchain hes.of_cons (hms.sublist List.filter_sublist) j hj'
          rw [getD_servicePositions_succ ms e hj', hlen, List.getElem_cons_succ,
            List.getD_append_right _ _ _ _ (by rw [length_optWalk]; omega), length_optWalk,
            Nat.add_sub_cancel, ih]
          -- the comparator's moves up to `t_j` split at `t_e ≤ t_j`
          have hle : e.2 ≤ es[j].2 := List.rel_of_pairwise_cons hes (List.getElem_mem hj')
          rw [upTo_after]
          congr 1
          rw [show upTo ms es[j].2 = _ from filter_le_eq_append hle ms hms, List.map_append,
            getLastD_append]

/-! ## The comparator's visits on the timeline -/

/-- The stops of the comparator at time `τ`, starting from `o` with the moves `ms`: where it is
before `τ`, and the targets of its moves at `τ` (as in `Schedule.stopsAt`). -/
def stopsOf (o : ℝ) (ms : List (Move n)) (τ : Time) : List ℝ :=
  ((ms.filter fun move => move.time < τ).map place).getLastD o ::
    (ms.filter fun move => move.time = τ).map place

theorem stopsOf_eq (S : Schedule n) (τ : Time) :
    stopsOf (coord S.start) S.moves τ = (S.stopsAt τ).map coord := by
  simp only [stopsOf, Schedule.stopsAt, Schedule.positionBefore, List.map_cons, List.map_map]
  rw [← List.getLastD_map (f := coord), List.map_map]
  rfl

/-- Within the comparator's walk up to a time `t ≥ τ`, its stops at `τ` are snapshots. -/
theorem exists_index_of_stop {o : ℝ} {ms : List (Move n)} {τ t : Time} (hτt : τ ≤ t)
    (hms : ms.Pairwise fun earlier later => earlier.time ≤ later.time) {y : ℝ}
    (hy : y ∈ stopsOf o ms τ) :
    ∃ k ≤ (upTo ms t).length, (o :: (upTo ms t).map place).getD k 0 = y := by
  -- `upTo ms t` = moves before `τ`, moves at `τ`, the rest
  have h1 := filter_eq_append_of_closed (p := fun move => move.time < τ)
    (q := fun move => move.time ≤ t) (by simpa using fun m hm => hm.le.trans hτt)
    (by simpa using fun a b hab hb => hab.trans_lt hb) ms hms
  have h2 := filter_eq_append_of_closed (p := fun move => move.time ≤ τ)
    (q := fun move => move.time ≤ t) (by simpa using fun m hm => hm.trans hτt)
    (by simpa using fun a b hab hb => hab.trans hb)
    (ms.filter fun m => !decide (m.time < τ)) (hms.sublist List.filter_sublist)
  have heq : (ms.filter fun m => !decide (m.time < τ)).filter (fun m => decide (m.time ≤ τ)) =
      ms.filter fun move => move.time = τ := by
    rw [List.filter_filter]
    congr 1; funext m; grind
  rw [heq] at h2
  set P := (ms.filter fun move => move.time < τ).map place
  set Q := (ms.filter fun move => move.time = τ).map place
  set R := ((ms.filter fun m => !decide (m.time < τ)).filter fun m => !decide (m.time ≤ τ)).filter
    fun m => decide (m.time ≤ t)
  have hup : (upTo ms t).map place = P ++ Q ++ R.map place := by
    show (ms.filter fun move => decide (move.time ≤ t)).map place = _
    rw [h1, h2]; simp [P, Q, R]
  rw [hup]
  have hlen : (upTo ms t).length = P.length + Q.length + R.length := by
    have := congrArg List.length hup; simp at this; omega
  rw [hlen]
  rcases List.mem_cons.1 hy with rfl | hy
  · refine ⟨P.length, by omega, ?_⟩
    rw [List.append_assoc, ← List.cons_append, List.getD_append _ _ _ _ (by simp), getD_cons_length]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hi' : i < Q.length := hi
    refine ⟨P.length + i + 1, by omega, ?_⟩
    rw [List.getD_cons_succ, List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
      Nat.add_sub_cancel_left, List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]

/-- **The comparator's visits on the timeline**: if the services before the `j'`-th one happen
before `τ` and the `j'`-th one at `τ` or later, then every stop of the comparator at `τ` is the
`o` of a snapshot that lies after the services before `τ` and no later than the `j'`-th service,
with that service's home. -/
theorem exists_snap_of_stop (input : Instance n) :
    ∀ (es : List (State n × Time)) (o h : ℝ) (ms : List (Move n)), HomeChain input h es →
      ms.Pairwise (fun earlier later => earlier.time ≤ later.time) →
      ∀ (τ : Time) (j' : ℕ) (hj' : j' < es.length), (∀ (j : ℕ) (hj : j < j'), es[j].2 < τ) →
      τ ≤ es[j'].2 → ∀ y ∈ stopsOf o ms τ, ∃ k,
        (timeline input o h ms es).getD k (0, 0) = (y, (es[j'].1.home : ℝ)) ∧
        (∀ j < j', (servicePositions ms es).getD j 0 < k) ∧ k ≤ (servicePositions ms es).getD j' 0
  | [], _, _, _, _, _, _, j', hj', _, _, _, _ => by simp at hj'
  | e :: es, o, h, ms, ⟨hhome, hchain⟩, hms, τ, j', hj', hbefore, hafter, y, hy => by
      set A := (upTo ms e.2).map place
      have hlen : (upTo ms e.2).length = A.length := by simp [A]
      have htl : timeline input o h ms (e :: es) = optWalk o h A ++
          timeline input (A.getLastD o) (nextHome e.1 e.2) (after ms e.2) es := rfl
      cases j' with
      | zero =>
          obtain ⟨k, hk, hky⟩ := exists_index_of_stop (t := e.2) hafter hms hy
          refine ⟨k, ?_, fun j hj => by omega, hk⟩
          rw [htl, List.getD_append _ _ _ _ (by rw [length_optWalk, ← hlen]; omega),
            getD_optWalk (by rw [← hlen]; exact hk), hky]
          simp [hhome]
      | succ j'' =>
          have hj'' : j'' < es.length := by simpa using hj'
          have hte : e.2 < τ := hbefore 0 (by omega)
          -- the stops at `τ` are the same from after `t_e`
          have hstops : stopsOf (A.getLastD o) (after ms e.2) τ = stopsOf o ms τ := by
            unfold stopsOf
            have h1 := filter_eq_append_of_closed (p := fun move => move.time ≤ e.2)
              (q := fun move => move.time < τ) (by simpa using fun m hm => hm.trans_lt hte)
              (by simpa using fun a b hab hb => hab.trans hb) ms hms
            have h2 : (after ms e.2).filter (fun move => decide (move.time = τ)) =
                ms.filter fun move => decide (move.time = τ) := by
              simp only [List.filter_filter]
              congr 1; funext m; grind
            rw [h2, h1, List.map_append, getLastD_append]
            rfl
          rw [← hstops] at hy
          obtain ⟨k, hk, hbef, haft⟩ := exists_snap_of_stop input es (A.getLastD o)
            (nextHome e.1 e.2) (after ms e.2) hchain (hms.sublist List.filter_sublist) τ j''
            hj'' (fun j hj => by simpa using hbefore (j + 1) (by omega)) (by simpa using hafter)
            y hy
          refine ⟨k + (A.length + 1), ?_, fun j hj => ?_, ?_⟩
          · rw [htl, List.getD_append_right _ _ _ _ (by rw [length_optWalk]; omega),
              length_optWalk, Nat.add_sub_cancel, hk]
            simp
          · cases j with
            | zero => simp [servicePositions, hlen]; omega
            | succ j =>
                rw [getD_servicePositions_succ ms e (by omega), hlen]
                have := hbef j (by omega)
                omega
          · rw [getD_servicePositions_succ ms e hj'', hlen]
            omega

end

end ServiceWithDelay.ReluctantSweeper
