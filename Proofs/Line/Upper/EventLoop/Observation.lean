import Proofs.Line.Upper.EventLoop.Run

/-!
# ReluctantSweeper is nonclairvoyant

ReluctantSweeper reads a pending request only through its position and its delay `delay (τ - a)` at
the current time `τ`. We run the service loop on two instances that are
indistinguishable at time `t` side by side (`Twin`): as long as the next action is due by `t`,
both runs take the same action and stay twins. The next service time is an infimum over future
times, but whether it is at most `t`, and its value then, depends only on the delays up to `t`,
because the infimum is attained. Once the next action is due after `t`, neither run moves by `t`
any more.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

theorem agreeUpTo_symm {t : Time} {first second : Request n}
    (h : Request.AgreeUpTo t first second) :
    Request.AgreeUpTo t second first :=
  ⟨h.position.symm, h.arrival.symm, fun wait hwait => (h.delay wait (h.arrival ▸ hwait)).symm⟩

/-- The arrived requests among `requests`, up to time `t`. -/
abbrev arrivedBy (t : Time) (requests : List (Request n)) : List (Request n) :=
  requests.filter fun request => request.arrival ≤ t

/-- Two states of runs on instances indistinguishable at time `t`, which agree on everything
except the parts of their requests not revealed by `t`. -/
structure Twin (t : Time) (first second : State n) : Prop where
  now : first.now = second.now
  home : first.home = second.home
  virtualHome : first.virtualHome = second.virtualHome
  virtualMotion : first.virtualMotion = second.virtualMotion
  moves : first.moves = second.moves
  pending : List.Forall₂ (Request.AgreeUpTo t) first.pending second.pending
  unseen : List.Forall₂ (Request.AgreeUpTo t) (arrivedBy t first.unseen) (arrivedBy t second.unseen)

theorem forall₂_symm {t : Time} {first second : List (Request n)}
    (h : List.Forall₂ (Request.AgreeUpTo t) first second) :
    List.Forall₂ (Request.AgreeUpTo t) second first :=
  List.Forall₂.flip (h.imp fun _ _ => agreeUpTo_symm)

theorem Twin.symm {t : Time} {first second : State n} (h : Twin t first second) :
    Twin t second first :=
  ⟨h.now.symm, h.home.symm, h.virtualHome.symm, h.virtualMotion.symm, h.moves.symm,
    forall₂_symm h.pending, forall₂_symm h.unseen⟩

/-! ## What the twins see by time `t` -/

section Twin

variable {t τ : Time} {first second : State n}

theorem delayWithin_twin (twin : Twin t first second) (hτ : τ ≤ t) (σ : ℤ) (x : ℝ) :
    delayWithin first σ τ x = delayWithin second σ τ x := by
  unfold delayWithin sideDist
  rw [twin.home]
  have hpending := twin.pending
  generalize first.pending = xs at hpending ⊢
  generalize second.pending = ys at hpending ⊢
  induction hpending with
  | nil => rfl
  | @cons a b _ _ hab _ ih =>
      simp only [List.filter_cons, hab.position]
      split_ifs
      · simp only [List.map_cons, List.sum_cons, ih, hab.arrival]
        rw [hab.delay _ (hab.arrival ▸ tsub_le_tsub_right hτ _)]
      · exact ih

theorem full_twin (twin : Twin t first second) (hτ : τ ≤ t) (σ : ℤ) :
    Full first σ τ ↔ Full second σ τ := by
  simp only [Full, delayWithin_twin twin hτ σ]

theorem map_sideDist_twin (twin : Twin t first second) (σ : ℤ) :
    first.pending.map (sideDist first σ) = second.pending.map (sideDist second σ) := by
  unfold sideDist
  rw [twin.home]
  have hpending := twin.pending
  generalize first.pending = xs at hpending ⊢
  generalize second.pending = ys at hpending ⊢
  induction hpending with
  | nil => rfl
  | cons hab _ ih => simp only [List.map_cons, hab.position, ih]

theorem criticalDistance_twin (twin : Twin t first second) (hτ : τ ≤ t) (σ : ℤ) :
    criticalDistance first σ τ = criticalDistance second σ τ := by
  unfold criticalDistance
  rw [map_sideDist_twin twin σ]
  simp only [delayWithin_twin twin hτ σ]

theorem side_twin (twin : Twin t first second) (hτ : τ ≤ t) : side first τ = side second τ := by
  unfold side
  simp only [full_twin twin hτ]

theorem mem_fullTimes_twin (twin : Twin t first second) (hτ : τ ≤ t) :
    τ ∈ fullTimes first ↔ τ ∈ fullTimes second := by
  simp only [fullTimes, Set.mem_ofPred_eq, twin.now, full_twin twin hτ]

/-- A service due by `t` in one twin is due at the same time in the other: the service time is an
attained infimum, so it is determined by which times up to `t` have a full side. -/
theorem nextServiceTime?_twin (twin : Twin t first second) {time : Time}
    (h : nextServiceTime? first = some time) (hle : time ≤ t) :
    nextServiceTime? second = some time := by
  obtain ⟨hmem, hleast⟩ := nextServiceTime?_eq_some h
  have hmem₂ := (mem_fullTimes_twin twin hle).1 hmem
  have hne : (fullTimes second).Nonempty := ⟨time, hmem₂⟩
  have hsome : nextServiceTime? second = some (sInf (fullTimes second)) := ite_eq_left hne
  obtain ⟨hmem', hleast'⟩ := nextServiceTime?_eq_some hsome
  have hle' : sInf (fullTimes second) ≤ time := hleast' time hmem₂
  have := hleast _ ((mem_fullTimes_twin twin (hle'.trans hle)).2 hmem')
  rw [hsome, le_antisymm hle' this]

end Twin

/-! ## The next action of twins -/

/-- The time of an action. -/
def Action.time : Action n → Time
  | .arrival request => request.arrival
  | .service time => time

/-- Actions of twins that agree: arrivals of requests that agree up to `t`, or services at the
same time. -/
inductive ActionTwin (t : Time) : Action n → Action n → Prop
  | arrival {first second : Request n} : Request.AgreeUpTo t first second →
      ActionTwin t (.arrival first) (.arrival second)
  | service (time : Time) : ActionTwin t (.service time) (.service time)

/-- In a chronological list, the first request arrived by `t` is the head. -/
theorem eq_cons_of_arrivedBy {t : Time} {requests : List (Request n)}
    (hsorted : requests.Pairwise fun earlier later => earlier.arrival ≤ later.arrival)
    {first : Request n} {rest : List (Request n)} (h : arrivedBy t requests = first :: rest) :
    ∃ tail, requests = first :: tail := by
  cases requests with
  | nil => simp at h
  | cons head tail =>
      rw [List.pairwise_cons] at hsorted
      by_cases hhead : head.arrival ≤ t
      · simp only [arrivedBy, List.filter_cons, hhead, decide_true, ite_true,
          List.cons.injEq] at h
        exact ⟨tail, by rw [h.1]⟩
      · have hnil : arrivedBy t tail = [] := List.filter_eq_nil_iff.2 fun other hother => by
          have := hsorted.1 other hother
          simp only [decide_eq_true_eq, not_le]
          exact lt_of_lt_of_le (lt_of_not_ge hhead) this
        have hcons : arrivedBy t (head :: tail) = arrivedBy t tail := by
          simp [arrivedBy, hhead]
        rw [hcons, hnil] at h
        cases h

theorem arrivedBy_cons {t : Time} {first : Request n} {rest : List (Request n)}
    (h : first.arrival ≤ t) : arrivedBy t (first :: rest) = first :: arrivedBy t rest := by
  simp [arrivedBy, h]

/-- A next action due by `t` in one twin is the same action in the other. -/
theorem nextAction?_twin {input₁ input₂ : Instance n} {t : Time} {first second : State n}
    (inv₁ : Inv input₁ first) (inv₂ : Inv input₂ second) (twin : Twin t first second)
    {action : Action n} (h : nextAction? first = some action) (hle : action.time ≤ t) :
    ∃ other, nextAction? second = some other ∧ ActionTwin t action other := by
  cases action with
  | arrival request =>
      obtain ⟨rest, hunseen, hbefore⟩ := nextAction?_eq_arrival h
      change request.arrival ≤ t at hle
      have harrived : arrivedBy t first.unseen = request :: arrivedBy t rest := by
        rw [hunseen, arrivedBy_cons hle]
      have hunseen₂ := twin.unseen
      rw [harrived] at hunseen₂
      obtain ⟨request₂, rest₂, hagree, -, heq₂⟩ := List.forall₂_cons_left_iff.1 hunseen₂
      obtain ⟨tail₂, htail₂⟩ := eq_cons_of_arrivedBy inv₂.unseen_pairwise heq₂
      refine ⟨.arrival request₂, ?_, .arrival hagree⟩
      unfold nextAction?
      rw [htail₂]
      rcases hservice : nextServiceTime? second with _ | time₂
      · rfl
      · dsimp only
        split_ifs with hlt
        · rfl
        exfalso
        rw [not_le, ← hagree.arrival] at hlt
        have := hbefore time₂ (nextServiceTime?_twin twin.symm hservice (hlt.le.trans hle))
        exact absurd hlt (not_lt.2 this)
  | service time =>
      obtain ⟨hservice, hhead⟩ := nextAction?_eq_service h
      change time ≤ t at hle
      have hservice₂ := nextServiceTime?_twin twin hservice hle
      refine ⟨.service time, ?_, .service time⟩
      unfold nextAction?
      rw [hservice₂]
      rcases hunseen₂ : second.unseen with _ | ⟨head₂, tail₂⟩
      · rfl
      · dsimp only
        split_ifs with hhead₂
        swap; · rfl
        exfalso
        -- the head of the second run has arrived by `t`, so it is the first run's head too
        have harrived : arrivedBy t second.unseen = head₂ :: arrivedBy t tail₂ := by
          rw [hunseen₂, arrivedBy_cons (hhead₂.trans hle)]
        have hunseen₁ := forall₂_symm twin.unseen
        rw [harrived] at hunseen₁
        obtain ⟨head₁, rest₁, hagree, -, heq₁⟩ := List.forall₂_cons_left_iff.1 hunseen₁
        obtain ⟨tail₁, htail₁⟩ := eq_cons_of_arrivedBy inv₁.unseen_pairwise heq₁
        have := hhead head₁ (by simp [htail₁])
        rw [← hagree.arrival] at this
        exact absurd hhead₂ (not_le.2 this)

/-! ## Twins stay twins -/

theorem step_twin {input₁ input₂ : Instance n} {t : Time}
    {first second : State n} (twin : Twin t first second) {action₁ action₂ : Action n}
    (h₁ : nextAction? first = some action₁) (h₂ : nextAction? second = some action₂)
    (hagree : ActionTwin t action₁ action₂) (hle : action₁.time ≤ t) :
    Twin t (step input₁ first action₁) (step input₂ second action₂) := by
  cases hagree with
  | @arrival request₁ request₂ hrequest =>
      change request₁.arrival ≤ t at hle
      have hunseen := twin.unseen
      refine ⟨hrequest.arrival, twin.home, twin.virtualHome, twin.virtualMotion, twin.moves, ?_, ?_⟩
      · simp only [step, hrequest.position, twin.home]
        split_ifs
        · exact twin.pending
        · exact List.rel_append twin.pending (List.Forall₂.cons hrequest .nil)
      · -- both heads have arrived by `t`; the rest of the arrived requests agree
        obtain ⟨rest₁, hunseen₁, -⟩ := nextAction?_eq_arrival h₁
        obtain ⟨rest₂, hunseen₂, -⟩ := nextAction?_eq_arrival h₂
        simp only [step, hunseen₁, hunseen₂, List.tail_cons]
        rw [hunseen₁, hunseen₂, arrivedBy_cons hle,
          arrivedBy_cons (hrequest.arrival ▸ hle)] at hunseen
        exact (List.forall₂_cons.1 hunseen).2
  | service time =>
      change time ≤ t at hle
      have hside := side_twin twin hle
      have hdist := criticalDistance_twin twin hle
      have hhome : nextHome first time = nextHome second time := by
        unfold nextHome homeMoveLength nextVirtualHome critDist
        rw [twin.home, twin.virtualHome, hside, hdist]
      have hwalk : walk first time = walk second time := by
        simp only [walk, sweeps, serviceScales, excursionEnd, critDist, hhome, twin.home,
          twin.virtualMotion, hside, hdist]
      refine ⟨rfl, hhome, ?_, ?_, ?_, ?_, twin.unseen⟩
      · simp only [step, service_eq, nextVirtualHome, critDist, twin.virtualHome, hside, hdist]
      · simp only [step, service_eq, critDist, twin.virtualMotion, hside, hdist]
      · simp only [step, service_eq, serviceMoves, twin.moves, hwalk, twin.home]
        rfl
      · simp only [step, service_eq, hwalk, twin.home]
        have hpending := twin.pending
        generalize first.pending = xs at hpending ⊢
        generalize second.pending = ys at hpending ⊢
        induction hpending with
        | nil => exact .nil
        | cons hab _ ih =>
            simp only [List.filter_cons, hab.position]
            split_ifs
            · exact .cons hab ih
            · exact ih

end

end ServiceWithDelay.ReluctantSweeper
