import Proofs.Line.Upper.Main.Setting
import Proofs.Line.Upper.Main.Unvisited
import Proofs.Line.Upper.Main.Rounding

/-!
# `OPT`'s visit behind a visited service

For a visited service `e = ev j` on side `σ` with distance `d`, the comparator visits the point of a
request `r` of the core at a time `τ` between `r`'s arrival and `e`. On the timeline, this visit
is a snapshot `v` (the moment `t_vis`); `ALG`'s state there is that of the first service
`j' ≤ j` at or after `τ` (`exists_witness`). Any visit works, not only the first.

At `v`, `r` is pending on side `σ`, at distance `D = σ(p_r - h(v)) ≥ 1`, and `σ(o - h) ≥ D`.
The *level* is `i = ⌊log₂ D⌋`. Then (`witness_bounds`):

* **distance bound:** `d < 4 δ < 24b 2^i` (`serviceDist_lt_level`), where
  `δ = dist_r(e) < 3b 2^(i+1)` by coverage.

The level lemma (`Level.lean`) then bounds `σ(o - h)` just before an away service `e`.
-/

namespace ServiceWithDelay.ReluctantSweeper

open Line

variable {n : ℕ}

open scoped NNReal Classical

noncomputable section

variable {input : Instance n} {S : Schedule n}

/-- The data of a witness of the `j`-th service: a request `r` of the core, the first service `j'` at
or after the comparator's visit to `p_r`, and the snapshot `v` of the visit. -/
structure Witness (input : Instance n) (S : Schedule n) (j : ℕ) (r : Request n) (j' v : ℕ) :
    Prop where
  core : r ∈ core (ev input j)
  le : j' ≤ j
  after : ∀ j₀ < j', pos input S j₀ < v
  before : v ≤ pos input S j'
  pending : r ∈ (ev input j').1.pending
  arrival : r.arrival ≤ (ev input j').2
  onSide : 0 < side (ev input j).1 (ev input j).2 * ((r.position : ℤ) - (ev input j').1.home)
  offset : ((side (ev input j).1 (ev input j).2 * ((r.position : ℤ) - (ev input j').1.home) : ℤ) :
    ℝ) ≤ side (ev input j).1 (ev input j).2 * off input S v

/-- The distance `d` of a service is positive, and its core lies on its side at distance in
`(d/4, d]`. -/
theorem core_offset {j : ℕ} (hj : j < numServices input) {r : Request n}
    (hr : r ∈ core (ev input j)) :
    r ∈ (ev input j).1.pending ∧
      criticalDistance (ev input j).1 (side (ev input j).1 (ev input j).2) (ev input j).2 <
        4 * sideDist (ev input j).1 (side (ev input j).1 (ev input j).2) r ∧
      sideDist (ev input j).1 (side (ev input j).1 (ev input j).2) r ≤
        criticalDistance (ev input j).1 (side (ev input j).1 (ev input j).2) (ev input j).2 ∧
      0 < criticalDistance (ev input j).1 (side (ev input j).1 (ev input j).2) (ev input j).2 := by
  obtain ⟨inv, h, -⟩ := ev_spec hj
  obtain ⟨-, hdpos, -⟩ := service_basics inv h
  simp only [core, List.mem_filter, decide_eq_true_eq] at hr
  exact ⟨hr.1, hr.2.1, hr.2.2, hdpos⟩

/-- **The witness of a visited service**: `OPT`'s visit behind it. -/
theorem exists_witness (feasible : S.Feasible input) {j : ℕ} (hj : j < numServices input)
    (hvis : Visited S (ev input j)) : ∃ r j' v, Witness input S j r j' v := by
  obtain ⟨r, hr, τ, harr, hτ, hvisit⟩ := hvis
  obtain ⟨hpend, hlow, -, hdpos⟩ := core_offset hj hr
  obtain ⟨j', hj'j, hbefore, hτj', k₁, k₂, hx, hh₁, hh₂, hpos, hk₁, hk₂⟩ :=
    exists_visit_snaps feasible hj hτ hvisit
  have hj' : j' < numServices input := lt_of_le_of_lt hj'j hj
  obtain ⟨inv', h', -⟩ := ev_spec hj'
  obtain ⟨k, hk⟩ := ev_run hj'j hj
  -- `r` is pending at the first service at or after the visit
  have hpend' : r ∈ (ev input j').1.pending := by
    refine pending_of_pending_run (k := k) inv' (not_unseen_of_service inv' h' (harr.trans hτj')) ?_
    rw [hk]; exact hpend
  have hσ := side_eq (ev input j).1 (ev input j).2
  -- `r` lies on side `σ` there, as it does at the service: otherwise it would lie on side `-σ`
  have hside : 0 < side (ev input j).1 (ev input j).2 *
      ((r.position : ℤ) - (ev input j').1.home) := by
    have haway := inv'.pending_away r hpend'
    unfold sideDist at hlow
    by_contra hneg
    have := side_run inv' hpend' (σ := -side (ev input j).1 (ev input j).2) (by omega)
      (by rcases hσ with h1 | h1 <;> rw [h1] at hneg ⊢ <;> omega) k (by rw [hk]; exact hpend)
    rw [hk] at this
    rcases hσ with h1 | h1 <;> rw [h1] at hlow hdpos this <;> omega
  -- the snapshot of the visit farther out on side `σ`
  have hcmp : (side (ev input j).1 (ev input j).2 : ℝ) * (r.position - ((ev input j').1.home : ℝ)) ≤
        side (ev input j).1 (ev input j).2 * ((snap input S k₁).1 - ((ev input j').1.home : ℝ)) ∨
      (side (ev input j).1 (ev input j).2 : ℝ) * (r.position - ((ev input j').1.home : ℝ)) ≤
        side (ev input j).1 (ev input j).2 * ((snap input S k₂).1 - ((ev input j').1.home : ℝ)) := by
    rw [Set.mem_uIcc] at hx
    rcases hσ with h1 | h1 <;> simp only [h1, Int.cast_one, Int.cast_neg] <;>
      rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> first | (left; linarith) | (right; linarith)
  rcases hcmp with hb | hb
  · refine ⟨r, j', k₁, hr, hj'j, fun j₀ hj₀ => (hpos j₀ hj₀).1, hk₁, hpend', harr.trans hτj',
      hside, ?_⟩
    unfold off offsetOf; rw [hh₁]; push_cast; exact hb
  · refine ⟨r, j', k₂, hr, hj'j, fun j₀ hj₀ => (hpos j₀ hj₀).2, hk₂, hpend', harr.trans hτj',
      hside, ?_⟩
    unfold off offsetOf; rw [hh₂]; push_cast; exact hb

/-- The distance `D = σ(p_r - h(v))` of the witness at the visit. -/
def witnessDist (input : Instance n) (j : ℕ) (r : Request n) (j' : ℕ) : ℤ :=
  side (ev input j).1 (ev input j).2 * ((r.position : ℤ) - (ev input j').1.home)

/-- The **level** `i = ⌊log₂ D⌋` of a visited service. -/
def level (input : Instance n) (j : ℕ) (r : Request n) (j' : ℕ) : ℕ :=
  Nat.log 2 (witnessDist input j r j').toNat

/-- The distance `δ = σ(p_r - h(e))` of the witness at the service. -/
def witnessDistAtService (input : Instance n) (j : ℕ) (r : Request n) : ℤ :=
  sideDist (ev input j).1 (side (ev input j).1 (ev input j).2) r

/-- The coverage lemma read on side `σ`: if `|x| < c|y|` and `0 < σ y < B`, then
`σ x < c B`. -/
theorem side_lt_of_natAbs_lt {σ x y B : ℤ} {c : ℝ} (hσ : σ = 1 ∨ σ = -1) (hc : 0 ≤ c)
    (hy : 0 < σ * y) (hyB : σ * y < B) (hcov : (x.natAbs : ℝ) < c * y.natAbs) :
    (σ * x : ℝ) < c * B := by
  rw [Nat.cast_natAbs, Nat.cast_natAbs] at hcov
  push_cast at hcov
  have hx := le_abs_self (x : ℝ)
  have hx' := neg_abs_le (x : ℝ)
  rcases hσ with rfl | rfl
  · have hy' : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
    have hyB' : (y : ℝ) < B := by exact_mod_cast (show y < B by omega)
    rw [abs_of_pos hy'] at hcov; push_cast; nlinarith
  · have hy' : (y : ℝ) < 0 := by exact_mod_cast (show y < 0 by omega)
    have hyB' : -(y : ℝ) < B := by exact_mod_cast (show -y < B by omega)
    rw [abs_of_neg hy'] at hcov; push_cast; nlinarith

/-- **Distance bound and level**: `2^i ≤ D < 2^(i+1)`, `2^i ≤ σ(o - h)` at the visit,
`d/4 < δ ≤ d`, `δ > 0`, and `δ < 3b · 2^(i+1)` by coverage. -/
theorem witness_bounds {j : ℕ} (hj : j < numServices input) {r : Request n} {j' v : ℕ}
    (w : Witness input S j r j' v) :
    2 ^ level input j r j' ≤ witnessDist input j r j' ∧
      witnessDist input j r j' < 2 ^ (level input j r j' + 1) ∧
      (2 : ℝ) ^ level input j r j' ≤ side (ev input j).1 (ev input j).2 * off input S v ∧
      criticalDistance (ev input j).1 (side (ev input j).1 (ev input j).2) (ev input j).2 <
        4 * witnessDistAtService input j r ∧
      witnessDistAtService input j r ≤
        criticalDistance (ev input j).1 (side (ev input j).1 (ev input j).2) (ev input j).2 ∧
      0 < witnessDistAtService input j r ∧
      (witnessDistAtService input j r : ℝ) <
        3 * scaleBase n * 2 ^ (level input j r j' + 1) := by
  obtain ⟨hpend, hlow, hhigh, hdpos⟩ := core_offset hj w.core
  have hD1 : 1 ≤ witnessDist input j r j' := w.onSide
  have hDnat : ((witnessDist input j r j').toNat : ℤ) = witnessDist input j r j' :=
    Int.toNat_of_nonneg (by omega)
  have h1 : 2 ^ level input j r j' ≤ witnessDist input j r j' := by
    rw [← hDnat]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : witnessDist input j r j' < 2 ^ (level input j r j' + 1) := by
    rw [← hDnat]; exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨h1, h2, ?_, hlow, hhigh, by unfold witnessDistAtService; omega, ?_⟩
  · have : (2 : ℝ) ^ level input j r j' ≤ witnessDist input j r j' := by exact_mod_cast h1
    exact this.trans w.offset
  · -- coverage from the first service at or after the visit to the service
    obtain ⟨k, hk⟩ := ev_run w.le hj
    obtain ⟨inv', -, -⟩ := ev_spec (lt_of_le_of_lt w.le hj)
    have hcov := coverage inv' w.pending k (by rw [hk]; exact hpend)
    rw [hk] at hcov
    have := side_lt_of_natAbs_lt (side_eq _ _) (by linarith [two_le_scaleBase n]) w.onSide h2 hcov
    unfold witnessDistAtService sideDist
    push_cast at this ⊢
    exact this

/-- **Distance and level**: a visited service has `d < 24b · 2^i`, as `d < 4δ` for its witness
`r ∈ core` and `δ < 3b · 2^(i+1)` by the coverage lemma. -/
theorem serviceDist_lt_level {j : ℕ} (hj : j < numServices input) {r : Request n} {j' v : ℕ}
    (w : Witness input S j r j' v) :
    (criticalDistance (ev input j).1 (side (ev input j).1 (ev input j).2) (ev input j).2 : ℝ) <
      24 * scaleBase n * 2 ^ level input j r j' := by
  obtain ⟨-, -, -, hlow, -, -, hcov⟩ := witness_bounds hj w
  have : (criticalDistance (ev input j).1 (side (ev input j).1 (ev input j).2) (ev input j).2 : ℝ)
      < 4 * witnessDistAtService input j r := by exact_mod_cast hlow
  rw [pow_succ] at hcov
  linarith

end

end ServiceWithDelay.ReluctantSweeper
