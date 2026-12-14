import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The parameters of the random instance

On the line with the points `0, …, n`: the number `c` of classes, the largest `c` with
`(c+1)^c ≤ n/2`, and the arrival gaps `(c+1)^j` of the classes `j = 0, …, c-1`.

Also the facts about these numbers that the proof uses: the geometric sums of the arrival gaps,
`(c+1)^c ≤ n/2`, the number of requests per class and their total arrival gap (at least `n/2` per
class), and the size of `c` (at least `log n / (4 log log n)`).
-/

namespace ServiceWithDelay.LowerBound

open Filter Asymptotics
open scoped NNReal

/-! ## The number of classes -/

/-- The number `c` of classes on the line `{0, …, n}`: the largest `c` with `(c+1)^c ≤ n/2`. -/
def classes (n : ℕ) : ℕ := Nat.findGreatest (fun c => 2 * (c + 1) ^ c ≤ n) n

/-- Every `c ≤ n` with `(c+1)^c ≤ n/2` is at most `classes n`. -/
theorem le_classes {n c : ℕ} (hcn : c ≤ n) (h : 2 * (c + 1) ^ c ≤ n) : c ≤ classes n :=
  Nat.le_findGreatest hcn h

/-- For `n ≥ 4`, there is at least one class. -/
theorem one_le_classes {n : ℕ} (hn : 4 ≤ n) : 1 ≤ classes n :=
  le_classes (by omega) (by norm_num; omega)

/-- `(c+1)^c ≤ n/2` for `c = classes n`, if `n ≥ 4`. -/
theorem two_mul_pow_classes_le {n : ℕ} (hn : 4 ≤ n) :
    2 * (classes n + 1) ^ classes n ≤ n := by
  have h := one_le_classes hn
  unfold classes at h ⊢
  exact Nat.findGreatest_spec (P := fun c => 2 * (c + 1) ^ c ≤ n) (m := 1) (by omega)
    (by norm_num; omega)

/-! ## Arrival gaps -/

/-- The arrival gap `(c+1)^j` of class `j`. -/
def gap (c j : ℕ) : ℕ := (c + 1) ^ j

theorem one_le_gap (c j : ℕ) : 1 ≤ gap c j := Nat.one_le_pow _ _ (Nat.succ_pos c)

theorem gap_pos (c j : ℕ) : 0 < gap c j := one_le_gap c j

/-- The arrival gaps grow by the factor `c+1` from class to class: `(c+1) g_j = g_{j+1}`. -/
theorem gap_succ (c j : ℕ) : gap c (j + 1) = (c + 1) * gap c j := by
  unfold gap; ring

theorem gap_mono (c : ℕ) {i j : ℕ} (h : i ≤ j) : gap c i ≤ gap c j :=
  Nat.pow_le_pow_right (Nat.succ_pos c) h

/-- The geometric sum with ratio `c+1`: `c (g_0 + ⋯ + g_{j-1}) + 1 = g_j`. -/
theorem mul_sum_gap_add_one (c j : ℕ) :
    c * ∑ i ∈ Finset.range j, gap c i + 1 = gap c j := by
  induction j with
  | zero => simp [gap]
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, gap_succ]; ring

/-- `2 g_j ≤ n` for all `j ≤ c`: all gaps of class requests up to their due steps fit into half
the line. -/
theorem two_mul_gap_le {n j : ℕ} (hn : 4 ≤ n) (hj : j ≤ classes n) :
    2 * gap (classes n) j ≤ n :=
  le_trans (Nat.mul_le_mul_left 2 (gap_mono _ hj)) (two_mul_pow_classes_le hn)

/-- If all classes in `s` are below `J`, then `c · ∑_{j ∈ s} g_j < g_J` (geometric sum). -/
theorem mul_sum_gap_lt {ι : Type*} (c J : ℕ) (s : Finset ι) (idx : ι → ℕ)
    (inj : Set.InjOn idx s) (lt : ∀ x ∈ s, idx x < J) :
    c * ∑ x ∈ s, gap c (idx x) < gap c J := by
  classical
  rw [← Finset.sum_image inj]
  have hsub : s.image idx ⊆ Finset.range J := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (lt x hx)
  have := Finset.sum_le_sum_of_subset (f := gap c) hsub
  have := mul_sum_gap_add_one c J
  calc c * ∑ y ∈ s.image idx, gap c y ≤ c * ∑ y ∈ Finset.range J, gap c y := by gcongr
    _ < gap c J := by omega

/-! ## The number of requests per class and their total arrival gap -/

/-- The number of class-`j` requests: one arrives in each step `a ∈ {g_j, 2g_j, …}` with
`a + c g_j ≤ n`, so there are `⌊n/g_j⌋ - c` of them. -/
def count (c n j : ℕ) : ℕ := n / gap c j - c

/-- The class-`j` requests have total arrival gap at most `n`: `g_j ⌊n/g_j⌋ ≤ n`. -/
theorem gap_mul_count_le (c n j : ℕ) : gap c j * count c n j ≤ n :=
  le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_div_le n (gap c j))

/-- The class-`j` requests have total arrival gap at least `n/2`:
`g_j (⌊n/g_j⌋ - c) > n - g_{j+1} ≥ n/2`. -/
theorem le_two_mul_gap_mul_count {c n j : ℕ} (hgap : 2 * gap c (j + 1) ≤ n) :
    n ≤ 2 * (gap c j * count c n j) := by
  have hgap' : 2 * (gap c j * c) + 2 * gap c j ≤ n := by
    rw [gap_succ] at hgap; nlinarith
  unfold count
  have hdiv := Nat.div_add_mod n (gap c j)
  have hmod := Nat.mod_lt n (gap_pos c j)
  rw [Nat.mul_sub]
  generalize gap c j * (n / gap c j) = X at *
  generalize n % gap c j = R at *
  generalize gap c j * c = Y at *
  omega

/-- All class requests together have total arrival gap at least `cn/2`. -/
theorem le_two_mul_totalGap {n : ℕ} (hn : 4 ≤ n) :
    classes n * n ≤ 2 * ∑ j ∈ Finset.range (classes n), gap (classes n) j * count (classes n) n j := by
  rw [Finset.mul_sum]
  calc classes n * n = ∑ _j ∈ Finset.range (classes n), n := by simp
    _ ≤ _ := Finset.sum_le_sum fun j hj =>
        le_two_mul_gap_mul_count (two_mul_gap_le hn (Finset.mem_range.mp hj))

/-! ## The size of `c` -/

/-- `log y ≤ y/2` for `y > 0`. -/
private theorem log_le_half {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / 2 := by
  have h := Real.log_le_sub_one_of_pos (half_pos hy)
  rw [Real.log_div hy.ne' two_ne_zero] at h
  have := Real.log_two_lt_d9
  linarith

/-- `log log n ≥ 1` for `n ≥ 16` (natural logarithms). -/
private theorem one_le_log_log {n : ℕ} (hn : 16 ≤ n) : 1 ≤ Real.log (Real.log n) := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hL16 : Real.log 16 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_gt_d9
  have he := Real.exp_one_lt_d9
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)

/-- **The size of `c`**: `c₀ = ⌊log n / (2 log log n)⌋` satisfies `(c₀+1)^c₀ ≤ n/2`, so
`c₀ ≤ c`. With natural logarithms, for `n ≥ 16`. -/
theorem floor_log_div_le_classes {n : ℕ} (hn : 16 ≤ n) :
    ⌊Real.log n / (2 * Real.log (Real.log n))⌋₊ ≤ classes n := by
  set L := Real.log n with hL
  set LL := Real.log L with hLL
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hLL1 : 1 ≤ LL := one_le_log_log hn
  have hLpos : 0 < L := Real.log_pos (by linarith)
  set x := L / (2 * LL) with hx
  have hx0 : 0 ≤ x := by positivity
  set c₀ := ⌊x⌋₊ with hc₀
  have hc₀x : (c₀ : ℝ) ≤ x := Nat.floor_le hx0
  -- `(c₀+1)^c₀ ≤ L^c₀ = exp(c₀ LL) ≤ exp(L/2) = √n ≤ n/2`
  have hc₀L : (c₀ : ℝ) + 1 ≤ L := by
    have hxL : x ≤ L / 2 := by
      rw [hx]; apply div_le_div_of_nonneg_left hLpos.le (by norm_num) (by linarith)
    have := log_le_half hLpos
    by_cases h0 : c₀ = 0
    · have hL1 : 1 ≤ L := le_trans hLL1 (by have := Real.log_le_sub_one_of_pos hLpos; linarith)
      simp [h0, hL1]
    · have : (1 : ℝ) ≤ c₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      linarith
  have hpow : 2 * ((c₀ : ℝ) + 1) ^ c₀ ≤ n := by
    have h3 : (c₀ : ℝ) * LL ≤ L / 2 := by
      calc (c₀ : ℝ) * LL ≤ x * LL := by gcongr
        _ = L / 2 := by rw [hx]; field_simp
    have h4 : Real.exp (L / 2) * Real.exp (L / 2) = n := by
      rw [← Real.exp_add, add_halves, hL, Real.exp_log hnpos]
    have h5 := Real.exp_pos (L / 2)
    have h6 : 2 ≤ Real.exp (L / 2) := by
      have := Real.add_one_le_exp (L / 2)
      have : (2 : ℝ) ≤ L / 2 + 1 := by
        have : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
        have hl2 := Real.log_two_gt_d9
        have : (2 : ℝ) ≤ L := by
          have h16 : Real.log 16 ≤ L := Real.log_le_log (by norm_num) hn'
          have : Real.log 16 = 4 * Real.log 2 := by
            rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
          linarith
        linarith
      linarith
    calc 2 * ((c₀ : ℝ) + 1) ^ c₀ ≤ 2 * L ^ c₀ := by gcongr
      _ = 2 * Real.exp (c₀ * LL) := by rw [hLL, ← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ 2 * Real.exp (L / 2) := by gcongr
      _ ≤ n := by nlinarith
  have hc₀n : c₀ ≤ n := by
    have := Real.log_le_sub_one_of_pos hnpos
    exact_mod_cast (by linarith : (c₀ : ℝ) ≤ n)
  exact le_classes hc₀n (by exact_mod_cast hpow)

/-- Hence `c ≥ log n / (4 log log n)` for `n ≥ 16`. -/
theorem log_div_le_classes {n : ℕ} (hn : 16 ≤ n) :
    Real.log n / (4 * Real.log (Real.log n)) ≤ classes n := by
  set L := Real.log n
  set LL := Real.log L
  have hLL1 : 1 ≤ LL := one_le_log_log hn
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set x := L / (2 * LL) with hx
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ (by linarith)]
    have := log_le_half hLpos
    linarith
  have hxc₀ : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hc₀1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.one_le_floor_iff x |>.mpr hx1
  have hc₀ : (⌊x⌋₊ : ℝ) ≤ classes n := by exact_mod_cast floor_log_div_le_classes hn
  calc L / (4 * LL) = x / 2 := by rw [hx]; field_simp; ring
    _ ≤ ⌊x⌋₊ := by linarith -- `⌊x⌋ ≥ x/2` as `x ≥ 1`
    _ ≤ classes n := hc₀

end ServiceWithDelay.LowerBound
