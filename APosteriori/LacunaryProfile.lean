/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Grid
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A lacunary cosine series

For `T > 0` the function `a(t) = ∑_{k ≥ 0} 2^{−k/4} cos(2π 2^k t / T)` is Hölder continuous of
exponent `1/4` and no better in mean square: on the uniform grid of `2^j` cells of `[0, T]`, the
squared distance in `L²(0, T)` from `a` to any function constant on each cell is at least
`(T / 2) 2^{−j/2}`.

The lower bound tests `a` against its mode `k = j`, which has mean zero on every cell and is
orthogonal to the other modes.

## Main definitions

* `lacunary` — the function `a`.

## Main statements

* `exists_lacunary_holder` — `|a(t) − a(s)| ≤ K |t − s|^{1/4}`.
* `le_sum_lintegral_lacunary_cells` — the lower bound, for `t ↦ a(t) • v` in an inner product
  space.
* `not_lacunary_half_holder` — `a` has no modulus of continuity `O(τ^{1/2})` on `[0, T]`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace APosteriori

/-- The function `a(t) = ∑_{k ≥ 0} 2^{−k/4} cos(2π 2^k t / T)`. -/
noncomputable def lacunary (T t : ℝ) : ℝ :=
  ∑' k : ℕ, (2 : ℝ) ^ (-(k : ℝ) / 4) * Real.cos (2 * Real.pi * 2 ^ k * t / T)

/-! ### The amplitudes -/

/-- The ratio `2^{−1/4}` of consecutive amplitudes. -/
noncomputable def lacRatio : ℝ := (2 : ℝ) ^ (-(1 / 4) : ℝ)

theorem lacRatio_pos : 0 < lacRatio := Real.rpow_pos_of_pos two_pos _

theorem lacRatio_lt_one : lacRatio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)

theorem half_lt_lacRatio : 1 / 2 < lacRatio := by
  have h : (2 : ℝ) ^ (-1 : ℝ) < 2 ^ (-(1 / 4) : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  rwa [Real.rpow_neg_one, ← one_div] at h

theorem lacRatio_pow_four : lacRatio ^ 4 = 1 / 2 := by
  rw [lacRatio, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  norm_num [Real.rpow_neg_one]

/-- The amplitudes are the powers of `2^{−1/4}`. -/
theorem two_rpow_neg_div_four (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ) / 4) = lacRatio ^ k := by
  rw [lacRatio, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  ring_nf

theorem lacunary_eq (T t : ℝ) :
    lacunary T t = ∑' k : ℕ, lacRatio ^ k * Real.cos (2 * Real.pi * 2 ^ k * t / T) := by
  simp only [lacunary, two_rpow_neg_div_four]

theorem summable_lacRatio_pow : Summable fun k : ℕ => lacRatio ^ k :=
  summable_geometric_of_lt_one lacRatio_pos.le lacRatio_lt_one

theorem abs_lacunary_term_le (T t : ℝ) (k : ℕ) :
    |lacRatio ^ k * Real.cos (2 * Real.pi * 2 ^ k * t / T)| ≤ lacRatio ^ k := by
  rw [abs_mul, abs_of_pos (pow_pos lacRatio_pos k)]
  exact mul_le_of_le_one_right (pow_pos lacRatio_pos k).le (Real.abs_cos_le_one _)

theorem summable_lacunary (T t : ℝ) :
    Summable fun k : ℕ => lacRatio ^ k * Real.cos (2 * Real.pi * 2 ^ k * t / T) :=
  .of_norm_bounded summable_lacRatio_pow fun k => by
    simpa only [Real.norm_eq_abs] using abs_lacunary_term_le T t k

/-- The lacunary series is continuous. -/
theorem continuous_lacunary (T : ℝ) : Continuous (lacunary T) := by
  have h : lacunary T
      = fun t => ∑' k : ℕ, lacRatio ^ k * Real.cos (2 * Real.pi * 2 ^ k * t / T) :=
    funext (lacunary_eq T)
  rw [h]
  exact continuous_tsum (fun k => by fun_prop) summable_lacRatio_pow fun k t => by
    simpa only [Real.norm_eq_abs] using abs_lacunary_term_le T t k

/-! ### Hölder continuity -/

/-- **The lacunary series is Hölder continuous of exponent `1/4`.** -/
theorem exists_lacunary_holder {T : ℝ} (hT : 0 < T) :
    ∃ K, 0 ≤ K ∧ ∀ s t, |lacunary T t - lacunary T s| ≤ K * |t - s| ^ (1 / 4 : ℝ) := by
  set r := lacRatio with hr
  have hr0 : 0 < r := lacRatio_pos
  have hr1 : 0 < 1 - r := sub_pos.mpr lacRatio_lt_one
  have hr2 : 0 < 2 * r - 1 := by linarith [half_lt_lacRatio]
  set C := 2 * Real.pi / (2 * r - 1) + 2 / (1 - r) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C * (2 / T) ^ (1 / 4 : ℝ), by positivity, fun s t => ?_⟩
  set u := |t - s| / T with hu
  rcases eq_or_ne t s with rfl | hts
  · simp
  have hu0 : 0 < u := div_pos (abs_pos.mpr (sub_ne_zero.mpr hts)) hT
  -- a scale `2^{−M}` comparable with `u`
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, (M = 0 ∨ u * 2 ^ M ≤ 1) ∧ 1 ≤ 2 ^ M * (2 * u) := by
    rcases le_total 1 u with h | h
    · exact ⟨0, Or.inl rfl, by linarith⟩
    · obtain ⟨M, h1, h2⟩ := exists_nat_pow_near (one_le_one_div hu0 h) (one_lt_two (α := ℝ))
      refine ⟨M, Or.inr ?_, ?_⟩
      · rwa [le_div_iff₀ hu0, mul_comm] at h1
      · rw [div_lt_iff₀ hu0, pow_succ] at h2
        linarith
  set c : ℕ → ℝ := fun k => r ^ k * Real.cos (2 * Real.pi * 2 ^ k * t / T)
    - r ^ k * Real.cos (2 * Real.pi * 2 ^ k * s / T) with hc
  have hcs : Summable c := (summable_lacunary T t).sub (summable_lacunary T s)
  have hb1 : ∀ k, |c k| ≤ 2 * r ^ k := fun k =>
    (abs_sub _ _).trans (by linarith [abs_lacunary_term_le T t k, abs_lacunary_term_le T s k])
  have hb2 : ∀ k, |c k| ≤ 2 * Real.pi * u * (2 * r) ^ k := fun k => by
    rw [hc]
    simp only
    rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hr0 k), mul_pow]
    have h1 := Real.abs_cos_sub_cos_le (2 * Real.pi * 2 ^ k * t / T)
      (2 * Real.pi * 2 ^ k * s / T)
    have h2 : |2 * Real.pi * 2 ^ k * t / T - 2 * Real.pi * 2 ^ k * s / T|
        = 2 * Real.pi * 2 ^ k * u := by
      rw [show 2 * Real.pi * 2 ^ k * t / T - 2 * Real.pi * 2 ^ k * s / T
        = 2 * Real.pi * 2 ^ k * ((t - s) / T) by ring, abs_mul, abs_div, abs_of_pos hT,
        abs_of_pos (by positivity)]
    calc _ ≤ r ^ k * (2 * Real.pi * 2 ^ k * u) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) (pow_pos hr0 k).le
      _ = _ := by ring
  have hsum : lacunary T t - lacunary T s = ∑' k, c k := by
    rw [lacunary_eq, lacunary_eq]
    exact ((summable_lacunary T t).tsum_sub (summable_lacunary T s)).symm
  have hhead : |∑ k ∈ Finset.range M, c k| ≤ 2 * Real.pi / (2 * r - 1) * r ^ M := by
    rcases hM1 with rfl | hM1
    · simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
      positivity
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hb2 k).trans ?_)
    rw [← Finset.mul_sum, geom_sum_eq (by linarith), mul_pow]
    have h1 : 2 * Real.pi * u * ((2 ^ M * r ^ M - 1) / (2 * r - 1))
        ≤ 2 * Real.pi * u * (2 ^ M * r ^ M / (2 * r - 1)) := by
      gcongr
      linarith
    refine h1.trans ?_
    calc 2 * Real.pi * u * (2 ^ M * r ^ M / (2 * r - 1))
        = 2 * Real.pi / (2 * r - 1) * r ^ M * (u * 2 ^ M) := by ring
      _ ≤ 2 * Real.pi / (2 * r - 1) * r ^ M := mul_le_of_le_one_right (by positivity) hM1
  have htail : |∑' k, c (k + M)| ≤ 2 / (1 - r) * r ^ M := by
    have hg : HasSum (fun k : ℕ => 2 * r ^ M * r ^ k) (2 * r ^ M * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr0.le lacRatio_lt_one).mul_left _
    have h := tsum_of_norm_bounded hg (f := fun k => c (k + M)) fun k => by
      rw [Real.norm_eq_abs]
      exact (hb1 _).trans (le_of_eq (by ring))
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_of_eq (by ring))
  have hrM : r ^ M ≤ (2 / T) ^ (1 / 4 : ℝ) * |t - s| ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (abs_nonneg _),
      show 2 / T * |t - s| = 2 * u by rw [hu]; ring]
    have h1 : (r ^ M) ^ 4 ≤ 2 * u := by
      rw [← pow_mul, mul_comm M 4, pow_mul, hr, lacRatio_pow_four, one_div, inv_pow,
        inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    calc r ^ M = ((r ^ M) ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast (r ^ M) 4, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  rw [hsum, ← hcs.sum_add_tsum_nat_add M]
  calc _ ≤ 2 * Real.pi / (2 * r - 1) * r ^ M + 2 / (1 - r) * r ^ M :=
        (abs_add_le _ _).trans (add_le_add hhead htail)
    _ = C * r ^ M := by rw [hC]; ring
    _ ≤ C * ((2 / T) ^ (1 / 4 : ℝ) * |t - s| ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrM hC0
    _ = _ := by ring

/-! ### Orthogonality of the modes -/

/-- The mode `cos(2π 2^j t / T)`. -/
private noncomputable def mode (T : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * 2 ^ j * t / T)

private theorem continuous_mode (T : ℝ) (j : ℕ) : Continuous (mode T j) := by
  unfold mode
  fun_prop

/-- `∫ cos(l t) dt = 0` between two zeros of `t ↦ sin(l t)`. -/
private theorem integral_cos_mul_eq_zero {l a b : ℝ} (hl : l ≠ 0) (ha : Real.sin (l * a) = 0)
    (hb : Real.sin (l * b) = 0) : ∫ t in a..b, Real.cos (l * t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hl, integral_cos, ha, hb]
  simp

private theorem sin_two_pi_int (z : ℤ) : Real.sin (2 * Real.pi * z) = 0 := by
  have h := Real.sin_int_mul_pi (2 * z)
  rw [← h]
  push_cast
  ring_nf

/-- The mode `j` has mean zero on every cell of the grid with `2^j` cells. -/
private theorem integral_mode_cell {T : ℝ} (hT : 0 < T) (j i : ℕ) :
    ∫ t in (gridPt T (2 ^ j) i)..(gridPt T (2 ^ j) (i + 1)), mode T j t = 0 := by
  have hs : ∀ n : ℕ, Real.sin (2 * Real.pi * 2 ^ j / T * gridPt T (2 ^ j) n) = 0 := fun n => by
    have h : 2 * Real.pi * 2 ^ j / T * gridPt T (2 ^ j) n = 2 * Real.pi * ((n : ℤ) : ℝ) := by
      rw [gridPt]
      push_cast
      field_simp
    rw [h, sin_two_pi_int]
  have h := integral_cos_mul_eq_zero (l := 2 * Real.pi * 2 ^ j / T) (by positivity) (hs i)
    (hs (i + 1))
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [mode]
  ring_nf

private theorem integral_cos_int {T : ℝ} (hT : 0 < T) {z : ℤ} (hz : z ≠ 0) :
    ∫ t in (0 : ℝ)..T, Real.cos (2 * Real.pi * z / T * t) = 0 := by
  have hz' : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz
  refine integral_cos_mul_eq_zero (by positivity) (by simp) ?_
  rw [div_mul_cancel₀ _ hT.ne', sin_two_pi_int]

/-- The modes are orthogonal in `L²(0, T)`, with squared norm `T / 2`. -/
private theorem integral_mode_mul_mode {T : ℝ} (hT : 0 < T) (k j : ℕ) :
    ∫ t in (0 : ℝ)..T, mode T k t * mode T j t = if k = j then T / 2 else 0 := by
  have hpt : ∀ t, mode T k t * mode T j t
      = 1 / 2 * (Real.cos (2 * Real.pi * ((2 ^ k - 2 ^ j : ℤ) : ℝ) / T * t)
        + Real.cos (2 * Real.pi * ((2 ^ k + 2 ^ j : ℤ) : ℝ) / T * t)) := fun t => by
    have e1 : 2 * Real.pi * ((2 ^ k - 2 ^ j : ℤ) : ℝ) / T * t
        = 2 * Real.pi * 2 ^ k * t / T - 2 * Real.pi * 2 ^ j * t / T := by push_cast; ring
    have e2 : 2 * Real.pi * ((2 ^ k + 2 ^ j : ℤ) : ℝ) / T * t
        = 2 * Real.pi * 2 ^ k * t / T + 2 * Real.pi * 2 ^ j * t / T := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add, mode, mode]
    ring
  have hc : ∀ x : ℝ, IntervalIntegrable (fun t => Real.cos (x * t)) volume 0 T := fun x =>
    (by fun_prop : Continuous fun t => Real.cos (x * t)).intervalIntegrable _ _
  have hp : (2 ^ k + 2 ^ j : ℤ) ≠ 0 := by positivity
  simp only [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hc _) (hc _),
    integral_cos_int hT hp, add_zero]
  split_ifs with hkj
  · subst hkj
    simp
    ring
  · have hm : (2 ^ k - 2 ^ j : ℤ) ≠ 0 := fun h =>
      hkj (Int.pow_right_injective (a := 2) (by norm_num) (sub_eq_zero.mp h))
    rw [integral_cos_int hT hm, mul_zero]

/-- The coefficient of the mode `j` in the lacunary series. -/
private theorem integral_lacunary_mul_mode {T : ℝ} (hT : 0 < T) (j : ℕ) :
    ∫ t in (0 : ℝ)..T, lacunary T t * mode T j t = lacRatio ^ j * (T / 2) := by
  have hbd : ∀ (k : ℕ) (t : ℝ), ‖lacRatio ^ k * mode T k t * mode T j t‖ ≤ lacRatio ^ k :=
    fun k t => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (abs_lacunary_term_le T t k)
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := T) (F := fun k t => lacRatio ^ k * mode T k t * mode T j t)
    (f := fun t => lacunary T t * mode T j t) (fun k _ => lacRatio ^ k)
    (fun k => (((continuous_mode T k).const_mul _).mul
      (continuous_mode T j)).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun t _ => hbd k t)
    (Eventually.of_forall fun _ _ => summable_lacRatio_pow)
    (intervalIntegrable_const)
    (Eventually.of_forall fun t _ => by
      rw [lacunary_eq]
      exact (summable_lacunary T t).hasSum.mul_right _)
  have hk : ∀ k, ∫ t in (0 : ℝ)..T, lacRatio ^ k * mode T k t * mode T j t
      = if k = j then lacRatio ^ j * (T / 2) else 0 := fun k => by
    simp only [mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_mode_mul_mode hT]
    split_ifs with hkj
    · rw [hkj]
    · rw [mul_zero]
  simp only [hk] at h
  exact h.unique (hasSum_ite_eq j _)

/-! ### The lower bound on dyadic cells -/

section Lower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The test function `2 c a φ − c² φ²`, with `φ` the mode `j` and `c` its amplitude. -/
private noncomputable def testFn (T : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  2 * lacRatio ^ j * (lacunary T t * mode T j t)
    - (lacRatio ^ j) ^ 2 * (mode T j t * mode T j t)

private theorem continuous_testFn (T : ℝ) (j : ℕ) : Continuous (testFn T j) :=
  (((continuous_lacunary T).mul (continuous_mode T j)).const_mul _).sub
    (((continuous_mode T j).mul (continuous_mode T j)).const_mul _)

private theorem integral_testFn {T : ℝ} (hT : 0 < T) (j : ℕ) :
    ∫ t in (0 : ℝ)..T, testFn T j t = T / 2 * lacRatio ^ (2 * j) := by
  have h1 : IntervalIntegrable (fun t => 2 * lacRatio ^ j * (lacunary T t * mode T j t))
      volume 0 T :=
    (((continuous_lacunary T).mul (continuous_mode T j)).const_mul _).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t => (lacRatio ^ j) ^ 2 * (mode T j t * mode T j t))
      volume 0 T :=
    (((continuous_mode T j).mul (continuous_mode T j)).const_mul _).intervalIntegrable _ _
  unfold testFn
  rw [intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_lacunary_mul_mode hT, integral_mode_mul_mode hT, if_pos rfl]
  ring

/-- On a cell of the grid with `2^j` cells, the squared distance from `a • v` to a constant is at
least `‖v‖²` times the integral of the test function. -/
private theorem integral_testFn_cell_le {T : ℝ} (hT : 0 < T) (j i : ℕ) (v A : H) :
    ‖v‖ ^ 2 * ∫ t in (gridPt T (2 ^ j) i)..(gridPt T (2 ^ j) (i + 1)), testFn T j t
      ≤ ∫ t in (gridPt T (2 ^ j) i)..(gridPt T (2 ^ j) (i + 1)), ‖lacunary T t • v - A‖ ^ 2 := by
  set p := gridPt T (2 ^ j) i
  set q := gridPt T (2 ^ j) (i + 1)
  have hpq : p ≤ q := gridPt_mono hT.le _ (Nat.le_succ i)
  set c := lacRatio ^ j with hc
  have hm := (continuous_mode T j).const_mul (2 * c * inner ℝ A v)
  have hd := (continuous_testFn T j).const_mul (‖v‖ ^ 2)
  have e : ‖v‖ ^ 2 * ∫ t in p..q, testFn T j t
      = ∫ t in p..q, (‖v‖ ^ 2 * testFn T j t - 2 * c * inner ℝ A v * mode T j t) := by
    rw [intervalIntegral.integral_sub (hd.intervalIntegrable _ _) (hm.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_mode_cell hT, mul_zero, sub_zero]
  rw [e]
  refine intervalIntegral.integral_mono_on hpq ((hd.sub hm).intervalIntegrable _ _)
    ((((continuous_lacunary T).smul continuous_const).sub
      continuous_const).norm.pow 2 |>.intervalIntegrable _ _) fun t _ => ?_
  have h := sq_nonneg ‖(lacunary T t • v - A) - (c * mode T j t) • v‖
  rw [norm_sub_sq_real, inner_smul_right, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  unfold testFn
  rw [← hc]
  linarith

/-- **The distance from the lacunary series to the step functions of a dyadic grid.** For `T > 0`,
a vector `v` and any values `A_i`, on the grid with `2^j` cells of `[0, T]`,
`∑_i ∫_{t_i}^{t_{i+1}} ‖a(t) v − A_i‖² dt ≥ ‖v‖² (T / 2) 2^{−j/2}`. -/
theorem le_sum_lintegral_lacunary_cells {T : ℝ} (hT : 0 < T) (j : ℕ) (v : H) (A : ℕ → H) :
    ENNReal.ofReal (‖v‖ ^ 2 * (T / 2 * lacRatio ^ (2 * j)))
      ≤ ∑ i ∈ Finset.range (2 ^ j), ∫⁻ t in Set.Icc (gridPt T (2 ^ j) i)
          (gridPt T (2 ^ j) (i + 1)), ‖lacunary T t • v - A i‖ₑ ^ 2 := by
  have hcell : ∀ i, ∫⁻ t in Set.Icc (gridPt T (2 ^ j) i) (gridPt T (2 ^ j) (i + 1)),
      ‖lacunary T t • v - A i‖ₑ ^ 2 = ENNReal.ofReal
        (∫ t in (gridPt T (2 ^ j) i)..(gridPt T (2 ^ j) (i + 1)),
          ‖lacunary T t • v - A i‖ ^ 2) := fun i => by
    have hcont : Continuous fun t => ‖lacunary T t • v - A i‖ ^ 2 :=
      (((continuous_lacunary T).smul continuous_const).sub continuous_const).norm.pow 2
    rw [intervalIntegral.integral_of_le (gridPt_mono hT.le _ (Nat.le_succ i)),
      ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal
        (hcont.continuousOn.integrableOn_Icc) (Eventually.of_forall fun t => by positivity)]
    refine lintegral_congr fun t => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsum : ∑ i ∈ Finset.range (2 ^ j),
      ∫ t in (gridPt T (2 ^ j) i)..(gridPt T (2 ^ j) (i + 1)), testFn T j t
        = T / 2 * lacRatio ^ (2 * j) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i _ =>
      (continuous_testFn T j).intervalIntegrable _ _, gridPt_zero,
      gridPt_self T (by positivity), integral_testFn hT]
  simp only [hcell]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => intervalIntegral.integral_nonneg
    (gridPt_mono hT.le _ (Nat.le_succ i)) fun t _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => integral_testFn_cell_le hT j i v (A i)

end Lower

/-- `(T / 2) 2^{−j/2} = ½ T^{1/2} (T / 2^j)^{1/2}`. -/
theorem half_mul_lacRatio_pow {T : ℝ} (hT : 0 < T) (j : ℕ) :
    T / 2 * lacRatio ^ (2 * j) = T ^ (1 / 2 : ℝ) * (T / 2 ^ j) ^ (1 / 2 : ℝ) / 2 := by
  have h1 : (T / 2 ^ j) = T * (lacRatio ^ (2 * j)) ^ 2 := by
    rw [← pow_mul, show 2 * j * 2 = 4 * j by ring, pow_mul, lacRatio_pow_four, one_div, inv_pow,
      div_eq_mul_inv]
  have h0 := lacRatio_pos
  rw [h1, Real.mul_rpow hT.le (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (by positivity), ← mul_assoc, Real.mul_self_sqrt hT.le]
  ring

/-- No constant `B` satisfies `2^{−j/2} ≤ B 2^{−j}` for all large `j`. -/
theorem exists_lacRatio_pow_gt (B : ℝ) (j₀ : ℕ) :
    ∃ j, j₀ ≤ j ∧ B / 2 ^ j < lacRatio ^ (2 * j) := by
  have h0 := lacRatio_pos
  have hlim : Tendsto (fun j : ℕ => B * (lacRatio ^ 2) ^ j) atTop (𝓝 (B * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (pow_lt_one₀ h0.le lacRatio_lt_one two_ne_zero)).const_mul B
  rw [mul_zero] at hlim
  obtain ⟨j, hj, hj0⟩ := ((hlim.eventually_lt_const one_pos).and
    (eventually_ge_atTop j₀)).exists
  refine ⟨j, hj0, ?_⟩
  have e : B / 2 ^ j = B * (lacRatio ^ 2) ^ j * lacRatio ^ (2 * j) := by
    rw [mul_assoc, pow_mul, ← mul_pow, ← pow_add, lacRatio_pow_four, one_div, inv_pow,
      div_eq_mul_inv]
  rw [e]
  exact mul_lt_of_lt_one_left (by positivity) hj

/-- **The lacunary series has no modulus of continuity `O(τ^{1/2})` on `[0, T]`.** -/
theorem not_lacunary_half_holder {T : ℝ} (hT : 0 < T) {K τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (h : ∀ τ, 0 < τ → τ < τ₀ → ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, |t - s| ≤ τ →
      |lacunary T t - lacunary T s| ≤ K * τ ^ (1 / 2 : ℝ)) : False := by
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (T / τ₀)
  obtain ⟨j, hj, hlt⟩ := exists_lacRatio_pow_gt (2 * K ^ 2 * T) j₀
  set τ := T / 2 ^ j with hτ
  have hτ0 : 0 < τ := by positivity
  have hττ : τ < τ₀ := by
    have h1 : (j : ℝ) < 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (j₀ : ℝ) ≤ j := by exact_mod_cast hj
    rw [hτ, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hτ₀] at hj₀
    nlinarith
  have hN : T / ((2 ^ j : ℕ) : ℝ) = τ := by push_cast; rfl
  have hlow := le_sum_lintegral_lacunary_cells hT j (1 : ℝ)
    fun i => lacunary T (gridPt T (2 ^ j) i)
  have hup : ∑ i ∈ Finset.range (2 ^ j), ∫⁻ t in Set.Icc (gridPt T (2 ^ j) i)
      (gridPt T (2 ^ j) (i + 1)), ‖lacunary T t • (1 : ℝ) - lacunary T (gridPt T (2 ^ j) i)‖ₑ ^ 2
        ≤ ENNReal.ofReal (T * (K ^ 2 * τ)) := by
    have hcell : ∀ i ∈ Finset.range (2 ^ j), ∫⁻ t in Set.Icc (gridPt T (2 ^ j) i)
        (gridPt T (2 ^ j) (i + 1)),
          ‖lacunary T t • (1 : ℝ) - lacunary T (gridPt T (2 ^ j) i)‖ₑ ^ 2
            ≤ ENNReal.ofReal (K ^ 2 * τ * τ) := fun i hi => by
      have hi' := Finset.mem_range.mp hi
      calc _ ≤ ∫⁻ _t in Set.Icc (gridPt T (2 ^ j) i) (gridPt T (2 ^ j) (i + 1)),
            ENNReal.ofReal (K ^ 2 * τ) := by
            refine setLIntegral_mono measurable_const fun t ht => ?_
            have hb := h τ hτ0 hττ t (Icc_gridPt_subset hT.le hi' ht) (gridPt T (2 ^ j) i)
              ⟨gridPt_nonneg hT.le _ _, gridPt_le hT.le hi'.le⟩ (by
                rw [abs_of_nonneg (sub_nonneg.mpr ht.1), ← hN, ← gridPt_succ_sub T (2 ^ j) i]
                linarith [ht.2])
            rw [smul_eq_mul, mul_one, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
              Real.norm_eq_abs]
            refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (abs_nonneg _) hb 2).trans ?_)
            rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hτ0.le]
        _ = _ := by
            rw [setLIntegral_const, volume_Icc_gridPt, hN, ← ENNReal.ofReal_mul (by positivity)]
    refine (Finset.sum_le_sum hcell).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [← hN]
    push_cast
    field_simp
  have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlow.trans hup)
  rw [norm_one, one_pow, one_mul] at h1
  have h2 : 2 * K ^ 2 * T / 2 ^ j = 2 * K ^ 2 * τ := by rw [hτ]; ring
  rw [h2] at hlt
  nlinarith

end APosteriori
