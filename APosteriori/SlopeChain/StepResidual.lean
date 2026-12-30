/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.SlopeChain.Scheme
import LevyStochCalc.Brownian.Continuity
import LevyStochCalc.Brownian.MartingaleCondExp
import LevyStochCalc.Probability.GaussianLipschitz
import LevyStochCalc.Probability.GaussianMoments

/-!
# The martingale part of one step of a slope scheme

For a slope scheme, `A_i(y) = √Σ(h_i, p_i(y))` and a centred Gaussian `n` with variance `τ`, let

`m_i(y, n) = V_{i+1}(y + A_i(y) n) − V_i(y) − p_i(y) A_i(y) n`.

It is centred and uncorrelated with `n`, by the equations of the field and of the slope and
Gaussian integration by parts, and `E m_i(y, n)² ≤ K τ²` uniformly in `y` and `i`.

## Main definitions

* `SlopeScheme.vol` — the coefficient `A_i`.
* `SlopeScheme.mart` — the function `m_i`.

## Main statements

* `SlopeScheme.integral_mart`, `SlopeScheme.integral_mart_mul` — the two orthogonality relations.
* `SlopeScheme.integral_mart_sq_le` — the energy.
-/

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace APosteriori.SlopeChain

open APosteriori.Slope

/-- The integral of `f − g − h`. -/
theorem integral_sub_sub {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f g h : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x - g x - h x) ∂μ = ∫ x, f x ∂μ - ∫ x, g x ∂μ - ∫ x, h x ∂μ := by
  have h1 := integral_sub (hf.sub hg) hh
  simp only [Pi.sub_apply] at h1
  rw [h1, integral_sub hf hg]

/-! ### Gaussian moments -/

theorem integrable_pow_gaussian (v : ℝ≥0) (n : ℕ) :
    Integrable (fun w : ℝ => w ^ n) (gaussianReal 0 v) :=
  LevyStochCalc.Probability.integrable_pow_gaussianReal_zero v n

theorem integral_abs_gaussian_le (v : ℝ≥0) : ∫ w, |w| ∂gaussianReal 0 v ≤ √v := by
  have hw : MemLp (fun w : ℝ => |w|) 2 (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by simp)).abs
  refine Real.le_sqrt_of_sq_le ?_
  have h := variance_nonneg (fun w : ℝ => |w|) (gaussianReal 0 v)
  rw [variance_eq_sub hw] at h
  have h2 : ∫ w, ((fun w : ℝ => |w|) ^ 2) w ∂gaussianReal 0 v = v := by
    simpa [sq_abs] using
      LevyStochCalc.Brownian.Martingale.gaussianReal_second_moment v
  linarith

/-- The dilation of a centred Gaussian. -/
theorem integral_comp_mul_gaussian {a t : ℝ} (ha : 0 < a) (φ : ℝ → ℝ) :
    ∫ n, φ (a * n) ∂gaussianReal 0 t.toNNReal
      = ∫ w, φ w ∂gaussianReal 0 (t * a ^ 2).toNNReal := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := t.toNNReal) a
  have hv : ∀ u : ℝ≥0, (u : ℝ) = a ^ 2 → u * t.toNNReal = (t * a ^ 2).toNNReal := fun u hu => by
    rw [mul_comm t, Real.toNNReal_mul (sq_nonneg a), ← hu, Real.toNNReal_coe]
  rw [mul_zero, hv _ rfl] at h
  rw [← h]
  exact (integral_map_equiv (Homeomorph.mulLeft₀ a ha.ne').toMeasurableEquiv φ).symm

/-- A continuous function of linear growth is square integrable against a Gaussian. -/
theorem memLp_gaussian_of_growth {F : ℝ → ℝ} (hF : Continuous F) {a b : ℝ}
    (h : ∀ w, |F w| ≤ a + b * |w|) (v : ℝ≥0) : MemLp F 2 (gaussianReal 0 v) := by
  have hw : MemLp (fun w : ℝ => |w|) 2 (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by simp)).abs
  exact ((memLp_const a).add (hw.const_mul b)).of_le hF.aestronglyMeasurable
    (ae_of_all _ fun w => (h w).trans (le_abs_self _))

namespace SlopeScheme

variable {T : ℝ} {S : SlopeCoeff T} {N : ℕ} {g : ℝ → ℝ} {B : ℝ} (𝒮 : SlopeScheme S N g B) {i : ℕ}

/-- The coefficient `A_i(y) = √Σ(h_i, p_i(y))` of the noise. -/
noncomputable def vol (i : ℕ) (y : ℝ) : ℝ := √(S.Sg (timeLeft T N i) (𝒮.p i y))

/-- The martingale part `m_i(y, n) = V_{i+1}(y + A_i(y) n) − V_i(y) − p_i(y) A_i(y) n`. -/
noncomputable def mart (i : ℕ) (y n : ℝ) : ℝ :=
  𝒮.V (i + 1) (y + 𝒮.vol i y * n) - 𝒮.V i y - 𝒮.p i y * 𝒮.vol i y * n

section Vol

variable (hT : 0 ≤ T) (hi : i < N)
include hT hi

theorem vol_pos (y : ℝ) : 0 < 𝒮.vol i y :=
  Real.sqrt_pos.2 (S.Sg_pos (timeLeft_mem hT hi.le) (𝒮.p_mem i hi y))

theorem vol_le_one (y : ℝ) : 𝒮.vol i y ≤ 1 :=
  Real.sqrt_le_one.2 (S.Sg_mem _ (timeLeft_mem hT hi.le) _ (𝒮.p_mem i hi y)).2

theorem abs_vol_le (y : ℝ) : |𝒮.vol i y| ≤ 1 := by
  rw [abs_of_pos (𝒮.vol_pos hT hi y)]
  exact 𝒮.vol_le_one hT hi y

theorem vol_sq (y : ℝ) : 𝒮.vol i y ^ 2 = S.Sg (timeLeft T N i) (𝒮.p i y) :=
  Real.sq_sqrt (S.Sg_pos (timeLeft_mem hT hi.le) (𝒮.p_mem i hi y)).le

theorem stepVar_eq (y : ℝ) :
    stepVar S N i (𝒮.p i y) = (T / N * 𝒮.vol i y ^ 2).toNNReal := by
  rw [𝒮.vol_sq hT hi, stepVar]

theorem stepVar_le (y : ℝ) : (stepVar S N i (𝒮.p i y) : ℝ) ≤ T / N := by
  have h1 := 𝒮.vol_le_one hT hi y
  have h2 := (𝒮.vol_pos hT hi y).le
  have h3 := step_nonneg hT N
  rw [𝒮.stepVar_eq hT hi, Real.coe_toNNReal _ (mul_nonneg h3 (sq_nonneg _))]
  exact mul_le_of_le_one_right h3 (pow_le_one₀ h2 h1)

theorem continuous_vol : Continuous (𝒮.vol i) :=
  Real.continuous_sqrt.comp ((S.continuousOn_Sg (timeLeft_mem hT hi.le)).comp_continuous
    (𝒮.continuous_p hi) (𝒮.p_mem i hi))

theorem continuous_obs : Continuous (𝒮.obs i) :=
  (S.continuousOn_G (timeLeft_mem hT hi.le)).comp_continuous (𝒮.continuous_p hi) (𝒮.p_mem i hi)

theorem obs_nonneg (y : ℝ) : 0 ≤ 𝒮.obs i y :=
  S.G_nonneg (timeLeft_mem hT hi.le) (𝒮.p_mem i hi y)

theorem obs_le (y : ℝ) : 𝒮.obs i y ≤ S.zs :=
  S.G_le _ (timeLeft_mem hT hi.le) _ (𝒮.p_mem i hi y)

theorem lam_le_obs (y : ℝ) : S.lam (timeLeft T N i) ≤ 𝒮.obs i y :=
  S.lam_le _ (timeLeft_mem hT hi.le) _ (𝒮.p_mem i hi y)

/-- Averages over the noise of the step in terms of the Gaussian with variance `τ`. -/
theorem integral_vol_mul (y : ℝ) (φ : ℝ → ℝ) :
    ∫ n, φ (𝒮.vol i y * n) ∂gaussianReal 0 (T / N).toNNReal
      = ∫ w, φ w ∂gaussianReal 0 (stepVar S N i (𝒮.p i y)) := by
  rw [integral_comp_mul_gaussian (𝒮.vol_pos hT hi y), 𝒮.stepVar_eq hT hi]

theorem continuous_mart : Continuous fun q : ℝ × ℝ => 𝒮.mart i q.1 q.2 := by
  have h1 := 𝒮.continuous_V (Nat.succ_le_of_lt hi)
  have h2 := 𝒮.continuous_V hi.le
  have h3 := 𝒮.continuous_vol hT hi
  have h4 := 𝒮.continuous_p hi
  unfold mart
  fun_prop

end Vol

/-- The Lipschitz constant `4 C B² √T + 2 B` of the slopes across a step. -/
noncomputable def slopeLip {T : ℝ} (S : SlopeCoeff T) (B : ℝ) : ℝ :=
  4 * (S.C * B ^ 2) * √T + 2 * B

theorem slopeLip_nonneg {T : ℝ} (S : SlopeCoeff T) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ slopeLip S B := by
  have := S.C_nonneg
  unfold slopeLip
  positivity

/-- The slope after the step against the slope at the node. -/
theorem abs_V'_succ_sub_p_le (hT : 0 ≤ T) (hi : i < N) (y w : ℝ) :
    |𝒮.V' (i + 1) (y + w) - 𝒮.p i y| ≤ slopeLip S B * (√(T / N) + |w|) := by
  have hB := 𝒮.B_nonneg
  have hi' : i + 1 ≤ N := hi
  set v := stepVar S N i (𝒮.p i y) with hv
  set q := S.C * B ^ 2 with hq
  have hq0 : 0 ≤ q := mul_nonneg S.C_nonneg (sq_nonneg _)
  have h0 := step_nonneg hT N
  have hc : Continuous fun w => 𝒮.V' (i + 1) (y + w) :=
    (𝒮.continuous_V' _ hi').comp (continuous_const.add continuous_id)
  have hint : Integrable (fun w => 𝒮.V' (i + 1) (y + w)) (gaussianReal 0 v) :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (𝒮.V'_mem _ hi' _).1]
      exact (𝒮.V'_mem _ hi' _).2)
  have habs : Integrable (fun w : ℝ => |w|) (gaussianReal 0 v) := by
    simpa using (integrable_pow_gaussian v 1).abs
  have h1 : |𝒮.V' (i + 1) y - 𝒮.p i y| ≤ 2 * (q * (T / N)) + 2 * B * √(T / N) := by
    have e : 𝒮.V' (i + 1) y - 𝒮.p i y
        = ∫ w, (𝒮.V' (i + 1) y - 𝒮.V' (i + 1) (y + w)) ∂gaussianReal 0 v := by
      rw [integral_sub (integrable_const _) hint, ← 𝒮.p_eq i hi y]
      simp
    rw [e]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono ((integrable_const _).sub hint).abs
      ((integrable_const (2 * (q * (T / N)))).add (habs.const_mul (2 * B)))
      fun w => ?_).trans ?_
    · have := 𝒮.abs_V'_sub hT hi' y (y + w)
      rwa [sub_add_cancel_left, abs_neg] at this
    · have e2 : ∫ w, ((fun _ => 2 * (q * (T / N))) + fun w : ℝ => 2 * B * |w| : ℝ → ℝ) w
            ∂gaussianReal 0 v
          = 2 * (q * (T / N)) + 2 * B * ∫ w, |w| ∂gaussianReal 0 v := by
        rw [integral_add' (integrable_const _) (habs.const_mul _)]
        simp [integral_const_mul]
      rw [e2]
      have h2 := (integral_abs_gaussian_le v).trans
        (Real.sqrt_le_sqrt (𝒮.stepVar_le hT hi y))
      gcongr
  have h2 := 𝒮.abs_V'_sub hT hi' (y + w) y
  rw [add_sub_cancel_left] at h2
  have h3 : T / N ≤ √T * √(T / N) := by
    calc T / N = √(T / N) * √(T / N) := (Real.mul_self_sqrt h0).symm
      _ ≤ √T * √(T / N) := by
        gcongr
        exact step_le hT N
  have h4 := abs_sub_le (𝒮.V' (i + 1) (y + w)) (𝒮.V' (i + 1) y) (𝒮.p i y)
  have h5 := mul_le_mul_of_nonneg_left h3 hq0
  have h6 : 0 ≤ 4 * q * √T * |w| := by positivity
  have e : slopeLip S B * (√(T / N) + |w|)
      = 4 * (q * (√T * √(T / N))) + 2 * B * √(T / N) + 2 * B * |w| + 4 * q * √T * |w| := by
    unfold slopeLip
    ring
  rw [e]
  linarith

/-- The remainder `V_{i+1}(y + w) − V_{i+1}(y) − p_i(y) w`. -/
theorem abs_remainder_le (hT : 0 ≤ T) (hi : i < N) (y w : ℝ) :
    |𝒮.V (i + 1) (y + w) - 𝒮.V (i + 1) y - 𝒮.p i y * w|
      ≤ slopeLip S B * (√(T / N) + |w|) * |w| := by
  have hi' : i + 1 ≤ N := hi
  have hL := slopeLip_nonneg S 𝒮.B_nonneg
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc 0 w)
    (f := fun u => 𝒮.V (i + 1) (y + u) - 𝒮.p i y * u)
    (f' := fun u => 𝒮.V' (i + 1) (y + u) - 𝒮.p i y) (C := slopeLip S B * (√(T / N) + |w|))
    (fun u _ => by
      have h1 := (𝒮.hasDerivAt_V (i + 1) hi' (y + u)).comp_const_add y u
      have h2 := (hasDerivAt_id u).const_mul (𝒮.p i y)
      rw [mul_one] at h2
      exact (h1.sub h2).hasDerivWithinAt)
    (fun u hu => by
      refine (𝒮.abs_V'_succ_sub_p_le hT hi y u).trans ?_
      have : |u| ≤ |w| := by simpa using abs_sub_left_of_mem_uIcc hu
      gcongr) (convex_uIcc 0 w) left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, add_zero, mul_zero, sub_zero] at h
  convert h using 2
  ring

section Moments

variable (hT : 0 ≤ T) (hi : i < N) (y : ℝ)
include hT hi

theorem memLp_V_add (v : ℝ≥0) :
    MemLp (fun w => 𝒮.V (i + 1) (y + w)) 2 (gaussianReal 0 v) := by
  have hc : Continuous fun w => 𝒮.V (i + 1) (y + w) :=
    (𝒮.continuous_V hi).comp (continuous_const.add continuous_id)
  refine memLp_gaussian_of_growth hc (a := |g 0| + T * B + |y|) (b := 1) (fun w => ?_) v
  have := 𝒮.abs_V_le hT (Nat.succ_le_of_lt hi) (y + w)
  linarith [abs_add_le y w]

/-- The martingale part is centred. -/
theorem integral_mart : ∫ n, 𝒮.mart i y n ∂gaussianReal 0 (T / N).toNNReal = 0 := by
  have h := 𝒮.integral_vol_mul hT hi y
    fun w => 𝒮.V (i + 1) (y + w) - 𝒮.V i y - 𝒮.p i y * w
  have e : ∀ n, 𝒮.mart i y n = 𝒮.V (i + 1) (y + 𝒮.vol i y * n) - 𝒮.V i y
      - 𝒮.p i y * (𝒮.vol i y * n) := fun n => by
    unfold mart
    ring
  simp only [e]
  rw [h]
  set v := stepVar S N i (𝒮.p i y)
  have h1 := (𝒮.memLp_V_add hT hi y v).integrable one_le_two
  have h2 : Integrable (fun w : ℝ => w) (gaussianReal 0 v) := by
    simpa using integrable_pow_gaussian v 1
  rw [integral_sub_sub h1 (integrable_const _) (h2.const_mul _), ← 𝒮.V_eq i hi y,
    integral_const_mul, integral_id_gaussianReal]
  simp

/-- The martingale part is uncorrelated with the noise. -/
theorem integral_mart_mul :
    ∫ n, 𝒮.mart i y n * n ∂gaussianReal 0 (T / N).toNNReal = 0 := by
  have hA := 𝒮.vol_pos hT hi y
  have h := 𝒮.integral_vol_mul hT hi y
    fun w => (𝒮.V (i + 1) (y + w) - 𝒮.V i y - 𝒮.p i y * w) * w
  have e : ∀ n, 𝒮.mart i y n * n = (𝒮.vol i y)⁻¹ * ((𝒮.V (i + 1) (y + 𝒮.vol i y * n) - 𝒮.V i y
      - 𝒮.p i y * (𝒮.vol i y * n)) * (𝒮.vol i y * n)) := fun n => by
    unfold mart
    field_simp
  simp only [e]
  rw [integral_const_mul, h]
  set v := stepVar S N i (𝒮.p i y) with hv
  have hw : MemLp (fun w : ℝ => w) 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 (by simp)
  have h1 : Integrable (fun w => w * 𝒮.V (i + 1) (y + w)) (gaussianReal 0 v) :=
    hw.integrable_mul (𝒮.memLp_V_add hT hi y v)
  have h2 : Integrable (fun w : ℝ => w) (gaussianReal 0 v) := hw.integrable one_le_two
  have hL : LipschitzWith 1 (𝒮.V (i + 1)) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact 𝒮.abs_V_sub hi a b
  have h3 := LevyStochCalc.Probability.integral_mul_lipschitz_gaussianReal hL v y
  have h4 : ∀ w, deriv (𝒮.V (i + 1)) (y + w) = 𝒮.V' (i + 1) (y + w) := fun w =>
    (𝒮.hasDerivAt_V (i + 1) hi (y + w)).deriv
  simp only [h4] at h3
  rw [← 𝒮.p_eq i hi y] at h3
  have e2 : ∀ w, (𝒮.V (i + 1) (y + w) - 𝒮.V i y - 𝒮.p i y * w) * w
      = w * 𝒮.V (i + 1) (y + w) - 𝒮.V i y * w - 𝒮.p i y * w ^ 2 := fun w => by ring
  simp only [e2]
  rw [integral_sub_sub h1 (h2.const_mul _) (hw.integrable_sq.const_mul _), h3,
    integral_const_mul, integral_const_mul, integral_id_gaussianReal,
    LevyStochCalc.Brownian.Martingale.gaussianReal_second_moment]
  ring

/-- **The energy of the martingale part** is at most `8 L² τ²`. -/
theorem integral_mart_sq_le :
    ∫ n, 𝒮.mart i y n ^ 2 ∂gaussianReal 0 (T / N).toNNReal
      ≤ 8 * slopeLip S B ^ 2 * (T / N) ^ 2 := by
  have h := 𝒮.integral_vol_mul hT hi y
    fun w => (𝒮.V (i + 1) (y + w) - 𝒮.V i y - 𝒮.p i y * w) ^ 2
  have e : ∀ n, 𝒮.mart i y n ^ 2 = (𝒮.V (i + 1) (y + 𝒮.vol i y * n) - 𝒮.V i y
      - 𝒮.p i y * (𝒮.vol i y * n)) ^ 2 := fun n => by
    unfold mart
    ring
  simp only [e]
  rw [h]
  have hvle := 𝒮.stepVar_le hT hi y
  set v := stepVar S N i (𝒮.p i y) with hv
  set F : ℝ → ℝ := fun w => 𝒮.V (i + 1) (y + w) - 𝒮.V (i + 1) y - 𝒮.p i y * w with hF
  set c : ℝ := 𝒮.V i y - 𝒮.V (i + 1) y with hc
  have hw : MemLp (fun w : ℝ => w) 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 (by simp)
  have hV := 𝒮.memLp_V_add hT hi y v
  have hF2 : MemLp F 2 (gaussianReal 0 v) := (hV.sub (memLp_const _)).sub (hw.const_mul _)
  have hFi : ∫ w, F w ∂gaussianReal 0 v = c := by
    simp only [hF]
    rw [integral_sub_sub (hV.integrable one_le_two) (integrable_const _)
      ((hw.integrable one_le_two).const_mul _), ← 𝒮.V_eq i hi y,
      integral_const_mul, integral_id_gaussianReal]
    simp [hc]
  have e1 : ∫ w, (𝒮.V (i + 1) (y + w) - 𝒮.V i y - 𝒮.p i y * w) ^ 2 ∂gaussianReal 0 v
      = ∫ w, F w ^ 2 ∂gaussianReal 0 v - c ^ 2 := by
    have e2 : ∀ w, (𝒮.V (i + 1) (y + w) - 𝒮.V i y - 𝒮.p i y * w) ^ 2
        = F w ^ 2 - 2 * c * F w - -c ^ 2 := fun w => by
      simp only [hF, hc]
      ring
    simp only [e2]
    rw [integral_sub_sub hF2.integrable_sq ((hF2.integrable one_le_two).const_mul _)
      (integrable_const _), integral_const_mul, hFi]
    simp
    ring
  set L := slopeLip S B with hL
  have hL0 : 0 ≤ L := slopeLip_nonneg S 𝒮.B_nonneg
  have h0 := step_nonneg hT N
  have hv0 : (0 : ℝ) ≤ v := v.coe_nonneg
  have h3 : ∫ w, F w ^ 2 ∂gaussianReal 0 v
      ≤ ∫ w, (2 * L ^ 2 * (T / N) * w ^ 2 + 2 * L ^ 2 * w ^ 4) ∂gaussianReal 0 v := by
    refine integral_mono hF2.integrable_sq (((integrable_pow_gaussian v 2).const_mul _).add
      ((integrable_pow_gaussian v 4).const_mul _)) fun w => ?_
    have h4 := 𝒮.abs_remainder_le hT hi y w
    have h5 : F w ^ 2 ≤ (L * (√(T / N) + |w|) * |w|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    refine h5.trans ?_
    have h6 := Real.sq_sqrt h0
    have h7 := sq_abs w
    have e4 : 2 * L ^ 2 * (T / N) * w ^ 2 + 2 * L ^ 2 * w ^ 4
        = L ^ 2 * |w| ^ 2 * (2 * √(T / N) ^ 2 + 2 * |w| ^ 2) := by
      rw [h6, h7]; ring
    change _ ≤ 2 * L ^ 2 * (T / N) * w ^ 2 + 2 * L ^ 2 * w ^ 4
    rw [e4]
    have : (L * (√(T / N) + |w|) * |w|) ^ 2 = L ^ 2 * |w| ^ 2 * (√(T / N) + |w|) ^ 2 := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_nonneg (√(T / N) - |w|)]
  rw [integral_add ((integrable_pow_gaussian v 2).const_mul _)
    ((integrable_pow_gaussian v 4).const_mul _), integral_const_mul, integral_const_mul,
    LevyStochCalc.Brownian.Martingale.gaussianReal_second_moment,
    LevyStochCalc.Brownian.Continuity.gaussianReal_fourth_moment] at h3
  rw [e1]
  have h8 : (v : ℝ) ^ 2 ≤ (T / N) ^ 2 := pow_le_pow_left₀ hv0 hvle 2
  have h9 : (T / N) * (v : ℝ) ≤ (T / N) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hvle h0
  nlinarith [mul_le_mul_of_nonneg_left h8 (sq_nonneg L),
    mul_le_mul_of_nonneg_left h9 (sq_nonneg L), sq_nonneg c]

end Moments

end SlopeScheme

end APosteriori.SlopeChain
