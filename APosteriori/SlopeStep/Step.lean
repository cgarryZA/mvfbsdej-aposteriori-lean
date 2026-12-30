/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.SlopeStep.Implicit

/-!
# The implicit Gaussian step preserves slope fields

The step `V(y) = (H_{τ Σ(h, p(y))} U)(y)` of a slope field is `C¹` with
`V' = p - ½ τ |Σ_q(h, p)| r² / (1 - e)`, and `0 ≤ V' ≤ 1`. The bounds of `V'` follow from the
coupling of `y₁ + √(τ Σ₁) N` and `y₂ + √(τ Σ₂) N` with one Gaussian variable `N`, the inequality
`(√Σ₁ - √Σ₂)(p₁ √Σ₁ - p₂ √Σ₂) ≤ 0` and Bessel's inequality for `1, N`.

## Main statements

* `exists_isStepOf` — existence of the step of a slope field.
* `IsStepOf.isSlopeField` — the step is a slope field.
* `IsStepOf.abs_r_le`, `IsStepOf.abs_e_le_mul` — bounds of the curvature and the correction.
-/

namespace APosteriori.Slope

open Set MeasureTheory ProbabilityTheory LevyStochCalc.Probability Filter
open scoped NNReal Topology

variable {T : ℝ} {S : SlopeCoeff T} {h τ b : ℝ} {U U' V V' p r e : ℝ → ℝ}

/-! ### The coupling of two Gaussian averages -/

/-- A Gaussian integral of variance `v` as an integral against the standard Gaussian. -/
theorem integral_gaussianReal_eq_std (v : ℝ≥0) (F : ℝ → ℝ) (hF : Continuous F) :
    ∫ w, F w ∂gaussianReal 0 v = ∫ x, F (√v * x) ∂gaussianReal 0 1 := by
  have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(v : ℝ))
  have h2 : (NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _)) * 1 = v := by
    ext; simp [Real.sq_sqrt v.coe_nonneg]
  rw [mul_zero, h2] at h1
  rw [← h1, integral_map (by fun_prop) hF.aestronglyMeasurable]

/-- **The coupling bound**: the averages of a slope field at the variances `c₁²`, `c₂²` have
increments in `[0, y₂ - y₁]` if `(c₂ - c₁)(p₂ c₂ - p₁ c₁) ≤ 0` for their slopes `p₁`, `p₂`. -/
theorem IsSlopeField.gaussAvg_sub_mem (hU : IsSlopeField U U') {v₁ v₂ : ℝ≥0} (h₁ : v₁ ≠ 0)
    (h₂ : v₂ ≠ 0) {y₁ y₂ : ℝ} (hy : y₁ < y₂)
    (hc : (√v₂ - √v₁) * (gaussAvg v₂ U' y₂ * √v₂ - gaussAvg v₁ U' y₁ * √v₁) ≤ 0) :
    gaussAvg v₂ U y₂ - gaussAvg v₁ U y₁ ∈ Icc 0 (y₂ - y₁) := by
  have hUc : Continuous U := hU.growth.continuous
  -- the two averages and their first moments against the standard Gaussian
  have key : ∀ (v : ℝ≥0), v ≠ 0 → ∀ y,
      HasLinearGrowth (fun x => U (y + √v * x)) ∧
      ∫ x, U (y + √v * x) ∂gaussianReal 0 1 = gaussAvg v U y ∧
      ∫ x, x * U (y + √v * x) ∂gaussianReal 0 1 = gaussAvg v U' y * √v := by
    intro v hv y
    have hvp : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
    have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 hvp
    refine ⟨.of_affine (by fun_prop) (a := |U y|) (b := √v) fun x => ?_,
      (integral_gaussianReal_eq_std v (fun w => U (y + w)) (by fun_prop)).symm, ?_⟩
    · have := hU.lipschitz.dist_le_mul (y + √v * x) y
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, add_sub_cancel_left, abs_mul,
        abs_of_pos hs] at this
      linarith [abs_sub_abs_le_abs_sub (U (y + √v * x)) (U y)]
    · have h3 := hU.gaussD1_eq hv y
      rw [gaussD1, integral_gaussianReal_eq_std v (fun w => w * U (y + w)) (by fun_prop)] at h3
      simp only [mul_assoc] at h3
      rw [integral_const_mul, div_eq_iff hvp.ne'] at h3
      have h4 : √(v : ℝ) * √(v : ℝ) = v := Real.mul_self_sqrt hvp.le
      apply mul_left_cancel₀ hs.ne'
      rw [h3]
      linear_combination -gaussAvg v U' y * h4
  obtain ⟨g1, a1, b1⟩ := key v₁ h₁ y₁
  obtain ⟨g2, a2, b2⟩ := key v₂ h₂ y₂
  set A := gaussAvg v₂ U y₂ - gaussAvg v₁ U y₁ with hA
  set B := gaussAvg v₂ U' y₂ * √v₂ - gaussAvg v₁ U' y₁ * √v₁ with hB
  set k := √(v₂ : ℝ) - √v₁ with hk
  set a := y₂ - y₁ with ha
  set D : ℝ → ℝ := fun x => U (y₂ + √v₂ * x) - U (y₁ + √v₁ * x) with hD
  have hDg : HasLinearGrowth D := g2.sub g1
  have i0 : Integrable D (gaussianReal 0 1) := by
    simpa using hDg.integrable_translate 1 0
  have i1 : Integrable (fun x => x * D x) (gaussianReal 0 1) := by
    simpa using hDg.integrable_id_mul 1 0
  have j1 : ∀ {F : ℝ → ℝ}, HasLinearGrowth F → Integrable F (gaussianReal 0 1) := fun hF => by
    simpa using hF.integrable_translate 1 0
  have j2 : ∀ {F : ℝ → ℝ}, HasLinearGrowth F →
      Integrable (fun x => x * F x) (gaussianReal 0 1) := fun hF => by
    simpa using hF.integrable_id_mul 1 0
  have e0 : ∫ x, D x ∂gaussianReal 0 1 = A := by
    rw [hD, integral_sub (j1 g2) (j1 g1), a1, a2]
  have e1 : ∫ x, x * D x ∂gaussianReal 0 1 = B := by
    simp only [hD, mul_sub]
    rw [integral_sub (j2 g2) (j2 g1), b1, b2]
  have iD : Integrable (fun x => a * D x + k * (x * D x)) (gaussianReal 0 1) :=
    (i0.const_mul a).add (i1.const_mul k)
  have eD : ∫ x, (a * D x + k * (x * D x)) ∂gaussianReal 0 1 = a * A + k * B := by
    rw [integral_add (i0.const_mul a) (i1.const_mul k), integral_const_mul, integral_const_mul,
      e0, e1]
  -- the pointwise inequality `D² ≤ D (a + k x)`
  have hpt : ∀ x, D x ^ 2 ≤ a * D x + k * (x * D x) := by
    intro x
    have hz : (y₂ + √v₂ * x) - (y₁ + √v₁ * x) = a + k * x := by simp only [ha, hk]; ring
    rcases le_total (y₁ + √v₁ * x) (y₂ + √v₂ * x) with hle | hle
    · have u1 := hU.monotone hle
      have u2 := hU.sub_le hle
      have : 0 ≤ D x := sub_nonneg.2 u1
      have : D x ≤ a + k * x := by rw [← hz]; exact u2
      nlinarith
    · have u1 := hU.monotone hle
      have u2 := hU.sub_le hle
      have : D x ≤ 0 := sub_nonpos.2 u1
      have : a + k * x ≤ D x := by rw [← hz]; simp only [hD]; linarith
      nlinarith
  have hmain : A ^ 2 + B ^ 2 ≤ a * A + k * B := by
    have iq : Integrable (fun x : ℝ => A ^ 2 + B ^ 2 * x ^ 2 + 0 * x ^ 4) (gaussianReal 0 1) :=
      (integral_even_quartic_gaussianReal 1 (A ^ 2) (B ^ 2) 0).1
    have eq' := (integral_even_quartic_gaussianReal 1 (A ^ 2) (B ^ 2) 0).2
    have ix : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
      j1 (.of_lipschitz LipschitzWith.id)
    have il : Integrable (fun x => 2 * A * D x + 2 * B * (x * D x)) (gaussianReal 0 1) :=
      (i0.const_mul _).add (i1.const_mul _)
    have il2 : Integrable (fun x : ℝ => 2 * A * B * x) (gaussianReal 0 1) := ix.const_mul _
    have := integral_mono ((il.sub iq).sub il2) iD (fun x => by
      have := hpt x
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (D x - (A + B * x))])
    rw [eD, integral_sub' (il.sub iq) il2, integral_sub' il iq, eq', integral_add (i0.const_mul _)
      (i1.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, e0, e1,
      integral_self_gaussianReal_zero] at this
    simp only [NNReal.coe_one] at this
    nlinarith
  have hapos : 0 < a := sub_pos.2 hy
  have hA0 : 0 ≤ A := by
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg A, sq_nonneg B, mul_neg_of_pos_of_neg hapos hneg]
  refine ⟨hA0, ?_⟩
  by_contra hgt
  push Not at hgt
  nlinarith [sq_nonneg B, mul_pos (sub_pos.2 hgt) (hapos.trans hgt)]

/-! ### The step -/

namespace IsStepOf

theorem p_cont (H : IsStepOf S h τ U U' V V' p r e) : Continuous p :=
  continuous_iff_continuousAt.2 fun y => (H.p_deriv y).continuousAt

theorem half_le_one_sub_e (H : IsStepOf S h τ U U' V V' p r e) (y : ℝ) : 1 / 2 ≤ 1 - e y := by
  linarith [(abs_le.1 (H.abs_e_le y)).2]

theorem one_sub_e_pos (H : IsStepOf S h τ U U' V V' p r e) (y : ℝ) : 0 < 1 - e y := by
  linarith [H.half_le_one_sub_e y]

/-- The curvature is the second derivative of the average of `U` at a frozen variance. -/
theorem r_eq_gaussD2 (H : IsStepOf S h τ U U' V V' p r e) (hh : h ∈ Icc 0 T) (hτ : 0 < τ)
    (hU : IsSlopeField U U') (y : ℝ) : r y = gaussD2 (S.var h τ (p y)) U y := by
  rw [H.r_eq, hU.gaussD2_eq (S.var_ne_zero hh hτ (H.p_mem y))]

/-- The slope is the first derivative of the average of `U` at a frozen variance. -/
theorem p_eq_gaussD1 (H : IsStepOf S h τ U U' V V' p r e) (hh : h ∈ Icc 0 T) (hτ : 0 < τ)
    (hU : IsSlopeField U U') (y : ℝ) : p y = gaussD1 (S.var h τ (p y)) U y := by
  rw [hU.gaussD1_eq (S.var_ne_zero hh hτ (H.p_mem y))]
  exact H.p_eq y

/-- The curvature is bounded by a bound of `(H_{s₀} U)''`. -/
theorem abs_r_le (H : IsStepOf S h τ U U' V V' p r e) (hh : h ∈ Icc 0 T) (hτ : 0 < τ)
    (hU : IsSlopeField U U') (hb : ∀ y, |gaussD2 (S.baseVar τ) U y| ≤ b) (y : ℝ) :
    |r y| ≤ b := by
  rw [H.r_eq]
  exact hU.abs_gaussD1_le (S.baseVar_ne_zero hτ) hb (S.baseVar_le hh hτ (H.p_mem y)) y

/-- The correction is `O(√τ)`. -/
theorem abs_e_le_mul (H : IsStepOf S h τ U U' V V' p r e) (hh : h ∈ Icc 0 T) (hτ : 0 < τ)
    (hU : IsSlopeField U U') (hb : ∀ y, |gaussD2 (S.baseVar τ) U y| ≤ b) (y : ℝ) :
    |e y| ≤ S.stepC * b * √τ := by
  rw [H.e_eq]
  exact abs_half_mul_gaussD2_le hτ hU hb (S.abs_Sq_le h hh _ (H.p_mem y))
    (S.two_mul_baseVar_le hh hτ (H.p_mem y)) y

theorem hasDerivAt (H : IsStepOf S h τ U U' V V' p r e) (hh : h ∈ Icc 0 T) (hτ : 0 < τ)
    (hU : IsSlopeField U U') (y : ℝ) : HasDerivAt V (V' y) y := by
  have hp := H.p_mem y
  have hs : HasDerivAt (fun y => τ * S.Sg h (p y)) (τ * (S.Sq h (p y) * (r y / (1 - e y)))) y :=
    ((S.Sg_deriv h hh _ hp).comp y (H.p_deriv y)).const_mul τ
  have h1 := hasDerivAt_gaussAvg_comp hU.growth hs (mul_pos hτ (S.Sg_pos hh hp))
  have h2 : V = fun y => gaussAvg (τ * S.Sg h (p y)).toNNReal U y := funext H.V_eq
  rw [h2]
  refine h1.congr_deriv ?_
  change gaussD1 (S.var h τ (p y)) U y + _ * (1 / 2 * gaussD2 (S.var h τ (p y)) U y) = _
  rw [← H.p_eq_gaussD1 hh hτ hU, ← H.r_eq_gaussD2 hh hτ hU, H.V'_eq,
    abs_of_nonpos (S.Sq_nonpos h hh _ hp)]
  ring

theorem continuous_V' (H : IsStepOf S h τ U U' V V' p r e) (hh : h ∈ Icc 0 T) :
    Continuous V' := by
  have h1 : Continuous fun y => S.Sq h (p y) :=
    (S.continuousOn_Sq hh).comp_continuous H.p_cont H.p_mem
  have h2 : V' = fun y => p y - τ / 2 * |S.Sq h (p y)| * r y ^ 2 / (1 - e y) := funext H.V'_eq
  rw [h2]
  exact H.p_cont.sub (((continuous_const.mul h1.abs).mul (H.r_cont.pow 2)).div
    (continuous_const.sub H.e_cont) fun y => (H.one_sub_e_pos y).ne')

/-- The increments of a step lie in `[0, y₂ - y₁]`. -/
theorem sub_mem (H : IsStepOf S h τ U U' V V' p r e) (hh : h ∈ Icc 0 T) (hτ : 0 < τ)
    (hU : IsSlopeField U U') {y₁ y₂ : ℝ} (hy : y₁ < y₂) : V y₂ - V y₁ ∈ Icc 0 (y₂ - y₁) := by
  have h1 := H.p_mem y₁
  have h2 := H.p_mem y₂
  rw [H.V_eq, H.V_eq]
  refine hU.gaussAvg_sub_mem (S.var_ne_zero hh hτ h1) (S.var_ne_zero hh hτ h2) hy ?_
  rw [← H.p_eq, ← H.p_eq, S.coe_var hh hτ h1, S.coe_var hh hτ h2, Real.sqrt_mul hτ.le,
    Real.sqrt_mul hτ.le]
  have h3 := S.coupling h hh _ h2 _ h1
  have h4 := Real.mul_self_sqrt hτ.le
  calc _ = √τ * √τ * ((√(S.Sg h (p y₂)) - √(S.Sg h (p y₁))) *
        (p y₂ * √(S.Sg h (p y₂)) - p y₁ * √(S.Sg h (p y₁)))) := by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h3

/-- **The step of a slope field is a slope field.** -/
theorem isSlopeField (H : IsStepOf S h τ U U' V V' p r e) (hh : h ∈ Icc 0 T) (hτ : 0 < τ)
    (hU : IsSlopeField U U') : IsSlopeField V V' where
  deriv := H.hasDerivAt hh hτ hU
  cont := H.continuous_V' hh
  mem y := by
    have m1 : Monotone V := fun y₁ y₂ hy => by
      rcases hy.eq_or_lt with rfl | hy
      · exact le_rfl
      · exact sub_nonneg.1 (H.sub_mem hh hτ hU hy).1
    have m2 : Monotone fun y => y - V y := fun y₁ y₂ hy => by
      rcases hy.eq_or_lt with rfl | hy
      · exact le_rfl
      · have := (H.sub_mem hh hτ hU hy).2
        change y₁ - V y₁ ≤ y₂ - V y₂
        linarith
    have d1 := H.hasDerivAt hh hτ hU y
    have d2 := (hasDerivAt_id y).sub d1
    refine ⟨?_, ?_⟩
    · rw [← d1.deriv]; exact m1.deriv_nonneg
    · have : 0 ≤ 1 - V' y := by rw [← d2.deriv]; exact m2.deriv_nonneg
      linarith

/-- The slope of a step differs from its derivative by a nonnegative term of order `τ`. -/
theorem p_sub_V'_nonneg (H : IsStepOf S h τ U U' V V' p r e) (hτ : 0 < τ) (y : ℝ) :
    0 ≤ p y - V' y := by
  have := H.one_sub_e_pos y
  rw [H.V'_eq, sub_sub_cancel]
  positivity

/-- The derivative of the slope is bounded by `2 b`. -/
theorem abs_deriv_p_le (H : IsStepOf S h τ U U' V V' p r e) (hr : ∀ y, |r y| ≤ b) (y : ℝ) :
    |r y / (1 - e y)| ≤ 2 * b := by
  rw [abs_div, abs_of_pos (H.one_sub_e_pos y), div_le_iff₀ (H.one_sub_e_pos y)]
  nlinarith [hr y, H.half_le_one_sub_e y, abs_nonneg (r y)]

/-- The variance of the step is Lipschitz with constant `2 C τ b`. -/
theorem abs_var_sub_le (H : IsStepOf S h τ U U' V V' p r e) (hh : h ∈ Icc 0 T) (hτ : 0 < τ)
    (hr : ∀ y, |r y| ≤ b) (x y : ℝ) :
    |(S.var h τ (p x) : ℝ) - S.var h τ (p y)| ≤ 2 * S.C * τ * b * |x - y| := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hr 0)
  have h1 := (lipschitzWith_of_hasDerivAt_abs_le H.p_deriv (H.abs_deriv_p_le hr)).dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h1
  have h2 := S.Sg_lip h hh _ (H.p_mem x) _ (H.p_mem y)
  rw [S.coe_var hh hτ (H.p_mem x), S.coe_var hh hτ (H.p_mem y), ← mul_sub, abs_mul,
    abs_of_pos hτ]
  calc _ ≤ τ * (S.C * (2 * b * |x - y|)) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h1 S.C_nonneg)
    _ = _ := by ring

end IsStepOf

/-! ### Existence -/

/-- The curvature `(H_s U')'` of the implicit step. -/
noncomputable def stepR (S : SlopeCoeff T) (h τ : ℝ) (U' : ℝ → ℝ) (y : ℝ) : ℝ :=
  gaussD1 (S.var h τ (stepP S h τ U' y)) U' y

/-- The correction `½ τ Σ_q (H_s U')''` of the implicit step. -/
noncomputable def stepE (S : SlopeCoeff T) (h τ : ℝ) (U' : ℝ → ℝ) (y : ℝ) : ℝ :=
  τ / 2 * S.Sq h (stepP S h τ U' y) * gaussD2 (S.var h τ (stepP S h τ U' y)) U' y

/-- The implicit step `H_s U`. -/
noncomputable def stepV (S : SlopeCoeff T) (h τ : ℝ) (U U' : ℝ → ℝ) (y : ℝ) : ℝ :=
  gaussAvg (S.var h τ (stepP S h τ U' y)) U y

/-- The derivative of the implicit step. -/
noncomputable def stepV' (S : SlopeCoeff T) (h τ : ℝ) (U' : ℝ → ℝ) (y : ℝ) : ℝ :=
  stepP S h τ U' y - τ / 2 * |S.Sq h (stepP S h τ U' y)| * stepR S h τ U' y ^ 2 /
    (1 - stepE S h τ U' y)

/-- **The implicit step of a slope field** exists when `(C / √(2m)) b √τ ≤ 1/2`. -/
theorem isStepOf_step (hh : h ∈ Icc 0 T) (hτ : 0 < τ) (hU : IsSlopeField U U')
    (hb : ∀ y, |gaussD2 (S.baseVar τ) U y| ≤ b) (hs : S.stepC * b * √τ ≤ 1 / 2) :
    IsStepOf S h τ U U' (stepV S h τ U U') (stepV' S h τ U') (stepP S h τ U') (stepR S h τ U')
      (stepE S h τ U') := by
  have hm := fun y => (stepP_spec hh hτ hU hb hs y).1
  have hpc := continuous_stepP hh hτ hU hb hs
  have hvc : Continuous fun y => ((τ * S.Sg h (stepP S h τ U' y), y) : ℝ × ℝ) :=
    (continuous_const.mul ((S.continuousOn_Sg hh).comp_continuous hpc hm)).prodMk continuous_id
  have hpos := fun y => mul_pos hτ (S.Sg_pos hh (hm y))
  exact
  { p_mem := hm
    p_eq := fun y => (stepP_spec hh hτ hU hb hs y).2.symm
    V_eq := fun _ => rfl
    r_eq := fun _ => rfl
    e_eq := fun _ => rfl
    abs_e_le := fun y => (abs_half_mul_gaussD2_le hτ hU hb (S.abs_Sq_le h hh _ (hm y))
      (S.two_mul_baseVar_le hh hτ (hm y)) y).trans hs
    r_cont := continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp (f := fun y => ((τ * S.Sg h (stepP S h τ U' y), y) : ℝ × ℝ))
        (continuousAt_gaussD1 hU.growth' (hpos y)) hvc.continuousAt
    e_cont := (continuous_const.mul ((S.continuousOn_Sq hh).comp_continuous hpc hm)).mul
      (continuous_iff_continuousAt.2 fun y =>
        ContinuousAt.comp (f := fun y => ((τ * S.Sg h (stepP S h τ U' y), y) : ℝ × ℝ))
          (continuousAt_gaussD2 hU.growth' (hpos y)) hvc.continuousAt)
    p_deriv := hasDerivAt_stepP hh hτ hU hb hs
    V'_eq := fun _ => rfl }

/-- **Existence of the implicit step** of a slope field, which is again a slope field. -/
theorem exists_isStepOf (hh : h ∈ Icc 0 T) (hτ : 0 < τ) (hU : IsSlopeField U U')
    (hb : ∀ y, |gaussD2 (S.baseVar τ) U y| ≤ b) (hs : S.stepC * b * √τ ≤ 1 / 2) :
    ∃ V V' p r e, IsSlopeField V V' ∧ IsStepOf S h τ U U' V V' p r e :=
  ⟨_, _, _, _, _, (isStepOf_step hh hτ hU hb hs).isSlopeField hh hτ hU,
    isStepOf_step hh hτ hU hb hs⟩

end APosteriori.Slope
