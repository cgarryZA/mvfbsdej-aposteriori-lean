/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.SlopeStep.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The slope of an implicit Gaussian step

For a slope field `U` with `|(H_{s₀} U)''| ≤ b`, `s₀ = m τ / 2`, and `(C / √(2m)) b √τ ≤ 1/2`, the
equation `p = (H_{τ Σ(h, p)} U')(y)` has exactly one solution `p(y) ∈ [0, 1]`; it is a Lipschitz
function of `y` with derivative `r / (1 - e)`.

## Main statements

* `existsUnique_stepP` — existence and uniqueness of the slope.
* `abs_stepP_sub_le` — the slope is `2 b`-Lipschitz.
* `hasDerivAt_stepP` — its derivative.
-/

namespace APosteriori.Slope

open Set MeasureTheory ProbabilityTheory LevyStochCalc.Probability Filter Asymptotics
open scoped NNReal Topology

variable {T : ℝ} (S : SlopeCoeff T) {h τ b : ℝ} {U U' : ℝ → ℝ}

open Classical in
/-- **The slope of the implicit step**: the solution `p ∈ [0, 1]` of `p = (H_{τ Σ(h, p)} U')(y)`,
and `0` if there is none. -/
noncomputable def stepP (h τ : ℝ) (U' : ℝ → ℝ) (y : ℝ) : ℝ :=
  if H : ∃ q ∈ Icc (0 : ℝ) 1, gaussAvg (S.var h τ q) U' y = q then H.choose else 0

variable {S}

/-- The correction of a step at any coefficient `|σ| ≤ C` and any variance `≥ 2 s₀`. -/
theorem abs_half_mul_gaussD2_le (hτ : 0 < τ) (hU : IsSlopeField U U')
    (hb : ∀ y, |gaussD2 (S.baseVar τ) U y| ≤ b) {σ : ℝ} (hσ : |σ| ≤ S.C) {t : ℝ≥0}
    (ht : 2 * S.baseVar τ ≤ t) (y : ℝ) :
    |τ / 2 * σ * gaussD2 t U' y| ≤ S.stepC * b * √τ := by
  have h1 := hU.abs_gaussD2_le (S.baseVar_ne_zero hτ) hb ht y
  rw [← S.half_mul_div_sqrt_baseVar hτ, abs_mul, abs_mul, abs_of_pos (half_pos hτ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hσ (half_pos hτ).le) h1 (abs_nonneg _)
    (mul_nonneg (half_pos hτ).le S.C_nonneg)

/-- The map `q ↦ (H_{τ Σ(h, q)} U')(y)` is Lipschitz with constant `(C / √(2m)) b √τ`. -/
theorem abs_gaussAvg_var_sub_le (hh : h ∈ Icc 0 T) (hτ : 0 < τ) (hU : IsSlopeField U U')
    (hb : ∀ y, |gaussD2 (S.baseVar τ) U y| ≤ b) (y : ℝ) {q q' : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hq' : q' ∈ Icc (0 : ℝ) 1) :
    |gaussAvg (S.var h τ q) U' y - gaussAvg (S.var h τ q') U' y|
      ≤ S.stepC * b * √τ * |q - q'| := by
  obtain ⟨t, ht, -, hteq⟩ := exists_gaussAvg_sub_eq hU.growth' (S.var_ne_zero hh hτ hq)
    (S.var_ne_zero hh hτ hq') y
  have ht2 : 2 * S.baseVar τ ≤ t :=
    (le_min (S.two_mul_baseVar_le hh hτ hq) (S.two_mul_baseVar_le hh hτ hq')).trans ht
  have h1 := hU.abs_gaussD2_le (S.baseVar_ne_zero hτ) hb ht2 y
  rw [hteq, S.coe_var hh hτ hq, S.coe_var hh hτ hq', ← S.half_mul_div_sqrt_baseVar hτ,
    show 1 / 2 * (τ * S.Sg h q - τ * S.Sg h q') * gaussD2 t U' y
      = τ / 2 * (S.Sg h q - S.Sg h q') * gaussD2 t U' y by ring,
    abs_mul, abs_mul, abs_of_pos (half_pos hτ)]
  calc _ ≤ τ / 2 * (S.C * |q - q'|) * (b / √(S.baseVar τ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (S.Sg_lip h hh q hq q' hq')
          (half_pos hτ).le) h1 (abs_nonneg _) ?_
        have := S.C_nonneg
        positivity
    _ = _ := by ring

/-- **The slope equation has exactly one solution.** -/
theorem existsUnique_stepP (hh : h ∈ Icc 0 T) (hτ : 0 < τ) (hU : IsSlopeField U U')
    (hb : ∀ y, |gaussD2 (S.baseVar τ) U y| ≤ b) (hs : S.stepC * b * √τ ≤ 1 / 2) (y : ℝ) :
    ∃! q, q ∈ Icc (0 : ℝ) 1 ∧ gaussAvg (S.var h τ q) U' y = q := by
  obtain ⟨q, hq, hfix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (f := fun q => gaussAvg (S.var h τ q) U' y)
    (SlopeCoeff.continuousOn_of_lip fun q hq q' hq' => abs_gaussAvg_var_sub_le hh hτ hU hb y hq hq')
    zero_le_one fun q _ => gaussAvg_mem_Icc hU.cont hU.mem _ y
  refine ⟨q, ⟨hq, hfix⟩, fun q' ⟨hq', hfix'⟩ => ?_⟩
  have h1 := abs_gaussAvg_var_sub_le hh hτ hU hb y hq' hq
  rw [hfix', hfix.eq] at h1
  have h2 : |q' - q| ≤ 1 / 2 * |q' - q| :=
    h1.trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))

section Slope

variable (hh : h ∈ Icc 0 T) (hτ : 0 < τ) (hU : IsSlopeField U U')
  (hb : ∀ y, |gaussD2 (S.baseVar τ) U y| ≤ b) (hs : S.stepC * b * √τ ≤ 1 / 2)

include hh hτ hU hb hs

theorem stepP_spec (y : ℝ) : stepP S h τ U' y ∈ Icc (0 : ℝ) 1 ∧
    gaussAvg (S.var h τ (stepP S h τ U' y)) U' y = stepP S h τ U' y := by
  obtain ⟨q, hq, -⟩ := existsUnique_stepP hh hτ hU hb hs y
  have H : ∃ q ∈ Icc (0 : ℝ) 1, gaussAvg (S.var h τ q) U' y = q := ⟨q, hq⟩
  rw [stepP, dif_pos H]
  exact H.choose_spec

/-- The slope of the step is `2 b`-Lipschitz. -/
theorem abs_stepP_sub_le (y y' : ℝ) :
    |stepP S h τ U' y - stepP S h τ U' y'| ≤ 2 * b * |y - y'| := by
  obtain ⟨hp, hpe⟩ := stepP_spec hh hτ hU hb hs y
  obtain ⟨hp', hpe'⟩ := stepP_spec hh hτ hU hb hs y'
  set p := stepP S h τ U' y
  set p' := stepP S h τ U' y'
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0)
  have h1 : |gaussAvg (S.var h τ p) U' y - gaussAvg (S.var h τ p) U' y'| ≤ b * |y - y'| := by
    have := (lipschitzWith_of_hasDerivAt_abs_le
      (fun x => hasDerivAt_gaussAvg (S.var_ne_zero hh hτ hp) hU.growth' x)
      (hU.abs_gaussD1_le (S.baseVar_ne_zero hτ) hb (S.baseVar_le hh hτ hp))).dist_le_mul y y'
    rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal b hb0] at this
  have h2 := (abs_gaussAvg_var_sub_le hh hτ hU hb y' hp hp').trans
    (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  have h3 : |p - p'| ≤ |gaussAvg (S.var h τ p) U' y - gaussAvg (S.var h τ p) U' y'|
      + |gaussAvg (S.var h τ p) U' y' - gaussAvg (S.var h τ p') U' y'| := by
    have := abs_sub_le (gaussAvg (S.var h τ p) U' y) (gaussAvg (S.var h τ p) U' y')
      (gaussAvg (S.var h τ p') U' y')
    rwa [hpe, hpe'] at this ⊢
  linarith

theorem continuous_stepP : Continuous (stepP S h τ U') :=
  (LipschitzWith.of_dist_le_mul (K := (2 * b).toNNReal) fun y y' => by
    rw [Real.dist_eq, Real.dist_eq]
    exact (abs_stepP_sub_le hh hτ hU hb hs y y').trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))).continuous

/-- **The derivative of the slope** is `r / (1 - e)`, with the curvature `r` and the correction
`e = ½ τ Σ_q (H U')''` at the variance of the step. -/
theorem hasDerivAt_stepP (y : ℝ) :
    HasDerivAt (stepP S h τ U')
      (gaussD1 (S.var h τ (stepP S h τ U' y)) U' y /
        (1 - τ / 2 * S.Sq h (stepP S h τ U' y) *
          gaussD2 (S.var h τ (stepP S h τ U' y)) U' y)) y := by
  obtain ⟨hp, hpe⟩ := stepP_spec hh hτ hU hb hs y
  set P := stepP S h τ U' with hP
  set v := S.var h τ (P y) with hv
  set r := gaussD1 v U' y with hr
  set e := τ / 2 * S.Sq h (P y) * gaussD2 v U' y with he
  have he1 : |e| ≤ 1 / 2 := (abs_half_mul_gaussD2_le hτ hU hb (S.abs_Sq_le h hh _ hp)
    (S.two_mul_baseVar_le hh hτ hp) y).trans hs
  have he2 : 1 - e ≠ 0 := by have := (abs_le.1 he1).2; linarith
  -- the derivative of `(q, y) ↦ H_{τ Σ(h, q)} U' (y)`
  have hF : HasFDerivAt (fun x : ℝ × ℝ => gaussAvg (S.var h τ x.1) U' x.2)
      (e • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ) (P y, y) := by
    have h0 := (hasStrictFDerivAt_gaussAvg hU.growth' (p := (τ * S.Sg h (P y), y))
      (mul_pos hτ (S.Sg_pos hh hp))).hasFDerivAt
    have h1 : HasFDerivAt (fun x : ℝ × ℝ => (τ * S.Sg h x.1, x.2))
        ((τ • (S.Sq h (P y) • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (P y, y) := by
      refine HasFDerivAt.prodMk (HasFDerivAt.const_mul ?_ τ) hasFDerivAt_snd
      exact (S.Sg_deriv h hh _ hp).comp_hasFDerivAt (f := Prod.fst) (P y, y) hasFDerivAt_fst
    refine (h0.comp (P y, y) h1).congr_fderiv ?_
    ext
    · simp only [SlopeCoeff.var, hv, he, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, _root_.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply,
        _root_.add_apply, smul_eq_mul]
      ring
    · simp only [SlopeCoeff.var, hv, hr, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, _root_.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply,
        _root_.add_apply, smul_eq_mul]
      ring
  have hPc : Tendsto (fun x => (P x, x)) (𝓝 y) (𝓝 (P y, y)) :=
    ((continuous_stepP hh hτ hU hb hs).prodMk continuous_id).tendsto y
  have hbig : (fun x => ((P x, x) : ℝ × ℝ) - (P y, y)) =O[𝓝 y] fun x => x - y := by
    refine IsBigO.of_bound (max (2 * b) 1) (Eventually.of_forall fun x => ?_)
    rw [Prod.mk_sub_mk, Prod.norm_mk, max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
    exact max_le_max (abs_stepP_sub_le hh hτ hU hb hs x y) le_rfl
  have h2 := (hF.isLittleO.comp_tendsto hPc).trans_isBigO hbig
  rw [hasDerivAt_iff_isLittleO]
  refine (h2.const_mul_left (1 - e)⁻¹).congr_left fun x => ?_
  have hx := (stepP_spec hh hτ hU hb hs x).2
  simp only [Function.comp_apply, Prod.mk_sub_mk, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  rw [← hP] at hx
  rw [hx, hpe]
  field_simp
  ring

end Slope

end APosteriori.Slope
