/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Slope.Coeff
import LevyStochCalc.Probability.GaussianAverageSemigroup

/-!
# One implicit Gaussian step of a slope field

A slope field is a `C¹` function on `ℝ` with derivative in `[0, 1]`. For slope coefficients `S`, a
time `h` and a step `τ`, the implicit step of a slope field `U` is

`V(y) = E U(y + w)`, `w ∼ N(0, τ Σ(h, p(y)))`, where `p(y) = E U'(y + w)`.

## Main definitions

* `IsSlopeField` — a `C¹` function with derivative in `[0, 1]`.
* `SlopeCoeff.var`, `SlopeCoeff.baseVar` — the variance `τ Σ(h, q)` and the reference variance
  `m τ / 2`.
* `IsStepOf` — the implicit step with its slope `p`, the curvature `r` and the correction `e`.

## Main statements

* `IsSlopeField.abs_gaussD1_le`, `IsSlopeField.abs_gaussD2_le` — the kernel derivatives of a slope
  at the variances of a step, from a bound of `(H_{s₀} U)''`.
-/

namespace APosteriori.Slope

open Set MeasureTheory ProbabilityTheory LevyStochCalc.Probability
open scoped NNReal

/-- **A slope field**: a `C¹` function whose derivative takes values in `[0, 1]`. -/
structure IsSlopeField (V V' : ℝ → ℝ) : Prop where
  deriv : ∀ y, HasDerivAt V (V' y) y
  cont : Continuous V'
  mem : ∀ y, V' y ∈ Icc (0 : ℝ) 1

namespace IsSlopeField

variable {U U' : ℝ → ℝ}

theorem abs_le (hU : IsSlopeField U U') (y : ℝ) : |U' y| ≤ 1 :=
  _root_.abs_le.2 ⟨by linarith [(hU.mem y).1], (hU.mem y).2⟩

theorem lipschitz (hU : IsSlopeField U U') : LipschitzWith 1 U := by
  simpa using lipschitzWith_of_hasDerivAt_abs_le hU.deriv hU.abs_le

theorem growth (hU : IsSlopeField U U') : HasLinearGrowth U := .of_lipschitz hU.lipschitz

theorem growth' (hU : IsSlopeField U U') : HasLinearGrowth U' := .of_bounded hU.cont hU.abs_le

theorem monotone (hU : IsSlopeField U U') : Monotone U :=
  monotone_of_hasDerivAt_nonneg hU.deriv fun y => (hU.mem y).1

theorem sub_le (hU : IsSlopeField U U') {x y : ℝ} (h : x ≤ y) : U y - U x ≤ y - x := by
  have := hU.lipschitz.dist_le_mul y x
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.2 h)] at this
  exact (le_abs_self _).trans this

theorem gaussD1_eq (hU : IsSlopeField U U') {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    gaussD1 v U y = gaussAvg v U' y :=
  gaussD1_eq_gaussAvg_of_deriv hv hU.growth hU.growth' hU.deriv y

theorem gaussD2_eq (hU : IsSlopeField U U') {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    gaussD2 v U y = gaussD1 v U' y :=
  gaussD2_eq_gaussD1_of_deriv hv hU.growth hU.growth' hU.deriv y

variable {b : ℝ} {s₀ : ℝ≥0}

/-- The first kernel derivative of the slope at a variance `≥ s₀`. -/
theorem abs_gaussD1_le (hU : IsSlopeField U U') (hs₀ : s₀ ≠ 0) (hb : ∀ y, |gaussD2 s₀ U y| ≤ b)
    {t : ℝ≥0} (ht : s₀ ≤ t) (y : ℝ) : |gaussD1 t U' y| ≤ b := by
  rw [← hU.gaussD2_eq ((pos_iff_ne_zero.2 hs₀).trans_le ht).ne']
  exact abs_gaussD2_le_of_le_var hU.growth hs₀ hb ht y

/-- The second kernel derivative of the slope at a variance `≥ 2 s₀`. -/
theorem abs_gaussD2_le (hU : IsSlopeField U U') (hs₀ : s₀ ≠ 0) (hb : ∀ y, |gaussD2 s₀ U y| ≤ b)
    {t : ℝ≥0} (ht : 2 * s₀ ≤ t) (y : ℝ) : |gaussD2 t U' y| ≤ b / √s₀ := by
  have hpos := pos_iff_ne_zero.2 hs₀
  have hst : s₀ ≤ t - s₀ := le_tsub_of_add_le_left (by rwa [← two_mul])
  have h1 : t - s₀ + s₀ = t := tsub_add_cancel_of_le (hst.trans tsub_le_self)
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb y)
  have := abs_gaussD2_add_le hU.growth' (v := t - s₀) (hpos.trans_le hst).ne' hs₀
    (β := b) (fun x => by rw [← hU.gaussD2_eq hs₀]; exact hb x) y
  rw [h1] at this
  refine this.trans (div_le_div_of_nonneg_left hb0 (Real.sqrt_pos.2 (by exact_mod_cast hpos)) ?_)
  exact Real.sqrt_le_sqrt (by exact_mod_cast hst)

end IsSlopeField

namespace SlopeCoeff

variable {T : ℝ} (S : SlopeCoeff T) {h τ q : ℝ}

/-- The variance `τ Σ(h, q)` of a step. -/
noncomputable def var (h τ q : ℝ) : ℝ≥0 := (τ * S.Sg h q).toNNReal

/-- The reference variance `m τ / 2`, half of the least variance of a step. -/
noncomputable def baseVar (τ : ℝ) : ℝ≥0 := (S.m * τ / 2).toNNReal

/-- The constant `C / √(2 m)` of the smallness condition of a step. -/
noncomputable def stepC : ℝ := S.C / √(2 * S.m)

theorem stepC_nonneg : 0 ≤ S.stepC := div_nonneg S.C_nonneg (Real.sqrt_nonneg _)

theorem coe_baseVar (hτ : 0 < τ) : (S.baseVar τ : ℝ) = S.m * τ / 2 :=
  Real.coe_toNNReal _ (by have := S.m_pos; positivity)

theorem baseVar_ne_zero (hτ : 0 < τ) : S.baseVar τ ≠ 0 := by
  have := S.m_pos
  exact (Real.toNNReal_pos.2 (by positivity)).ne'

theorem coe_var (hh : h ∈ Icc 0 T) (hτ : 0 < τ) (hq : q ∈ Icc (0 : ℝ) 1) :
    (S.var h τ q : ℝ) = τ * S.Sg h q :=
  Real.coe_toNNReal _ (mul_pos hτ (S.Sg_pos hh hq)).le

theorem two_mul_baseVar_le (hh : h ∈ Icc 0 T) (hτ : 0 < τ) (hq : q ∈ Icc (0 : ℝ) 1) :
    2 * S.baseVar τ ≤ S.var h τ q := by
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, S.coe_baseVar hτ, S.coe_var hh hτ hq, NNReal.coe_ofNat]
  nlinarith [(S.Sg_mem h hh q hq).1]

theorem baseVar_le (hh : h ∈ Icc 0 T) (hτ : 0 < τ) (hq : q ∈ Icc (0 : ℝ) 1) :
    S.baseVar τ ≤ S.var h τ q :=
  (le_mul_of_one_le_left zero_le one_le_two).trans (S.two_mul_baseVar_le hh hτ hq)

theorem var_ne_zero (hh : h ∈ Icc 0 T) (hτ : 0 < τ) (hq : q ∈ Icc (0 : ℝ) 1) :
    S.var h τ q ≠ 0 :=
  ((pos_iff_ne_zero.2 (S.baseVar_ne_zero hτ)).trans_le (S.baseVar_le hh hτ hq)).ne'

theorem coe_var_le (hh : h ∈ Icc 0 T) (hτ : 0 < τ) (hq : q ∈ Icc (0 : ℝ) 1) :
    (S.var h τ q : ℝ) ≤ τ := by
  rw [S.coe_var hh hτ hq]
  nlinarith [(S.Sg_mem h hh q hq).2]

/-- The kernel bound `b / √s₀` times `C τ / 2` is `(C / √(2m)) b √τ`. -/
theorem half_mul_div_sqrt_baseVar (hτ : 0 < τ) (b : ℝ) :
    τ / 2 * S.C * (b / √(S.baseVar τ)) = S.stepC * b * √τ := by
  have hm := S.m_pos
  have h1 : √(S.baseVar τ) = √(2 * S.m) * √τ / 2 := by
    rw [S.coe_baseVar hτ, ← Real.sqrt_mul (by positivity),
      show S.m * τ / 2 = 2 * S.m * τ / 2 ^ 2 by ring, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by norm_num)]
  have h2 : 0 < √(2 * S.m) := Real.sqrt_pos.2 (by positivity)
  have h3 : 0 < √τ := Real.sqrt_pos.2 hτ
  rw [h1, stepC]
  field_simp
  rw [Real.sq_sqrt hτ.le]
  ring

end SlopeCoeff

/-- **The implicit Gaussian step** `U ↦ V` at the time `h` with step `τ`: the slope `p` solves
`p = E U'(y + w)` with `w ∼ N(0, τ Σ(h, p))`, `V` is the average of `U` at that variance, and `r`,
`e` are the curvature and the correction in `p' = r / (1 - e)`. -/
structure IsStepOf {T : ℝ} (S : SlopeCoeff T) (h τ : ℝ) (U U' V V' p r e : ℝ → ℝ) : Prop where
  p_mem : ∀ y, p y ∈ Icc (0 : ℝ) 1
  p_eq : ∀ y, p y = gaussAvg (S.var h τ (p y)) U' y
  V_eq : ∀ y, V y = gaussAvg (S.var h τ (p y)) U y
  r_eq : ∀ y, r y = gaussD1 (S.var h τ (p y)) U' y
  e_eq : ∀ y, e y = τ / 2 * S.Sq h (p y) * gaussD2 (S.var h τ (p y)) U' y
  abs_e_le : ∀ y, |e y| ≤ 1 / 2
  r_cont : Continuous r
  e_cont : Continuous e
  p_deriv : ∀ y, HasDerivAt p (r y / (1 - e y)) y
  V'_eq : ∀ y, V' y = p y - τ / 2 * |S.Sq h (p y)| * r y ^ 2 / (1 - e y)

end APosteriori.Slope
