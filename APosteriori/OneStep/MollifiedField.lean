/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.AffineTemplate
import LevyStochCalc.Analysis.RademacherShift

/-!
# Mollification of the fields of the recursion

Let `ṽ` be the mollification of a good field `v` by a normalised bump function of outer radius `r`.
It is smooth, satisfies the invariant of `v`, and lies within `C_v r` of `v`. As `∇ṽ(x)` is the
average of `∇v(x − s)` and `A ↦ tr R_A` is convex,

`𝔣[ṽ](x) ≤ E 𝔣[v](x − s) + r (dim X / c_Q) (1 + |x|²)`

for the potential `𝔣[v](x) = (1 + |x|²) tr R_{∇v(x)}`. So for a square-integrable `U` there is a
deterministic shift `s`, `|s| < r`, such that `v` is differentiable at `U − s` almost surely and
`E 𝔣[ṽ](U) ≤ E 𝔣[v](U − s) + r (dim X / c_Q) (1 + E|U|²)`.

A good field with `E|U|² + E|v(U)|² ≤ B` for some random `U` satisfies `|v(0)| ≤ (1 + C_v) √B`.

## Main definitions

* `mollify` — the mollification.

## Main statements

* `StepConst.IsLevel.mollify`, `StepConst.IsGood.mollify` — the invariants.
* `StepConst.IsGood.contDiff_mollify`, `StepConst.IsGood.norm_mollify_sub_le`.
* `StepConst.IsGood.potential_mollify_le` — the potential of the mollification.
* `StepConst.IsGood.exists_shift` — the choice of a shift.
* `StepConst.IsGood.norm_zero_le` — the value at `0`.
-/

namespace APosteriori.OneStep

open MeasureTheory Module LevyStochCalc.Analysis
open scoped Convolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {G : X →L[ℝ] Y} {v : X → Y} {τ Λ L T₀ β γ a : ℝ} {S : StepConst Λ L T₀ β γ a}

/-- The mollification of a field by a normalised bump function. -/
noncomputable def mollify (ρ : ContDiffBump (0 : X)) (v : X → Y) : X → Y :=
  ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v

variable (ρ : ContDiffBump (0 : X))

theorem mollify_eq_integral (v : X → Y) :
    mollify ρ v = fun x => ∫ s, v (x - s) ∂bumpMeasure ρ volume :=
  funext fun x => normed_convolution_eq_integral v x

namespace StepConst

/-- The mollification keeps the invariant of the field with `j` steps to go. -/
theorem IsLevel.mollify [CompleteSpace Y] {j : ℕ} (hv : S.IsLevel G τ j v) (hτ : 0 < τ)
    (hj : j * τ ≤ T₀) : S.IsLevel G τ j (mollify ρ v) := by
  rw [mollify_eq_integral]
  exact hv.average hτ hj id fun x =>
    (hv.isGood hτ hj).lipschitzWith.integrable_translate_bumpMeasure x

namespace IsGood

variable (hv : S.IsGood G v)
include hv

/-- The mollification of a good field is good. -/
theorem mollify [CompleteSpace Y] : S.IsGood G (mollify ρ v) := by
  rw [mollify_eq_integral]
  exact hv.average id fun x => hv.lipschitzWith.integrable_translate_bumpMeasure x

/-- The mollification is continuously differentiable. -/
theorem contDiff_mollify [CompleteSpace Y] : ContDiff ℝ 1 (OneStep.mollify ρ v) :=
  hv.lipschitzWith.contDiff_normed_convolution (μ := volume) (ρ := ρ) (n := 1)

/-- The mollification is differentiable everywhere. -/
theorem differentiable_mollify [CompleteSpace Y] : Differentiable ℝ (OneStep.mollify ρ v) :=
  (hv.contDiff_mollify ρ).differentiable (by simp)

/-- `|ṽ(x) − v(x)| ≤ C_v r`. -/
theorem norm_mollify_sub_le [CompleteSpace Y] (x : X) :
    ‖OneStep.mollify ρ v x - v x‖ ≤ S.Cv G * ρ.rOut := by
  have h := hv.lipschitzWith.dist_normed_convolution_le (μ := volume) (ρ := ρ) x
  rwa [Real.coe_toNNReal _ (S.Cv_nonneg G), dist_eq_norm] at h

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- `|v(0)| ≤ (1 + C_v) √B` when `E|U|² + E|v(U)|² ≤ B`. -/
theorem norm_zero_le [IsProbabilityMeasure P] {U : Ω → X} (hU : MemLp U 2 P) {B : ℝ}
    (hB : ∫ ω, ‖U ω‖ ^ 2 ∂P + ∫ ω, ‖v (U ω)‖ ^ 2 ∂P ≤ B) :
    ‖v 0‖ ≤ (1 + S.Cv G) * Real.sqrt B := by
  have hCv := S.Cv_nonneg G
  have i1 : Integrable (fun ω => ‖U ω‖ ^ 2) P := (memLp_two_iff_integrable_sq_norm hU.1).1 hU
  have hvU : MemLp (fun ω => v (U ω)) 2 P := by
    refine (memLp_comp_of_lipschitz hv.lipschitzWith (hU.toLp U)).ae_eq ?_
    filter_upwards [hU.coeFn_toLp] with ω h
    rw [h]
  have i2 : Integrable (fun ω => ‖v (U ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hvU.1).1 hvU
  have h1 : ∀ ω, ‖v 0‖ ^ 2 ≤ (1 + S.Cv G) ^ 2 * (‖U ω‖ ^ 2 + ‖v (U ω)‖ ^ 2) := fun ω => by
    have e1 : ‖v 0‖ ≤ ‖v (U ω)‖ + S.Cv G * ‖U ω‖ := by
      have e2 := hv.norm_sub_le 0 (U ω)
      rw [zero_sub, norm_neg] at e2
      have e3 := norm_le_norm_add_norm_sub' (v 0) (v (U ω))
      linarith
    refine (pow_le_pow_left₀ (norm_nonneg _) e1 2).trans ?_
    nlinarith [sq_nonneg (S.Cv G * ‖v (U ω)‖ - ‖U ω‖), sq_nonneg ‖U ω‖, sq_nonneg ‖v (U ω)‖,
      mul_nonneg hCv (sq_nonneg ‖U ω‖), mul_nonneg hCv (sq_nonneg ‖v (U ω)‖)]
  have h2 := integral_mono (μ := P) (integrable_const _) ((i1.add i2).const_mul _) h1
  simp only [Pi.add_apply, integral_const, probReal_univ, one_smul] at h2
  rw [integral_const_mul, integral_add i1 i2] at h2
  have hB0 : 0 ≤ B := le_trans (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)) hB
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hB0]
  exact h2.trans (by gcongr)

variable [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ Y]

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ Y] in
/-- The potential at a shifted point where the field is differentiable. -/
theorem potential_sub_le {x s : X} (hd : DifferentiableAt ℝ v (x - s)) {r : ℝ} (hs : ‖s‖ ≤ r) :
    S.potential G v (x - s) ≤ finrank ℝ X / S.cQ * (1 + 2 * ‖x‖ ^ 2 + 2 * r ^ 2) := by
  have hc := S.cQ_pos
  refine (S.potential_le hv hd).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (_root_.norm_sub_le x s) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  nlinarith [sq_nonneg (‖x‖ - ‖s‖)]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- A good field is differentiable at almost every shift inside the ball. -/
theorem ae_differentiableAt_bump (x : X) : ∀ᵐ s ∂bumpMeasure ρ volume,
    DifferentiableAt ℝ v (x - s) ∧ ‖s‖ ≤ ρ.rOut := by
  filter_upwards [(bumpMeasure_absolutelyContinuous ρ volume).ae_le
    (hv.lipschitzWith.ae_differentiableAt_sub x), ae_bumpMeasure_mem_ball ρ volume] with s h1 h2
  exact ⟨h1, (mem_ball_zero_iff.1 h2).le⟩

/-- **The potential of the mollification**:
`𝔣[ṽ](x) ≤ E 𝔣[v](x − s) + r (dim X / c_Q) (1 + |x|²)`. -/
theorem potential_mollify_le (x : X) :
    S.potential G (OneStep.mollify ρ v) x
      ≤ ∫ s, S.potential G v (x - s) ∂bumpMeasure ρ volume
        + ρ.rOut * (finrank ℝ X / S.cQ) * (1 + ‖x‖ ^ 2) := by
  borelize (X →L[ℝ] Y)
  have hc := S.cQ_pos
  have hr := ρ.rOut_pos.le
  set μ := bumpMeasure ρ (volume : Measure X) with hμ
  set A : X → X →L[ℝ] Y := fun s => fderiv ℝ v (x - s) with hA
  have hAm : AEStronglyMeasurable A μ :=
    (hv.lipschitzWith.integrable_fderiv_translate_bumpMeasure x).1
  have hAC : ∀ᵐ s ∂μ, ‖A s‖ ≤ S.Cv G := ae_of_all _ fun s => hv.norm_fderiv_le _
  have hae := hv.ae_differentiableAt_bump ρ x
  have hco : ∀ᵐ s ∂μ, EnergyCoer G S.ε S.θ S.cQ (A s) := by
    filter_upwards [hae] with s hs using hv.energyCoer_fderiv hs.1.hasFDerivAt
  have e1 : fderiv ℝ (OneStep.mollify ρ v) x = ∫ s, A s ∂μ :=
    hv.lipschitzWith.fderiv_normed_convolution x
  have hj := fun j => energyVal_integral_le (G := G) (θ := S.θ) S.ε_pos.le hAm hAC hco hc
    (stdOrthonormalBasis ℝ X j)
  have h1 : energyTrace G S.ε S.θ (∫ s, A s ∂μ) ≤ ∫ s, energyTrace G S.ε S.θ (A s) ∂μ := by
    unfold energyTrace
    rw [integral_finsetSum _ fun j _ => (hj j).1]
    exact Finset.sum_le_sum fun j _ => (hj j).2
  have i1 : Integrable (fun s => energyTrace G S.ε S.θ (A s)) μ := by
    unfold energyTrace; exact integrable_finsetSum _ fun j _ => (hj j).1
  have i2 : Integrable (fun s => S.potential G v (x - s)) μ := by
    refine (integrable_const (finrank ℝ X / S.cQ * (1 + 2 * ‖x‖ ^ 2 + 2 * ρ.rOut ^ 2))).mono'
      (S.measurable_potential.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    filter_upwards [hae] with s hs
    change ‖S.potential G v (x - s)‖ ≤ _
    rw [Real.norm_of_nonneg (S.potential_nonneg hv hs.1)]
    exact hv.potential_sub_le hs.1 hs.2
  have hw : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
  have h2 : ∫ s, (1 + ‖x‖ ^ 2) * energyTrace G S.ε S.θ (A s) ∂μ
      ≤ ∫ s, (S.potential G v (x - s) + ρ.rOut * (finrank ℝ X / S.cQ) * (1 + ‖x‖ ^ 2)) ∂μ := by
    refine integral_mono_ae (i1.const_mul _) (i2.add (integrable_const _)) ?_
    filter_upwards [hae, hco] with s hs hcs
    have k1 := hcs.energyTrace_nonneg hc
    have k2 := hcs.energyTrace_le hc
    have k3 : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x - s‖ ^ 2) + ρ.rOut * (1 + ‖x‖ ^ 2) := by
      have e2 := norm_sub_sq_real x s
      have e3 := real_inner_le_norm x s
      have e4 := mul_le_mul_of_nonneg_left hs.2 (norm_nonneg x)
      nlinarith [sq_nonneg ‖s‖, mul_nonneg hr (sq_nonneg (1 - ‖x‖))]
    change (1 + ‖x‖ ^ 2) * energyTrace G S.ε S.θ (A s)
      ≤ (1 + ‖x - s‖ ^ 2) * energyTrace G S.ε S.θ (A s) + _
    have k4 := mul_le_mul_of_nonneg_right k3 k1
    have k5 := mul_le_mul_of_nonneg_left k2 (mul_nonneg hr hw)
    linarith
  rw [integral_const_mul, integral_add i2 (integrable_const _)] at h2
  simp only [integral_const, probReal_univ, one_smul] at h2
  rw [potential, e1]
  exact (mul_le_mul_of_nonneg_left h1 hw).trans h2

/-- **The choice of a shift.** For a square-integrable `U` there is `s` with `|s| < r` such that `v`
is differentiable at `U − s` almost surely and
`E 𝔣[ṽ](U) ≤ E 𝔣[v](U − s) + r (dim X / c_Q) (1 + E|U|²)`. -/
theorem exists_shift [IsProbabilityMeasure P] {U : Ω → X} (hU : MemLp U 2 P) :
    ∃ s ∈ Metric.ball (0 : X) ρ.rOut, (∀ᵐ ω ∂P, DifferentiableAt ℝ v (U ω - s)) ∧
      ∫ ω, S.potential G (OneStep.mollify ρ v) (U ω) ∂P
        ≤ ∫ ω, S.potential G v (U ω - s) ∂P
          + ρ.rOut * (finrank ℝ X / S.cQ) * (1 + ∫ ω, ‖U ω‖ ^ 2 ∂P) := by
  have hc := S.cQ_pos
  have hr := ρ.rOut_pos.le
  -- a measurable version
  obtain ⟨U', hU'm, hU'e⟩ := hU.1.aemeasurable
  have hU' : MemLp U' 2 P := hU.ae_eq hU'e
  have i0 : Integrable (fun ω => ‖U' ω‖ ^ 2) P := (memLp_two_iff_integrable_sq_norm hU'.1).1 hU'
  have hpm : Measurable (S.potential G v) := S.measurable_potential
  have hsub : Measurable fun p : Ω × X => U' p.1 - p.2 :=
    (hU'm.comp measurable_fst).sub measurable_snd
  have hprod : ∀ᵐ p ∂P.prod (bumpMeasure ρ volume),
      DifferentiableAt ℝ v (U' p.1 - p.2) ∧ ‖p.2‖ ≤ ρ.rOut := by
    refine (Measure.ae_prod_iff_ae_ae ?_).2 (ae_of_all _ fun ω =>
      hv.ae_differentiableAt_bump ρ (U' ω))
    exact (hsub (measurableSet_of_differentiableAt ℝ v)).inter
      (measurableSet_le measurable_snd.norm measurable_const)
  have hΦ : Integrable (fun p : Ω × X => S.potential G v (U' p.1 - p.2))
      (P.prod (bumpMeasure ρ volume)) := by
    have hb : Integrable (fun ω => finrank ℝ X / S.cQ * (1 + 2 * ‖U' ω‖ ^ 2 + 2 * ρ.rOut ^ 2)) P :=
      (((integrable_const _).add (i0.const_mul 2)).add (integrable_const _)).const_mul _
    refine (hb.comp_fst (bumpMeasure ρ volume)).mono' (hpm.comp hsub).aestronglyMeasurable ?_
    filter_upwards [hprod] with p hp
    change ‖S.potential G v (U' p.1 - p.2)‖ ≤ _
    rw [Real.norm_of_nonneg (S.potential_nonneg hv hp.1)]
    exact hv.potential_sub_le hp.1 hp.2
  obtain ⟨s, hs, h1, h2, h3⟩ := hv.lipschitzWith.exists_shift_ae_differentiableAt
    (μ := volume) (ρ := ρ) hU'm.aemeasurable hΦ
  refine ⟨s, hs, ?_, ?_⟩
  · filter_upwards [h1, hU'e] with ω e1 e2
    rwa [e2]
  · have e1 : ∫ ω, S.potential G v (U ω - s) ∂P = ∫ ω, S.potential G v (U' ω - s) ∂P :=
      integral_congr_ae (by filter_upwards [hU'e] with ω e; rw [e])
    have e2 : ∫ ω, S.potential G (OneStep.mollify ρ v) (U ω) ∂P
        = ∫ ω, S.potential G (OneStep.mollify ρ v) (U' ω) ∂P :=
      integral_congr_ae (by filter_upwards [hU'e] with ω e; rw [e])
    have e3 : ∫ ω, ‖U ω‖ ^ 2 ∂P = ∫ ω, ‖U' ω‖ ^ 2 ∂P :=
      integral_congr_ae (by filter_upwards [hU'e] with ω e; rw [e])
    rw [e1, e2, e3]
    have hm := hv.mollify ρ
    have hdm := hv.differentiable_mollify ρ
    have i1 : Integrable (fun ω => S.potential G (OneStep.mollify ρ v) (U' ω)) P := by
      refine (((integrable_const (1 : ℝ)).add i0).const_mul (finrank ℝ X / S.cQ)).mono'
        (S.measurable_potential.comp hU'm).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      change ‖S.potential G (OneStep.mollify ρ v) (U' ω)‖ ≤ _
      rw [Real.norm_of_nonneg (S.potential_nonneg hm (hdm _))]
      exact S.potential_le hm (hdm _)
    have i2 := hΦ.integral_prod_left
    have i3 : Integrable (fun ω => ρ.rOut * (finrank ℝ X / S.cQ) * (1 + ‖U' ω‖ ^ 2)) P :=
      ((integrable_const (1 : ℝ)).add i0).const_mul _
    have h4 := integral_mono (μ := P) i1 (i2.add i3) fun ω => hv.potential_mollify_le ρ (U' ω)
    simp only [Pi.add_apply] at h4
    rw [integral_add i2 i3, integral_const_mul, integral_add (integrable_const _) i0] at h4
    simp only [integral_const, probReal_univ, one_smul] at h4
    linarith

end IsGood

end StepConst

end APosteriori.OneStep
