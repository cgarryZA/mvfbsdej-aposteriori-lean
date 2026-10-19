/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

/-!
# The Gaussian one-step increment

A Brownian increment over a step of length `τ` is a centred Gaussian variable of variance `τ`.
Its law fixes its mean, `0`, and its second moment, `τ`. The product of two independent
variables the first of which is centred has mean zero.

## Main statements

* `integral_gaussianStep_eq_zero` — a centred Gaussian step has mean zero.
* `integral_gaussianStep_sq` — a centred Gaussian step of variance `τ` has second moment `τ`.
* `integral_mul_eq_zero_of_indepFun` — two independent variables the first of which is centred
  have product of mean zero.
-/

namespace Dissertation.OneStep

open MeasureTheory ProbabilityTheory
open scoped NNReal

-- The sub-σ-algebra `m` is declared before the ambient `mΩ`, so that unannotated measurability
-- and the measure `μ` refer to the ambient space (Mathlib's convention for `condExp`).
variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (hm : m ≤ mΩ)

include hm

section Gaussian

variable {ΔW : Ω → ℝ} {τ : ℝ≥0}

omit hm [IsProbabilityMeasure μ] in
/-- A centred Gaussian step has mean zero. -/
theorem integral_gaussianStep_eq_zero (hW : Measurable ΔW) (hlaw : μ.map ΔW = gaussianReal 0 τ) :
    μ[ΔW] = 0 := by
  have : μ[ΔW] = ∫ x, x ∂(μ.map ΔW) :=
    (integral_map hW.aemeasurable aestronglyMeasurable_id).symm
  rw [this, hlaw, integral_id_gaussianReal]

omit hm [IsProbabilityMeasure μ] in
/-- A centred Gaussian step of variance `τ` has second moment `τ`. -/
theorem integral_gaussianStep_sq (hW : Measurable ΔW) (hlaw : μ.map ΔW = gaussianReal 0 τ) :
    ∫ ω, ΔW ω ^ 2 ∂μ = τ := by
  have h1 : ∫ ω, ΔW ω ^ 2 ∂μ = ∫ x, x ^ 2 ∂(μ.map ΔW) :=
    (integral_map hW.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable).symm
  have h2 : ∫ x, x ^ 2 ∂(gaussianReal 0 τ) = τ := by
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := τ)
    rw [variance_eq_integral aemeasurable_id] at hv
    simpa [integral_id_gaussianReal] using hv
  rw [h1, hlaw, h2]

end Gaussian

section Product

omit hm [IsProbabilityMeasure μ] in
/-- Two independent variables the first of which is centred have product of mean zero. -/
theorem integral_mul_eq_zero_of_indepFun {X Y : Ω → ℝ} (hXY : IndepFun X Y μ)
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) (hX0 : μ[X] = 0) :
    ∫ ω, X ω * Y ω ∂μ = 0 := by
  rw [hXY.integral_fun_mul_eq_mul_integral hX hY, hX0, zero_mul]

end Product

end Dissertation.OneStep
