/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.GaussianStep
import APosteriori.OneStep.L2Increments
import APosteriori.CoupledFBSDEJ.EnergyIdentityBridge

/-!
# Products of a past-measurable factor and an independent variable

Let `m` be the σ-algebra of the past. An `m`-measurable factor `A` and a variable `ξ`
independent of `m` are independent, so their product `A ξ` is integrable when `A` and `ξ` are,
and square-integrable when `A` and `ξ` are.

## Main statements

* `indepFun_of_stronglyMeasurable_of_indep` — an `m`-measurable factor and a variable
  independent of `m` are independent.
* `integrable_sq_mul_sq_of_indep` — the product of their squares is integrable when both are
  square-integrable.
* `memLp_two_mul_of_indep` — their product is square-integrable when both are.
* `integrable_mul_of_indep` — their product is integrable when both are.
-/

namespace APosteriori.OneStep
open APosteriori

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section Products

/-- An `m`-measurable factor and a variable independent of `m` are independent. -/
theorem indepFun_of_stronglyMeasurable_of_indep {β : Type*} [MeasurableSpace β] {A : Ω → ℝ}
    {ξ : Ω → β} (hAm : StronglyMeasurable[m] A)
    (hind : Indep (MeasurableSpace.comap ξ inferInstance) m μ) : IndepFun A ξ μ :=
  (indep_of_indep_of_le_right hind hAm.measurable.comap_le).symm

/-- The product of the squares of an `m`-measurable square-integrable factor and a
square-integrable variable independent of `m` is integrable. -/
theorem integrable_sq_mul_sq_of_indep {A ξ : Ω → ℝ} (hA : MemLp A 2 μ)
    (hAm : StronglyMeasurable[m] A) (hξ : MemLp ξ 2 μ)
    (hind : Indep (MeasurableSpace.comap ξ inferInstance) m μ) :
    Integrable (fun ω => A ω ^ 2 * ξ ω ^ 2) μ := by
  have h2 : IndepFun (fun ω => A ω ^ 2) (fun ω => ξ ω ^ 2) μ :=
    (indepFun_of_stronglyMeasurable_of_indep hAm hind).comp (measurable_id.pow_const 2)
      (measurable_id.pow_const 2)
  exact h2.integrable_mul hA.integrable_sq hξ.integrable_sq

/-- The product of an `m`-measurable square-integrable factor and a square-integrable variable
independent of `m` is square-integrable. -/
theorem memLp_two_mul_of_indep {A ξ : Ω → ℝ} (hA : MemLp A 2 μ) (hAm : StronglyMeasurable[m] A)
    (hξ : MemLp ξ 2 μ) (hind : Indep (MeasurableSpace.comap ξ inferInstance) m μ) :
    MemLp (fun ω => A ω * ξ ω) 2 μ := by
  refine (memLp_two_iff_integrable_sq (f := fun ω => A ω * ξ ω)
    (hA.aestronglyMeasurable.mul hξ.aestronglyMeasurable)).mpr ?_
  simpa only [mul_pow] using integrable_sq_mul_sq_of_indep hA hAm hξ hind

/-- The product of an `m`-measurable integrable factor and an integrable variable independent of
`m` is integrable. -/
theorem integrable_mul_of_indep {A ξ : Ω → ℝ} (hA : Integrable A μ) (hAm : StronglyMeasurable[m] A)
    (hξ : Integrable ξ μ) (hind : Indep (MeasurableSpace.comap ξ inferInstance) m μ) :
    Integrable (fun ω => A ω * ξ ω) μ :=
  (indepFun_of_stronglyMeasurable_of_indep hAm hind).integrable_mul hA hξ

end Products

end APosteriori.OneStep
