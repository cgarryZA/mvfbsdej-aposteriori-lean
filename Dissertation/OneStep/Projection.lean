/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.OneStep.StepInputs

/-!
# Conditional projection coefficients

For a vector step `V` over the past `m` whose coordinates have second moments `c i`, and a
square-integrable next value `Yₙ`, the projection coefficient of `Yₙ` on the coordinate `Vᵢ` is
`Z̃ᵢ := (c i)⁻¹ E[Yₙ Vᵢ | m]`. By the tower property an `m`-measurable factor `A` sees only the
conditional mean of what it is integrated against: `∫ A g = ∫ A · E[g | m]`, and in `L²`,
`⟨A, Yₙ⟩ = ∫ A · E[Yₙ | m]`.

## Main definitions

* `projCoeff` — the projection coefficients.

## Main statements

* `integral_mul_eq_integral_mul_condExp` — an `m`-measurable factor integrates against `g` and
  against `E[g | m]` to the same value.
* `inner_toLp_toLp_eq_of_condExp` — for `m`-measurable `A`, `⟨A, Yₙ⟩ = ∫ A · E[Yₙ | m]`.
-/

namespace Dissertation.OneStep

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  (hm : m ≤ mΩ)

section PullOut

include hm in
/-- Integrating an `m`-measurable factor against `g` or against `E[g | m]` gives the same value. -/
theorem integral_mul_eq_integral_mul_condExp {A g : Ω → ℝ} (hAm : StronglyMeasurable[m] A)
    (hAg : Integrable (fun ω => A ω * g ω) μ) (hg : Integrable g μ) :
    ∫ ω, A ω * g ω ∂μ = ∫ ω, A ω * (μ[g | m]) ω ∂μ := by
  rw [← integral_condExp hm (f := fun ω => A ω * g ω)]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hAm hAg hg)

include hm in
/-- For `m`-measurable `A`, `⟨A, Yₙ⟩ = ⟨A, E[Yₙ | m]⟩`. -/
theorem inner_toLp_toLp_eq_of_condExp {A Yn : Ω → ℝ} (hA : MemLp A 2 μ)
    (hAm : StronglyMeasurable[m] A) (hYn : MemLp Yn 2 μ) :
    inner ℝ (hA.toLp A) (hYn.toLp Yn) = ∫ ω, A ω * (μ[Yn | m]) ω ∂μ := by
  rw [inner_toLp_toLp hA hYn]
  exact integral_mul_eq_integral_mul_condExp hm hAm (hA.integrable_mul hYn)
    (hYn.integrable one_le_two)

end PullOut

section Projection

variable {d : ℕ}

variable (m μ) in
/-- The projection coefficient of `Yₙ` on a coordinate `Vᵢ` of second moment `c i`:
`(c i)⁻¹ E[Yₙ Vᵢ | m]`. -/
noncomputable def projCoeff (V : Ω → Fin d → ℝ) (c : Fin d → ℝ) (Yn : Ω → ℝ) (i : Fin d) :
    Ω → ℝ :=
  fun ω => (c i)⁻¹ * (μ[fun ω => Yn ω * V ω i | m]) ω

end Projection

end Dissertation.OneStep
