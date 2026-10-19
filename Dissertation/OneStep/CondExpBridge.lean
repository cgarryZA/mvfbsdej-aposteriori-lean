/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space

/-!
# From conditional identities to `L²` inner products

A one-step martingale difference is characterised *conditionally*: its conditional mean given
the past `m` vanishes. The energy method consumes that fact *unconditionally*, as an
inner-product identity in `L²(Ω)`. The passage between the two is the tower property: for `A`
measurable with respect to `m`,

  `∫ A · ξ = ∫ 𝔼[A · ξ | m] = ∫ A · 𝔼[ξ | m]`.

## Main statements

* `integral_mul_eq_zero_of_condExp_eq_zero` — an `m`-measurable factor against a conditionally
  centred variable integrates to zero.
-/

namespace Dissertation.OneStep

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : MeasurableSpace Ω} (hm : m ≤ mΩ)

include hm

/-- An `m`-measurable, bounded factor against a conditionally centred integrable variable
integrates to zero. -/
theorem integral_mul_eq_zero_of_condExp_eq_zero {A ξ : Ω → ℝ}
    (hA : StronglyMeasurable[m] A) (hAξ : Integrable (A * ξ) μ) (hξ : Integrable ξ μ)
    (h0 : μ[ξ | m] =ᵐ[μ] fun _ => (0 : ℝ)) :
    ∫ ω, A ω * ξ ω ∂μ = 0 := by
  have h1 : ∫ ω, A ω * ξ ω ∂μ = ∫ ω, (μ[A * ξ | m]) ω ∂μ := (integral_condExp hm).symm
  have h2 : μ[A * ξ | m] =ᵐ[μ] A * μ[ξ | m] :=
    condExp_mul_of_stronglyMeasurable_left hA hAξ hξ
  have h3 : (A * μ[ξ | m] : Ω → ℝ) =ᵐ[μ] fun _ => (0 : ℝ) := by
    filter_upwards [h0] with ω hω
    simp [Pi.mul_apply, hω]
  rw [h1, integral_congr_ae (h2.trans h3)]
  simp

end Dissertation.OneStep
