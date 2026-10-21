/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.MModeAffine
import APosteriori.BenchmarkInstances

/-!
# The estimator and the initial datum

The estimator `Eπ` depends on the initial datum only through its almost-everywhere class.

## Main statements

* `epi_congr_ae` — `Eπ` is unchanged by an almost everywhere equal initial datum.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori
open MVFBSDEJ APosteriori

open APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc.Driver

/-- The estimator depends on the initial datum only through its almost-everywhere class. -/
theorem epi_congr_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {N d n m : ℕ}
    [NeZero N] {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
    {C : Coeffs ν n m d} {T : ℝ} (Θ : HVecCand D n m) {ξ ξ' : Fin n → Ω → ℝ}
    (h : ∀ a, ξ a =ᵐ[μ] ξ' a) : Θ.Epi C T ξ = Θ.Epi C T ξ' := by
  have key : ∀ a, ∫ ω, (Θ.X a 0 ω - ξ a ω) ^ 2 ∂μ = ∫ ω, (Θ.X a 0 ω - ξ' a ω) ^ 2 ∂μ :=
    fun a => integral_congr_ae ((h a).mono fun ω hω => by simp only [hω])
  simp only [HVecCand.Epi, key]

end APosteriori
