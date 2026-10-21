/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.ContMarkMeasure
import Mathlib.Probability.Independence.Basic
import APosteriori.TrainingLossBound
import LevyStochCalc.Poisson.CompensatedProfile
import APosteriori.SolverRollout
import APosteriori.ScoringCondIndep
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Linear growth of the linear benchmark at a frozen law

With `L = benchLip`, the coefficients of the linear benchmark read at the law `δ₀` grow linearly:
`‖b(t, θ, δ₀)‖ ≤ 4L ‖θ‖`, `‖σ(t, θ, δ₀)‖ ≤ ‖σ₀‖ + 4L ‖θ‖`, and likewise for `h` and `f`. The
tuple space has measurable singletons.

## Main statements

* `bench_growth_dirac` — the linear growth at `δ₀`.
* `measurableSingletonClass_tupleH` — the tuple space has measurable singletons.
-/

open MeasureTheory ProbabilityTheory Filter MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness
        APosteriori.WellPosedness MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec

namespace APosteriori
open MVFBSDEJ APosteriori

open APosteriori.CoupledFBSDEJ LevyStochCalc.Driver

/-- **The linear benchmark has linear growth at the frozen law `δ₀`**: with `L = benchLip`,
`‖b(t, θ, δ₀)‖ ≤ 4L ‖θ‖`, `‖σ(t, θ, δ₀)‖ ≤ ‖σ₀‖ + 4L ‖θ‖`, `‖h(t, θ, δ₀)‖ ≤ ‖h₀‖ + 4L ‖θ‖`. -/
theorem bench_growth_dirac {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (abar cbar Gbar β₁ β₂ : ℝ) (σ₀ : EuclideanSpace ℝ (Fin n × Fin d))
    (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) (t : ℝ) (θ : TupleH ν n m d) :
    ‖(benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).b t θ (P2.dirac 0)‖
        ≤ 4 * benchLip (d := d) ν G abar cbar β₁ β₂ * ‖θ‖
      ∧ ‖(benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ (P2.dirac 0)‖
        ≤ ‖σ₀‖ + 4 * benchLip (d := d) ν G abar cbar β₁ β₂ * ‖θ‖
      ∧ ‖(benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ (P2.dirac 0)‖
        ≤ ‖h₀‖ + 4 * benchLip (d := d) ν G abar cbar β₁ β₂ * ‖θ‖ := by
  have hl := lipschitzCoefficients_bench (ν := ν) (G := G) (abar := abar) (cbar := cbar)
    (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) (d := d) t θ 0 (P2.dirac 0)
    (P2.dirac 0)
  obtain ⟨hb0, hσ0, hh0, -⟩ := bench_origin (ν := ν) (G := G) (abar := abar) (cbar := cbar)
    (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) t
  have hw : w2H (P2.dirac (0 : TupleH ν n m d)) (P2.dirac 0) = 0 := w2_self _
  rw [hw, add_zero, sub_zero, hb0, hσ0, hh0, sub_zero] at hl
  have hL := benchLip_nonneg (d := d) (ν := ν) (G := G) (abar := abar) (cbar := cbar)
    (β₁ := β₁) (β₂ := β₂)
  have h4 : benchLip (d := d) ν G abar cbar β₁ β₂ * tupleNorm θ
      ≤ 4 * benchLip (d := d) ν G abar cbar β₁ β₂ * ‖θ‖ := by
    have := mul_le_mul_of_nonneg_left (tupleNorm_le_four_mul_norm θ) hL
    linarith
  have hσ := norm_sub_norm_le ((benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ (P2.dirac 0)) σ₀
  have hh := norm_sub_norm_le ((benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ (P2.dirac 0)) h₀
  have n1 := norm_nonneg ((benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ (P2.dirac 0) - σ₀)
  have n2 := norm_nonneg ((benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ (P2.dirac 0) - h₀)
  have n3 := norm_nonneg ((benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).b t θ (P2.dirac 0))
  have n4 := norm_nonneg ((benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).f t θ (P2.dirac 0)
    - (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).f t 0 (P2.dirac 0))
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The tuple space has measurable singletons. -/
theorem measurableSingletonClass_tupleH {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] (n m d : ℕ) :
    MeasurableSingletonClass (TupleH ν n m d) :=
  inferInstance

attribute [local instance] measurableSingletonClass_tupleH

end APosteriori
