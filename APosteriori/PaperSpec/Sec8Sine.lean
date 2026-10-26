/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.SineExamples
import APosteriori.BenchmarkSineEnergy
import APosteriori.PaperSpec.Sec4

/-!
# §6.1.3 of the a-posteriori paper: the sine-terminal benchmark

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`, which prints no
noise data `σ₀, h₀` for this benchmark; the nonzero martingale needs nondegenerate noise, a
hypothesis of `sec8_sine_nonzero_M`. The coefficient `c_sin` of the terminal datum
`g(x) = ax + c_sin sin(kx)` is written `ε` here.

## Main definitions

* `APosteriori.PaperSpec.sec8_sine_monotonicity` — the positive terminal slope gives
  `α = a − εk` and `β₁ = 0`.
* `APosteriori.PaperSpec.sec8_sine_reference` — the exact nonlinear discrete reference.
* `APosteriori.PaperSpec.sec8_sine_nonzero_M` — its orthogonal martingale is nonzero on every
  grid.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- §6.1.3: the positive terminal slope gives α = a − εk, β₁ = 0. -/
def sec8_sine_monotonicity : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
     (T β₂ a ε k : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
      (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν),
    0 ≤ ε → 0 ≤ k → 0 < a - ε*k → 0 < β₂ →
    (∀ x : ℝ, a - ε*k ≤ a + ε*k * Real.cos (k*x)) ∧
    Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) (a - ε*k) 0 β₂
      (sineCoeffs ν β₂ a ε k σ₀ h₀)

/-- §6.1.3, the exact nonlinear discrete reference: every exact discrete solution of the
sine-terminal benchmark has the printed closed form `Ȳ` of its value process, and the integrand
pair and martingale increments `Z̄, Ū, ΔM̄` that the passage evaluates through Lemma 3.4 without
printing them. -/
def sec8_sine_reference : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ T : ℝ, 0 < T →
    ∀ (β₂ a ε k : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
      (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
      (N : ℕ) [NeZero N] (hτ : 0 < T / N)
      (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
    Θ.IsScheme → Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T →
    (∀ j, (Θ.bwd 0).Y j =ᵐ[P] sineYbar ν β₂ a ε k σ₀ h₀ T (Θ.fwd 0).X j) ∧
    (∀ i, (Θ.bwd 0).Z i =ᵐ[P] sineZbar ν β₂ a ε k σ₀ h₀ T (Θ.fwd 0).X i) ∧
    (∀ i : Fin N, (fun ω => (Θ.bwd 0).M i.succ ω - (Θ.bwd 0).M i.castSucc ω)
      =ᵐ[P] sineDMbar D σ₀ h₀ ε k T (Θ.fwd 0).X i)

/-- §6.1.3: the nonlinear reference itself has a nonzero martingale on every grid,
including a single step and arbitrary initial data, under nondegenerate noise. -/
def sec8_sine_nonzero_M : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ T : ℝ, 0 < T →
    ∀ (β₂ a ε k : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
      (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
      (N : ℕ) [NeZero N] (hτ : 0 < T / N)
      (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
    ε ≠ 0 → k ≠ 0 →
    (σ₀ (0, 0) ≠ 0 ∨ ¬ ∀ᵐ e ∂ν, Real.sin (k * h₀ e 0) = 0) →
    Θ.IsScheme → Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T →
    0 < ∫ ω, (Θ.bwd 0).M (Fin.last N) ω ^ 2 ∂P

end APosteriori.PaperSpec
