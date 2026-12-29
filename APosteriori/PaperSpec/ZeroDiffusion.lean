/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Setting
import APosteriori.Reg

/-!
# Zero diffusion: the Brownian integrand vanishes

This statement is not in the manuscript at `4fe69c21`. It is the first conclusion, `Z = 0`, of the
claim that for a finite mark measure and `σ ≡ 0`, `Z = 0` and `Reg(τ) ≤ C (τ + ω(τ)²)`. The bound on
`Reg(τ)` is not part of it.

## Main definitions

* `APosteriori.PaperSpec.finact_zero_diffusion` — if `σ ≡ 0`, then `Z = 0`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
  APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.Law

universe u v w

/-- Under joint Borel measurability and Assumptions 2.2, 2.3 and 2.5, if `σ(t, θ, μ) = 0` for all
`t ∈ [0, T]`, `θ` and `μ`, then every solution in `𝒮` satisfies `Z_s = 0` for almost every
`s ∈ [0, T]`, almost surely, and the part
`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} |Z_s − Ž_i|²_F ds` of `Reg(τ)` vanishes on every uniform grid. The
mark measure is σ-finite, infinite activity included, and no regularity of the coefficients in time
is assumed. -/
def finact_zero_diffusion : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (θ : TupleH ν n m d) (μ : P2 (TupleH ν n m d)), C.σ t θ μ = 0) →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), zMat Z ω s = 0)
      ∧ ∀ N : ℕ, cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (zMat Z) = 0

end APosteriori.PaperSpec
