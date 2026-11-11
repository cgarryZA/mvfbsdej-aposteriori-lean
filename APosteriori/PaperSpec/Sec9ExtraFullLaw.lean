/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.EnlGridDrivers
import APosteriori.BenchmarkFullTuple

/-!
# §7.1.2 of the a-posteriori paper: the drift of the full-tuple-law benchmark

Section and equation numbers refer to the a-posteriori paper at `aef0a71f`. The full-tuple-law
benchmark of §6.1.2 (`correctedFullTupleCoeffs`, whose arguments `β₁`, `β₂` are the feedback
constants `κ_F`, `κ_B`) has the drift `b = 𝔪 − κ_F y` with the statistic
`𝔪 = λ_X 𝔼X + λ_Y 𝔼Y + λ_Z 𝔼Z + λ_U 𝔼 ∫_E U dν` of the law of the tuple.

## Main definitions

* `APosteriori.PaperSpec.sec9_fulllaw_drift` — a perturbation of the integrands alone moves the
  drift by `λ_Z 𝔼[δZᵢ] + λ_U 𝔼[∫_E δUᵢ dν]`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori

universe u v w

/-- §7.1.2, the drift of the full-tuple-law benchmark under a perturbation of the integrands
("Perturbing `Z` or `U` alone also changes the forward drift through `λ_Z 𝔼[δZ_i]` or
`λ_U 𝔼[∫_E δU_i(e) ν(de)]`, respectively"). For a finite mark measure `ν`, any `κ_F, κ_B`,
`λ_X, λ_Y, λ_Z, λ_U`, `σ₀` and `h₀`, on the uniform grid `τ = T / N`, let `Θπ` be a tuple and `Θ`
a candidate with the forward and backward states of `Θπ`. Then at every step `i`, almost surely,
the drift read along `Θ` with its own laws exceeds the drift read along `Θπ` with its laws by
`λ_Z 𝔼[δZᵢ] + λ_U 𝔼[∫_E δUᵢ dν]`, with `δZᵢ = Ẑᵢ − Zᵢ` and `δUᵢ = Ûᵢ − Uᵢ` the differences of the
Brownian and jump integrands. In particular a `Z`-only perturbation moves it by `λ_Z 𝔼[δZᵢ]` and a
`U`-only perturbation by `λ_U 𝔼[∫_E δUᵢ dν]`. -/
def sec9_fulllaw_drift : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) (hτ : 0 < T / N)
    (β₁ β₂ lX lY lZ lU : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
    (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
    (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1)
    (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
    (∀ k, Θ.X 0 k =ᵐ[P] (Θπ.fwd 0).X k) → (∀ k, Θ.Y 0 k =ᵐ[P] (Θπ.bwd 0).Y k) →
    ∀ i : Fin N, ∀ᵐ ω ∂P,
      Θ.toTuple.evalB (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) T i 0 ω
        - Θπ.evalB (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) T i 0 ω
      = lZ * ∫ ω', ((Θ.Z 0 i ω').fst 0 - ((Θπ.bwd 0).Z i ω').fst 0) ∂P
        + lU * ∫ ω', ∫ e, ((Θ.Z 0 i ω').snd e - ((Θπ.bwd 0).Z i ω').snd e) ∂ν ∂P

end APosteriori.PaperSpec
