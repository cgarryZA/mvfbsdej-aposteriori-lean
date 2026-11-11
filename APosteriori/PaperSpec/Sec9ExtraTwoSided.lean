/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.Benchmark
import APosteriori.EnlGridDrivers

/-!
# §7.1.1 of the a-posteriori paper: amplitude independence and zero exogenous diffusion

Section and equation numbers refer to the a-posteriori paper at `aef0a71f`. The setting is the
linear benchmark of §6.1.1 (`benchCoeffs`, whose arguments `β₁`, `β₂` are the feedback constants
`κ_F`, `κ_B`) on the grid drivers `levyL2GridDriversEnl` of the enlarged filtration, with the true
error `Dπ` of (1.2) and the estimator `Eπ` of Definition 3.6 (`HVecCand.Dpi`, `HVecCand.Epi`).

## Main definitions

* `APosteriori.PaperSpec.sec9_twosided_scaling` — along `Θπ + ε (Θ¹ − Θπ)`, `Dπ` and `Eπ` are
  `ε²` times those of `Θ¹`, and the effectivity does not depend on `ε ≠ 0`.
* `APosteriori.PaperSpec.sec9_sigma0_zero` — at `σ₀ = 0` the exact Brownian integrand vanishes.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori

universe u v w

/-- §7.1.1, the amplitude independence of the population quantities ("For a fixed perturbation
direction in the linear benchmark, both `Dπ` and `Eπ` scale as `ε²`, so the effectivity is
independent of amplitude"). For the linear benchmark of §6.1.1 at a coupling `G ∈ ℝ^{m×n}`, any
mark measure `ν`, jump floor `h₀` and constants `ā, c̄, ḡ, κ_F, κ_B, σ₀`, let `Θπ` be an exact
discrete solution on the uniform grid `τ = T / N` with initial datum `ξ₀`, `Θ¹` a candidate, `ε` a
real number and `Θᵉ` the candidate with `Θᵉ = Θπ + ε (Θ¹ − Θπ)` almost surely in every channel:
the forward and backward states, the integrands `(Z, U)` and the orthogonal martingale. Then
`Dπ(Θᵉ) = ε² Dπ(Θ¹)` and `Eπ(Θᵉ) = ε² Eπ(Θ¹)`, `Dπ` the true error against `Θπ` and `Eπ` the
estimator with the coefficients read along the candidate and its own laws; and for `ε ≠ 0`,
`Dπ(Θᵉ) / Eπ(Θᵉ) = Dπ(Θ¹) / Eπ(Θ¹)`. -/
def sec9_twosided_scaling : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (ξ₀ : Fin n → Ω → ℝ) (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
    (Θ₁ Θε : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) (ε : ℝ),
    Θπ.IsScheme → Θπ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
    (∀ a k, Θε.X a k =ᵐ[P] fun ω => (Θπ.fwd a).X k ω + ε * (Θ₁.X a k ω - (Θπ.fwd a).X k ω)) →
    (∀ c k, Θε.Y c k =ᵐ[P] fun ω => (Θπ.bwd c).Y k ω + ε * (Θ₁.Y c k ω - (Θπ.bwd c).Y k ω)) →
    (∀ c i, Θε.Z c i =ᵐ[P] fun ω => (Θπ.bwd c).Z i ω + ε • (Θ₁.Z c i ω - (Θπ.bwd c).Z i ω)) →
    (∀ c k, Θε.M c k =ᵐ[P] fun ω => (Θπ.bwd c).M k ω + ε * (Θ₁.M c k ω - (Θπ.bwd c).M k ω)) →
    Θε.Dpi Θπ.cand = ε ^ 2 * Θ₁.Dpi Θπ.cand
      ∧ Θε.Epi (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T ξ₀
        = ε ^ 2 * Θ₁.Epi (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T ξ₀
      ∧ (ε ≠ 0 → Θε.Dpi Θπ.cand / Θε.Epi (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T ξ₀
        = Θ₁.Dpi Θπ.cand / Θ₁.Epi (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T ξ₀)

/-- §7.1.1, zero exogenous diffusion ("When `σ₀ = 0`, the exact Brownian integrand `Z^π_i`
vanishes"). For the linear benchmark of §6.1.1 at a coupling `G ∈ ℝ^{m×n}` with `κ_F, κ_B ≥ 0`,
any `ā, c̄, ḡ`, any mark measure `ν` and jump floor `h₀`, and `σ₀ = 0`, every exact discrete
solution on the uniform grid `τ = T / N` has, at every step `i`, almost surely, Brownian
integrand `Zᵢ = 0`: every Brownian component of every backward coordinate vanishes. -/
def sec9_sigma0_zero : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
    (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    0 ≤ β₁ → 0 ≤ β₂ →
    Θ.IsScheme → Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ 0 h₀) T →
    ∀ i : Fin N, ∀ᵐ ω ∂P, ∀ (c : Fin m) (j : Fin d), ((Θ.bwd c).Z i ω).fst j = 0

end APosteriori.PaperSpec
