/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.Benchmark
import APosteriori.EnlGridDrivers

/-!
# §9.1.7 of the a-posteriori paper: channel sensitivity at matched discrete error

Statement and equation numbers refer to the a-posteriori paper at `9d76681b`. The propositions
are the population identities the subsection invokes, in the setting of Section 8 (the linear
benchmark of §8.1.1, `benchCoeffs`, on the grid drivers `levyL2GridDriversEnl` of the enlarged
filtration, with the estimator `Eπ` of Definition 3.9 and the true error `Dπ` of Definition 3.10
of `HVecCand`). `Eπ` is the sum of four terms: the initial residual energy `E|X̂₀ − ξ₀|²`, the
terminal residual energy `E|Ŷ_N − g(X̂_N, Law X̂_N)|²`, and the maxima over the steps of the
cumulative forward and backward residual energies `E|Cˣᵢ|²` and `E|Cʸᵢ|²`. For an integrand-only
perturbation of the scalar benchmark the four terms are `0`, `0`, `β₁² A` and `A`, so the
cumulative residuals share `Eπ` as `β₁² : 1`; for a perturbation of the orthogonal martingale
alone only the backward cumulative term is nonzero; the predicted effectivity `(1 + β₁²)⁻¹` of
Remark 8.1 is `1/1.09 ≃ 0.9174` at `β₁ = 0.3` and `1/5 = 0.2` at `β₁ = 2`; and along a
perturbation direction scaled by `ε`, both `Dπ` and `Eπ` scale with `ε²`.

## Main definitions

* `APosteriori.PaperSpec.sec9_matched_shares` — the four residual terms of an integrand-only
  perturbation: `0`, `0`, `β₁² A`, `A`.
* `APosteriori.PaperSpec.sec9_matched_predictions` — the predicted effectivities at
  `β₁ = 0.3` and `β₁ = 2`.
* `APosteriori.PaperSpec.sec9_matched_scaling` — `Dπ` and `Eπ` of `Θπ + ε (Θ¹ − Θπ)` are `ε²`
  times those of `Θ¹`, and the effectivity does not depend on `ε ≠ 0`.
* `APosteriori.PaperSpec.sec9_matched_M_only` — the four residual terms of an M-only
  perturbation: `0`, `0`, `0`, `E|M̂_N|²`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

universe u v w

/-- §9.1.7, the residual shares of an integrand-only perturbation. Under the hypotheses of
`rem_exact_effectivity` (the scalar linear benchmark `m = n = d = 1`, `G = 1`, an exact discrete
solution `Θπ` on the uniform grid `τ = T / N` with initial datum `ξ₀`, and a candidate `Θ` with the
forward and backward states and the martingale of `Θπ` and any square-integrable node-adapted
integrands `(Ẑᵢ, Ûᵢ)`), the four terms of `Eπ` are: the initial residual energy
`E|X̂₀ − ξ₀|² = 0`, the terminal residual energy `E|Ŷ_N − g(X̂_N, Law X̂_N)|² = 0`, the maximum
of the cumulative forward residual energies `maxᵢ E|Cˣᵢ|² = β₁² A` and the maximum of the
cumulative backward residual energies `maxᵢ E|Cʸᵢ|² = A`, where
`A = ∑ᵢ τ E(|Ẑᵢ − Zᵢ|² + ‖Ûᵢ − Uᵢ‖²_{L²(ν)})`. -/
def sec9_matched_shares : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (abar cbar Gbar β₁ β₂ : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
    (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (ξ₀ : Fin 1 → Ω → ℝ)
    (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1)
    (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
    Θπ.IsScheme →
    Θπ.Follows (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
    (∀ a k, Θ.X a k =ᵐ[P] (Θπ.fwd a).X k) → (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k) →
    (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k) →
    ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂P = 0
      ∧ ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG
          (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) c ω) ^ 2 ∂P
        = 0
      ∧ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ∫ ω, Θ.resX
          (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω ^ 2
            ∂P)
        = β₁ ^ 2 * ∑ i, T / N * ∑ c, ∫ ω, ‖Θ.Z c i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂P
      ∧ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ∫ ω, Θ.resY
          (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T i c ω ^ 2
            ∂P)
        = ∑ i, T / N * ∑ c, ∫ ω, ‖Θ.Z c i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂P

/-- §9.1.7, the predicted effectivities. The effectivity `1 / (1 + β₁²)` of Remark 8.1 is
`1 / 1.09`, which is `0.9174` to four decimals, at `β₁ = 0.3`, and `1 / 5 = 0.2` at `β₁ = 2`. -/
def sec9_matched_predictions : Prop :=
  1 / (1 + (0.3 : ℝ) ^ 2) = 1 / 1.09 ∧ |1 / (1.09 : ℝ) - 0.9174| < 0.00005
    ∧ 1 / (1 + (2 : ℝ) ^ 2) = 1 / 5 ∧ (1 / 5 : ℝ) = 0.2

/-- §9.1.7, the quadratic scaling in `ε`. For the linear benchmark of §8.1.1 with a coupling
`G ∈ ℝ^{m×n}`, let `Θπ` be an exact discrete solution on the uniform grid `τ = T / N` with
initial datum `ξ₀`, let `Θ¹` be a candidate and `ε` a real number, and let the candidate `Θᵉ`
be `Θπ + ε (Θ¹ − Θπ)` almost surely in every channel: the forward and backward states, the
integrands `(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν)` and the orthogonal martingale. Then
`Dπ(Θᵉ) = ε² Dπ(Θ¹)` and `Eπ(Θᵉ) = ε² Eπ(Θ¹)`, and for `ε ≠ 0` the effectivity of `Θᵉ` is that
of `Θ¹`: `Dπ(Θᵉ) / Eπ(Θᵉ) = Dπ(Θ¹) / Eπ(Θ¹)`. -/
def sec9_matched_scaling : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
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

/-- §9.1.7, the martingale channel contributes only to the backward cumulative residual. Under
the hypotheses of `sec8_Mmode` (an exact discrete solution `Θπ` following coefficients `C` with
vanishing martingale, and a candidate `Θ` with the states and the integrands of `Θπ`), with the
initial datum `X₀` of `Θπ`, the initial residual energy, the terminal residual energy and the
maximum of the cumulative forward residual energies of `Θ` vanish, and the maximum of the
cumulative backward residual energies is the terminal martingale energy `∑_c E|M̂_{c,N}|²`. -/
def sec9_matched_M_only : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N) (C : Coeffs ν n m d)
      (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
      (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    Θπ.IsScheme → Θπ.Follows C T →
    (∀ c k, (Θπ.bwd c).M k =ᵐ[P] 0) →
    (∀ a, Θ.X a = (Θπ.fwd a).X) → (∀ c, Θ.Y c = (Θπ.bwd c).Y) →
    (∀ c, Θ.Z c = (Θπ.bwd c).Z) →
    ∑ a, ∫ ω, (Θ.X a 0 ω - (Θπ.fwd a).X 0 ω) ^ 2 ∂P = 0
      ∧ ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG C c ω) ^ 2 ∂P = 0
      ∧ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂P) = 0
      ∧ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ∫ ω, Θ.resY C T i c ω ^ 2 ∂P)
        = ∑ c, ∫ ω, Θ.M c (Fin.last N) ω ^ 2 ∂P

end APosteriori.PaperSpec
