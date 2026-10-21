/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.CutoffCompletion
import Dissertation.Aposteriori.HVecBare
import Dissertation.Aposteriori.Benchmark

/-!
# §8.1.5 of the a-posteriori paper: truncation-only scoring

Statement and equation numbers refer to the a-posteriori paper at `7bff188a`. The Lévy measure is
`ν(de) = Λ e⁻² de` on `(0, 1]` (`nuInf`), the integrands lie in the span `V_4` of the weighted
features `qⱼ(e) = e φⱼ(e)` (`weightedFeature`), and the small-jump channel `(0, η]` has the Gram
`Σ(η) = (∫_{(0,η]} qⱼ qₖ dν)ⱼₖ` (`markGram`). Discarding the marks `e ≤ η` leaves the marks
`e > η`, of measure `ν_η = ν|_{(η,∞)}`: the truncated increments are increments for the
integrands in `L²(ν_η)`. The grid drivers, the scalar linear benchmark, exact discrete solutions,
candidates, the estimator `Eπ` of Definition 3.9 and the true error `Dπ` of Definition 3.10 are
read as in `Dissertation.PaperSpec.B.rem_exact_effectivity_driver`.

## Main definitions

* `Dissertation.PaperSpec.B.sec8_infmark_truncated_scoring` — the matched and the truncated
  estimators of a mark-shape error and the inflation of the off-profile ratio.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Dissertation.PaperSpec.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori

universe u

/-- §8.1.5, truncation-only scoring ("Discarding the sub-`η` marks instead would mis-score
mark-shape errors, charging them at the truncated Gram `ΛI − Σ(η)` only, so that scoring the
full-measure `Dπ` against its `Eπ` inflates the off-profile ratio over matched scoring by exactly
`Λ / (Λ − Σ(η)₂₂)`"). Let `Λ > 0`, `0 ≤ η < 1` and `T ≥ 0`. On a probability space take grid
drivers with step `τ = T / N` and node σ-algebras inside a filtration `ℱ`, isometric up to `τ`
and orthogonal to the past (`HGridDrivers`): matched increments on `ℝ ⊕₂ L²(ν)` and truncated
increments on `ℝ ⊕₂ L²(ν_η)`. Over each, let `Θπ`, `Θπ_η` be exact discrete solutions of the
scalar linear benchmark over `ν` and over `ν_η`, with the same coefficients `ā, c̄, Ḡ, β₁, β₂,
σ₀` and initial datum `ξ₀`, and let the candidates `Θ`, `Θ_η` have their states and martingales
and the jump integrands `Uᵢ + aᵢ v`, for a mark shape `v = ∑ₖ wₖ qₖ ∈ V_4` (as an element of
`L²(ν)` and of `L²(ν_η)`) and coefficients `aᵢ`. With `S = ∑ᵢ τ E aᵢ²`: `Dπ = Λ |w|² S`, the
matched estimator is `(1 + β₁²) Λ |w|² S`, and the truncated estimator is
`(1 + β₁²) wᵀ (ΛI − Σ(η)) w S`; for the direction `v = qⱼ`, the ratio of `Dπ` to the truncated
estimator is `Λ / (Λ − Σ(η)ⱼⱼ)` times the ratio of `Dπ` to the matched estimator. -/
def sec8_infmark_truncated_scoring : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : MeasureTheory.Filtration ℝ mΩ) (Λ η T : ℝ) (N : ℕ) [NeZero N],
    0 < Λ → 0 ≤ η → η < 1 → 0 ≤ T →
    ∀ (D : HGridDrivers P N (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 (nuInf Λ))))
      (Dη : HGridDrivers P N
        (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 ((nuInf Λ).restrict (Set.Ioi η))))),
    D.τ = T / N → D.LeFiltration ℱ T → Dη.τ = T / N → Dη.LeFiltration ℱ T →
    ∀ (abar cbar Gbar β₁ β₂ : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
      (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 (nuInf Λ))
      (h₀η : Lp (EuclideanSpace ℝ (Fin 1)) 2 ((nuInf Λ).restrict (Set.Ioi η)))
      (ξ₀ : Fin 1 → Ω → ℝ) (w : Fin 4 → ℝ) (v : Lp ℝ 2 (nuInf Λ))
      (vη : Lp ℝ 2 ((nuInf Λ).restrict (Set.Ioi η))) (a : Fin N → Ω → ℝ)
      (Θπ : HVecTuple D 1 1) (Θ : HVecCand D 1 1) (Θπη : HVecTuple Dη 1 1)
      (Θη : HVecCand Dη 1 1),
    v =ᵐ[nuInf Λ] (fun e => ∑ k, w k * weightedFeature k e) →
    vη =ᵐ[(nuInf Λ).restrict (Set.Ioi η)] (fun e => ∑ k, w k * weightedFeature k e) →
    Θπ.IsScheme →
    Θπ.Follows
      (benchCoeffs (nuInf Λ) (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
    (∀ a k, Θ.X a k =ᵐ[P] (Θπ.fwd a).X k) → (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k) →
    (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k) →
    (∀ c i ω, Θ.Z c i ω
      = (Θπ.bwd c).Z i ω + WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), a i ω • v)) →
    Θπη.IsScheme →
    Θπη.Follows (benchCoeffs ((nuInf Λ).restrict (Set.Ioi η)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      abar cbar Gbar β₁ β₂ σ₀ h₀η) T →
    (∀ a, (Θπη.fwd a).X 0 =ᵐ[P] ξ₀ a) →
    (∀ a k, Θη.X a k =ᵐ[P] (Θπη.fwd a).X k) → (∀ c k, Θη.Y c k =ᵐ[P] (Θπη.bwd c).Y k) →
    (∀ c k, Θη.M c k =ᵐ[P] (Θπη.bwd c).M k) →
    (∀ c i ω, Θη.Z c i ω
      = (Θπη.bwd c).Z i ω + WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), a i ω • vη)) →
    let S := ∑ i, T / N * ∫ ω, a i ω ^ 2 ∂P
    let smallGram := markGram (nuInf Λ) (Set.Ioc 0 η) 4
    let Dpi := Θ.Dpi Θπ.cand
    let Ematched :=
      Θ.Epi (benchCoeffs (nuInf Λ) (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T ξ₀
    let Etrunc := Θη.Epi (benchCoeffs ((nuInf Λ).restrict (Set.Ioi η))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀η) T ξ₀
    Dpi = Λ * (w ⬝ᵥ w) * S
    ∧ Ematched = (1 + β₁ ^ 2) * (Λ * (w ⬝ᵥ w) * S)
    ∧ Etrunc = (1 + β₁ ^ 2) * (w ⬝ᵥ ((Λ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - smallGram) *ᵥ w) * S)
    ∧ ∀ j : Fin 4, w = Pi.single j 1 →
      Dpi / Etrunc = Λ / (Λ - smallGram j j) * (Dpi / Ematched)

end Dissertation.PaperSpec.B
