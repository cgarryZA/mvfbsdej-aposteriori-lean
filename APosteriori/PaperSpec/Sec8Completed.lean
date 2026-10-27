/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.IntegrandEffectivitySpan

/-!
# Section 6 of the a-posteriori paper: Remark 6.1 for covariance-completed increments

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`. The
covariance-completed increments of §6.1.5 are defined for the integrands whose jump part lies in
the feature span `V_J ⊆ L²(ν)`; the increment isometries on `V_J` are conditional centring,
orthogonality to the Brownian increment and the compensated-Poisson isometry for the full Lévy
measure (`sec8_infmark_completion` gives them under the independence stated there). For a
subspace `V ⊆ L²(ν)`, carrying the norm of `L²(ν)`, grid drivers with these properties on `V` are
an `HGridDrivers` family on `ℝ ⊕₂ V`: at each node a continuous linear increment map on the
square-integrable node-measurable `ℝ ⊕₂ V`-valued integrands, orthogonal to the square-integrable
node-measurable variables (conditional centring), with values measurable at the next node, and
isometric up to `τ` for the product norm `|z|² + ‖u‖²_{L²(ν)}`; by polarisation the isometry
makes the Brownian part `I(z, 0)` and the jump part `I(0, u)` orthogonal. The scalar linear
benchmark of §6.1.1 on these integrands is `HVecTuple.FollowsScalarBench`, the estimator of
Definition 3.7 for it is `HVecCand.scalarBenchEpi`, and the true error of (1.2) is
`HVecCand.Dpi`; on the integrands `ℝ ⊕₂ L²(ν)` of a Lévy driver the first two are
`HVecTuple.Follows` and `HVecCand.Epi` for `benchCoeffs` (`HVecTuple.follows_benchCoeffs_one_iff`,
`HVecCand.Epi_benchCoeffs_one`).

## Main definitions

* `APosteriori.PaperSpec.rem_exact_effectivity_completed` — Remark 6.1, `Dπ = A` and
  `Eπ = (1 + β₁²) A`, for increments with the increment isometries on a subspace `V ⊆ L²(ν)`
  only, the jump profile and every jump integrand lying in `V`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori

universe u v

/-- Remark 6.1 for covariance-completed increments ("For covariance-completed increments it
applies within the feature span on which the increment isometries hold"). Let `V ⊆ L²(ν)` be a
subspace with the norm of `L²(ν)`, at the covariance-completed increments of §6.1.5 the feature
span `V_J`, and let grid drivers of step `τ` have increments defined only for the
square-integrable node-measurable integrands with values in `ℝ ⊕₂ V`, centred given the node and
isometric up to `τ` on these (an `HGridDrivers` family on `ℝ ⊕₂ V`). On the scalar
specialisation `m = n = d = 1`, `G = 1`, of the linear benchmark of §6.1.1 with a jump profile
`h₀ ∈ V`, let `Θπ` solve the scheme with the benchmark coefficients read along it
(`b = ā 𝔼X − β₁ Y`, `(σ, h) = (σ₀ − β₁ Z, h₀ − β₁ U)`, `f = β₂ X + c̄ 𝔼X`, `g = X + Ḡ 𝔼X`) and
start from `ξ₀`, and let the candidate `Θ` have the states and the martingale of `Θπ`, its
integrands `(Ẑᵢ, Ûᵢ)` being any square-integrable node-adapted integrands in `ℝ ⊕₂ V`. Then,
with `A = ∑ᵢ τ 𝔼(|Ẑᵢ − Zᵢ|² + ‖Ûᵢ − Uᵢ‖²_{L²(ν)})`, the true error of (1.2) is `Dπ = A` and the
estimator of Definition 3.7, with the benchmark read along the candidate and its own law, is
`Eπ = (1 + β₁²) A`. -/
def rem_exact_effectivity_completed : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Type v} [MeasurableSpace E] (ν : Measure E) (V : Submodule ℝ (Lp ℝ 2 ν)) (N : ℕ)
    [NeZero N] (D : HGridDrivers P N (WithLp 2 (EuclideanSpace ℝ (Fin 1) × V)))
    (abar cbar Gbar β₁ β₂ : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1)) (h₀ : V) (ξ₀ : Ω → ℝ)
    (Θπ : HVecTuple D 1 1) (Θ : HVecCand D 1 1),
    Θπ.IsScheme → Θπ.FollowsScalarBench abar cbar Gbar β₁ β₂ σ₀ h₀ →
    (Θπ.fwd 0).X 0 =ᵐ[P] ξ₀ →
    (∀ k, Θ.X 0 k =ᵐ[P] (Θπ.fwd 0).X k) → (∀ k, Θ.Y 0 k =ᵐ[P] (Θπ.bwd 0).Y k) →
    (∀ k, Θ.M 0 k =ᵐ[P] (Θπ.bwd 0).M k) →
    Θ.Dpi Θπ.cand = ∑ i, D.τ * ∫ ω, ‖Θ.Z 0 i ω - (Θπ.bwd 0).Z i ω‖ ^ 2 ∂P
      ∧ Θ.scalarBenchEpi abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀
        = (1 + β₁ ^ 2) * ∑ i, D.τ * ∫ ω, ‖Θ.Z 0 i ω - (Θπ.bwd 0).Z i ω‖ ^ 2 ∂P

end APosteriori.PaperSpec
