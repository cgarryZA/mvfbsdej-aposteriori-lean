/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.Benchmark
import APosteriori.EnlGridDrivers

/-!
# §7.1.2 of the a-posteriori paper: state perturbations in the kernel of the coupling

Section and equation numbers refer to the a-posteriori paper at `aef0a71f`. The setting is the
linear benchmark of §6.1.1 with a coupling `G ∈ ℝ^{m×n}` (`benchCoeffs`, whose arguments `β₁`,
`β₂` are the feedback constants `κ_F`, `κ_B`):
`b = ā G⁺G 𝔼X − κ_F Gᵀ Y`, `σ = σ₀ − κ_F G_Zᵀ Z`, `h = h₀ − κ_F G_Uᵀ U`,
`f = κ_B G X + c̄ G 𝔼X`, `g = G X + ḡ G 𝔼X`, on the grid drivers of the enlarged filtration, with
the estimator `Eπ` of Definition 3.6 (coefficients read along the candidate and its own laws) and the true error `Dπ`
of (1.2).

## Main definitions

* `APosteriori.PaperSpec.sec9_rank_kernel_state` — a state perturbation in `ker G` leaves
  `b`, `f` and `g` unchanged, and `Eπ = E|δX₀|² + maxᵢ E|δX_{i+1} − δX₀|²`.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori

universe u v w

/-- §7.1.2, a state perturbation in `ker G` ("A perturbation in `ker G` leaves `b`, `f` and `g`
unchanged, so only the initial and cumulative forward residuals contribute:
`Eπ = E|δX₀|² + max_{0≤i<N} E|δX_{i+1} − δX₀|²`"). For the linear benchmark of §6.1.1 with a coupling
`G ∈ ℝ^{m×n}`, let `Θπ` be an exact discrete solution on the uniform grid `τ = T / N` with
initial datum `ξ₀`, and let the candidate `Θ` have the backward states, the integrands and the
martingale of `Θπ` and states `X̂ₖ = Xₖ + δXₖ` with `G δXₖ = 0` almost surely at every node. Then
the drift, the driver and the terminal value read along `Θ` are those read along `Θπ` almost
surely, and

`Eπ = E|δX₀|² + max_{0 ≤ i ≤ N−1} E|δX_{i+1} − δX₀|²`,   `Dπ = max_{0 ≤ k ≤ N} E|δXₖ|²`,

each `E|·|²` the sum over the coordinates. The case of the paper is `m < n`, where `ker G` is
nontrivial. -/
def sec9_rank_kernel_state : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (ξ₀ : Fin n → Ω → ℝ) (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
    (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    Θπ.IsScheme → Θπ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
    (∀ k, ∀ᵐ ω ∂P, G *ᵥ (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = 0) →
    (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k) → (∀ c i, Θ.Z c i =ᵐ[P] (Θπ.bwd c).Z i) →
    (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k) →
    (∀ i a, Θ.toTuple.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a
        =ᵐ[P] Θπ.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a)
      ∧ (∀ i c, Θ.toTuple.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c
        =ᵐ[P] Θπ.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c)
      ∧ (∀ c, Θ.toTuple.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c
        =ᵐ[P] Θπ.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c)
      ∧ Θ.Epi (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T ξ₀
        = ∑ a, ∫ ω, (Θ.X a 0 ω - (Θπ.fwd a).X 0 ω) ^ 2 ∂P
          + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N => ∑ a, ∫ ω,
              ((Θ.X a i.succ ω - (Θπ.fwd a).X i.succ ω) - (Θ.X a 0 ω - (Θπ.fwd a).X 0 ω)) ^ 2 ∂P)
      ∧ Θ.Dpi Θπ.cand = Finset.univ.sup' Finset.univ_nonempty
          (fun k => ∑ a, ∫ ω, (Θ.X a k ω - (Θπ.fwd a).X k ω) ^ 2 ∂P)

end APosteriori.PaperSpec
