/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecBare
import Dissertation.Aposteriori.Benchmark
import Dissertation.Aposteriori.EnlGridDrivers

/-!
# §9.1.2 of the a-posteriori paper: kernel perturbations in the rank-deficient cases

Statement and equation numbers refer to the a-posteriori paper at `9d76681b`. The setting is the
linear benchmark of §8.1.1 with a coupling `G ∈ ℝ^{m×n}` (`benchCoeffs`):
`b = ā G⁺G 𝔼X − β₁ Gᵀ Y`, `σ = σ₀ − β₁ G_Zᵀ Z`, `h = h₀ − β₁ G_Uᵀ U`, `f = β₂ G X + c̄ G 𝔼X`,
`g = G X + Ḡ G 𝔼X`, on the grid drivers of the enlarged filtration, with the estimator `Eπ` of
Definition 3.9 (coefficients read along the candidate and its own laws) and the true error `Dπ`
of Definition 3.10.

## Main definitions

* `Dissertation.PaperSpec.B.sec9_rank_kernel_state` — a state perturbation in `ker G` leaves
  `b`, `f` and `g` unchanged, and `Eπ = E|δX₀|² + maxᵢ E|δX_{i+1} − δX₀|²`.
* `Dissertation.PaperSpec.B.sec9_rank_kernel_value` — the analogue for a value perturbation in
  `ker Gᵀ`: `Eπ = E|δY_N|² + maxᵢ E|δY_{i+1} − δY₀|²`.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Dissertation.PaperSpec.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori

universe u v w

/-- §9.1.2, a state perturbation in `ker G`. For the linear benchmark of §8.1.1 with a coupling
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

/-- §9.1.2, a value perturbation in `ker Gᵀ` ("when `m > n`, the analogous comparison is between
value directions in `ker(G*)` and `ran(G)`"). In the setting of `sec9_rank_kernel_state`, let the
candidate `Θ` have the forward states, the integrands and the martingale of `Θπ` and backward
states `Ŷₖ = Yₖ + δYₖ` with `Gᵀ δYₖ = 0` almost surely at every node. Then the drift, the driver
and the terminal value read along `Θ` are those read along `Θπ` almost surely, and

`Eπ = E|δY_N|² + max_{0 ≤ i ≤ N−1} E|δY_{i+1} − δY₀|²`,   `Dπ = max_{0 ≤ k ≤ N} E|δYₖ|²`.

The case of the paper is `m > n`, where `ker Gᵀ` is nontrivial. -/
def sec9_rank_kernel_value : Prop :=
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
    (∀ k, ∀ᵐ ω ∂P, Gᵀ *ᵥ (fun c => Θ.Y c k ω - (Θπ.bwd c).Y k ω) = 0) →
    (∀ a k, Θ.X a k =ᵐ[P] (Θπ.fwd a).X k) → (∀ c i, Θ.Z c i =ᵐ[P] (Θπ.bwd c).Z i) →
    (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k) →
    (∀ i a, Θ.toTuple.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a
        =ᵐ[P] Θπ.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a)
      ∧ (∀ i c, Θ.toTuple.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c
        =ᵐ[P] Θπ.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c)
      ∧ (∀ c, Θ.toTuple.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c
        =ᵐ[P] Θπ.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c)
      ∧ Θ.Epi (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T ξ₀
        = ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - (Θπ.bwd c).Y (Fin.last N) ω) ^ 2 ∂P
          + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N => ∑ c, ∫ ω,
              ((Θ.Y c i.succ ω - (Θπ.bwd c).Y i.succ ω) - (Θ.Y c 0 ω - (Θπ.bwd c).Y 0 ω)) ^ 2 ∂P)
      ∧ Θ.Dpi Θπ.cand = Finset.univ.sup' Finset.univ_nonempty
          (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - (Θπ.bwd c).Y k ω) ^ 2 ∂P)

end Dissertation.PaperSpec.B
