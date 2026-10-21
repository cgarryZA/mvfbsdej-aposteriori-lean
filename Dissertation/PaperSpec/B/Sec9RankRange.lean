/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecBare
import Dissertation.Aposteriori.Benchmark
import Dissertation.Aposteriori.EnlGridDrivers

/-!
# §9.1.2 of the a-posteriori paper: range perturbations in the rank-deficient cases

Statement and equation numbers refer to the a-posteriori paper at `9d76681b`. The setting is that
of `Dissertation.PaperSpec.B.sec9_rank_kernel_state`: the linear benchmark of §8.1.1 with a
coupling `G ∈ ℝ^{m×n}` (`benchCoeffs`),
`b = ā G⁺G 𝔼X − β₁ Gᵀ Y`, `σ = σ₀ − β₁ G_Zᵀ Z`, `h = h₀ − β₁ G_Uᵀ U`, `f = β₂ G X + c̄ G 𝔼X`,
`g = G X + Ḡ G 𝔼X`, on the grid drivers of the enlarged filtration, with the coefficients read
along a candidate at its own laws (Definition 3.9).

## Main definitions

* `Dissertation.PaperSpec.B.sec9_rank_range_state` — along a state perturbation in `ran Gᵀ` the
  drift, the driver and the terminal value change by `ā 𝔼δXᵢ`, `β₂ G δXᵢ + c̄ G 𝔼δXᵢ` and
  `G δX_N + Ḡ G 𝔼δX_N`, and `G` vanishes on no nonzero vector of `ran Gᵀ`.
* `Dissertation.PaperSpec.B.sec9_rank_range_state_respond` — when `m < n` and `ā`, `β₂`,
  `β₂ + c̄`, `1 + Ḡ` are nonzero, every state perturbation in `ran Gᵀ` changes the drift, the driver
  and the terminal value at every node at which it is not almost surely zero.
* `Dissertation.PaperSpec.B.sec9_rank_range_state_respond_det` — every deterministic state
  perturbation in `ran Gᵀ` changes the drift and the driver at every node `i < N` at which it is
  nonzero, and the terminal value when it is nonzero at `N`, for `ā ≠ 0`, `β₂ + c̄ ≠ 0` and
  `1 + Ḡ ≠ 0`.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Dissertation.PaperSpec.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori

universe u v w

/-- §9.1.2, a state perturbation in `ran Gᵀ` ("whereas all three coefficients respond along
`ran(G*)`"). For the linear benchmark of §8.1.1 with a coupling `G ∈ ℝ^{m×n}`, let `Θπ` be an
exact discrete solution on the uniform grid `τ = T / N` with initial datum `ξ₀`, and let the
candidate `Θ` have the backward states, the integrands and the martingale of `Θπ` and states
`X̂ₖ = Xₖ + δXₖ` with `δXₖ ∈ ran Gᵀ` almost surely at every node. Then, almost surely and on every
coordinate, the drift, the driver and the terminal value read along `Θ` are those read along `Θπ`
plus

`ā 𝔼[δXᵢ]`,   `β₂ G δXᵢ + c̄ G 𝔼[δXᵢ]`,   `G δX_N + Ḡ G 𝔼[δX_N]`,

and `G v ≠ 0` for every nonzero `v ∈ ran Gᵀ`. The case of the paper is `m < n`, where
`ran Gᵀ = (ker G)^⊥` is a proper subspace. -/
def sec9_rank_range_state : Prop :=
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
    (∀ k, ∀ᵐ ω ∂P, ∃ y : Fin m → ℝ, (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = Gᵀ *ᵥ y) →
    (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k) → (∀ c i, Θ.Z c i =ᵐ[P] (Θπ.bwd c).Z i) →
    (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k) →
    (∀ i a, Θ.toTuple.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a
        =ᵐ[P] fun ω => Θπ.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω
          + abar * ∫ ω', (Θ.X a i.castSucc ω' - (Θπ.fwd a).X i.castSucc ω') ∂P)
      ∧ (∀ i c, Θ.toTuple.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c
        =ᵐ[P] fun ω => Θπ.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c ω
          + β₂ * (G *ᵥ fun a => Θ.X a i.castSucc ω - (Θπ.fwd a).X i.castSucc ω) c
          + cbar * (G *ᵥ fun a =>
              ∫ ω', (Θ.X a i.castSucc ω' - (Θπ.fwd a).X i.castSucc ω') ∂P) c)
      ∧ (∀ c, Θ.toTuple.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c
        =ᵐ[P] fun ω => Θπ.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c ω
          + (G *ᵥ fun a => Θ.X a (Fin.last N) ω - (Θπ.fwd a).X (Fin.last N) ω) c
          + Gbar * (G *ᵥ fun a =>
              ∫ ω', (Θ.X a (Fin.last N) ω' - (Θπ.fwd a).X (Fin.last N) ω') ∂P) c)
      ∧ ∀ y : Fin m → ℝ, G *ᵥ (Gᵀ *ᵥ y) = 0 → Gᵀ *ᵥ y = 0

/-- §9.1.2, "whereas all three coefficients respond along `ran(G*)`", read as: every state
perturbation along `ran Gᵀ` changes the drift, the driver and the terminal value. In the setting
of `sec9_rank_range_state`, let `m < n`, `ā ≠ 0`, `β₂ ≠ 0`, `β₂ + c̄ ≠ 0`, `1 + Ḡ ≠ 0`, and let
the candidate `Θ` have the backward states, the integrands and the martingale of `Θπ` and states
`X̂ₖ = Xₖ + δXₖ` with `δXₖ ∈ ran Gᵀ` almost surely at every node. Then at every node `i < N` at
which `δXᵢ` is not almost surely zero, the drift read along `Θ` is not almost surely the drift
read along `Θπ` on every coordinate, and neither is the driver; and the terminal value read along
`Θ` is not almost surely the one read along `Θπ` on every coordinate when `δX_N` is not almost
surely zero. -/
def sec9_rank_range_state_respond : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (ξ₀ : Fin n → Ω → ℝ) (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
    (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    m < n → abar ≠ 0 → β₂ ≠ 0 → β₂ + cbar ≠ 0 → 1 + Gbar ≠ 0 →
    Θπ.IsScheme → Θπ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
    (∀ k, ∀ᵐ ω ∂P, ∃ y : Fin m → ℝ, (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = Gᵀ *ᵥ y) →
    (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k) → (∀ c i, Θ.Z c i =ᵐ[P] (Θπ.bwd c).Z i) →
    (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k) →
    (∀ i : Fin N,
        (¬ ∀ᵐ ω ∂P, (fun a => Θ.X a i.castSucc ω - (Θπ.fwd a).X i.castSucc ω) = 0) →
        (¬ ∀ a, Θ.toTuple.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a
            =ᵐ[P] Θπ.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a)
          ∧ ¬ ∀ c, Θ.toTuple.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c
            =ᵐ[P] Θπ.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c)
      ∧ ((¬ ∀ᵐ ω ∂P, (fun a => Θ.X a (Fin.last N) ω - (Θπ.fwd a).X (Fin.last N) ω) = 0) →
        ¬ ∀ c, Θ.toTuple.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c
          =ᵐ[P] Θπ.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c)

/-- §9.1.2, "whereas all three coefficients respond along `ran(G*)`", for deterministic
perturbations. In the setting of `sec9_rank_range_state`, let `ā ≠ 0`, `β₂ + c̄ ≠ 0`,
`1 + Ḡ ≠ 0`, let `δ₀, …, δ_N ∈ ran Gᵀ` be deterministic, and let the candidate `Θ` have the
backward states, the integrands and the martingale of `Θπ` and states `X̂ₖ = Xₖ + δₖ` almost
surely at every node. Then at every node `i < N` with `δᵢ ≠ 0` the drift read along `Θ` is not
almost surely the drift read along `Θπ` on every coordinate, and neither is the driver; and the
terminal value read along `Θ` is not almost surely the one read along `Θπ` on every coordinate when
`δ_N ≠ 0`. The case of the paper is `m < n`. -/
def sec9_rank_range_state_respond_det : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (ξ₀ : Fin n → Ω → ℝ) (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
    (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
    (δ : Fin (N + 1) → Fin n → ℝ),
    abar ≠ 0 → β₂ + cbar ≠ 0 → 1 + Gbar ≠ 0 →
    Θπ.IsScheme → Θπ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
    (∀ k, ∃ y : Fin m → ℝ, δ k = Gᵀ *ᵥ y) →
    (∀ k, ∀ᵐ ω ∂P, (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = δ k) →
    (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k) → (∀ c i, Θ.Z c i =ᵐ[P] (Θπ.bwd c).Z i) →
    (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k) →
    (∀ i : Fin N, δ i.castSucc ≠ 0 →
        (¬ ∀ a, Θ.toTuple.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a
            =ᵐ[P] Θπ.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a)
          ∧ ¬ ∀ c, Θ.toTuple.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c
            =ᵐ[P] Θπ.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c)
      ∧ (δ (Fin.last N) ≠ 0 →
        ¬ ∀ c, Θ.toTuple.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c
          =ᵐ[P] Θπ.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c)

end Dissertation.PaperSpec.B
