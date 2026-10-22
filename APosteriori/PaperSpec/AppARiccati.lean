/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppA
import APosteriori.PaperSpec.Sec4

/-!
# Appendix A.3 of the a-posteriori paper: the Riccati recursions

Statement and equation numbers refer to the a-posteriori paper at `7bff188a`. The matrix norm is the
Euclidean operator norm (`GX`), for every rank case of `G`.

## Main definitions

* `APosteriori.PaperSpec.app_wp_scalar_map` — the monotonicity threshold and the invariant
  interval of the scalar Riccati map.
* `APosteriori.PaperSpec.app_wp_scalar_riccati` — the scalar recursion in each singular
  direction.
* `APosteriori.PaperSpec.app_wp_matrix_riccati` — the matrix recursion and its bound `K_P`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- The scalar recurrence in each singular direction is nonnegative, vanishes on zero
singular values, and has the printed mesh-uniform bound. -/
def app_wp_scalar_riccati : Prop :=
  ∀ β₁ β₂ σ T : ℝ, 0 ≤ β₁ → 0 ≤ β₂ → 0 ≤ σ → 0 < T →
    ∀ (N : ℕ) [NeZero N] (r : Fin (N+1) → ℝ),
    r (Fin.last N) = σ →
    (∀ i : Fin N, r i.castSucc = (r i.succ + β₂*(T/N)*σ) / (1+β₁*(T/N)*σ*r i.succ)) →
    (∀ k, 0 ≤ r k) ∧ (∀ i : Fin N, 1 ≤ 1+β₁*(T/N)*σ*r i.succ) ∧
    (σ = 0 → ∀ k, r k = 0) ∧
    ((T/N)*σ*Real.sqrt (β₁*β₂) ≤ 1 → ∀ k,
      r k ≤ if 0 < β₁ then max σ (Real.sqrt (β₂/β₁)) else (1+β₂*T)*σ)

/-- Exact monotonicity threshold and invariant interval of the scalar Riccati map. -/
def app_wp_scalar_map : Prop :=
  ∀ β₁ β₂ σ τ : ℝ, 0 ≤ β₁ → 0 ≤ β₂ → 0 ≤ σ → 0 < τ →
    (MonotoneOn (fun x : ℝ => (x+β₂*τ*σ)/(1+β₁*τ*σ*x)) (Set.Ici 0) ↔
      β₁*β₂*τ^2*σ^2 ≤ 1) ∧
    ∀ K : ℝ, 0 ≤ K → β₁*β₂*τ^2*σ^2 ≤ 1 → β₂ ≤ β₁*K^2 →
      Set.MapsTo (fun x : ℝ => (x+β₂*τ*σ)/(1+β₁*τ*σ*x)) (Set.Icc 0 K) (Set.Icc 0 K)

/-- The inverted block is positive definite on every mesh. The K_P bound needs exactly
the printed mesh condition; no matrix-norm bound is supplied as a premise. -/
def app_wp_matrix_riccati : Prop :=
  ∀ (n m : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ T : ℝ),
    0 ≤ β₁ → 0 ≤ β₂ → 0 < T → ∀ (N : ℕ) [NeZero N],
    ∃ Pr : Fin (N+1) → Matrix (Fin m) (Fin n) ℝ,
      Pr (Fin.last N) = G ∧
      (∀ i : Fin N, Pr i.castSucc = (1+(β₁*(T/N)) • (Pr i.succ * Gᵀ))⁻¹ *
        (Pr i.succ + (β₂*(T/N)) • G)) ∧
      (∀ i : Fin N, (Pr i.succ * Gᵀ).PosSemidef ∧
        (1+(β₁*(T/N)) • (Pr i.succ * Gᵀ)).PosDef ∧
        (∀ x ∈ spectrum ℝ (1+(β₁*(T/N)) • (Pr i.succ * Gᵀ)), 1 ≤ x)) ∧
      ((T/N)*‖GX G‖*Real.sqrt (β₁*β₂) ≤ 1 → ∀ k,
        ‖GX (Pr k)‖ ≤ if 0 < β₁ then max ‖GX G‖ (Real.sqrt (β₂/β₁)) else (1+β₂*T)*‖GX G‖)

end APosteriori.PaperSpec
