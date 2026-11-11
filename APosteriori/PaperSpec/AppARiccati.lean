/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppA
import APosteriori.PaperSpec.Sec4

/-!
# Appendix A.3 of the a-posteriori paper: the Riccati recursions

Statement and equation numbers refer to the a-posteriori paper at `aef0a71f`. The matrix norm is the
Euclidean operator norm (`GX`), for every rank case of `G`.

## Main definitions

* `APosteriori.PaperSpec.app_wp_scalar_riccati` — the scalar recursion in each singular
  direction and its bound `(1 + β₂(T − tᵢ))σ`.
* `APosteriori.PaperSpec.app_wp_matrix_riccati` — the matrix recursion and its bound
  `(1 + β₂T)‖G‖`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Appendix A.3(ii), the scalar recursion `d_N = σ`, `dᵢ = (d_{i+1} + β₂τσ)/(1 + β₁τσ d_{i+1})`
in a singular direction `σ > 0` on the grid `τ = T / N`: it is nonnegative, its denominators are
at least one, `dᵢ ≤ d_{i+1} + β₂τσ`, and `dᵢ ≤ (1 + β₂(T − tᵢ))σ` with `tᵢ = iτ`, for every mesh. -/
def app_wp_scalar_riccati : Prop :=
  ∀ β₁ β₂ σ T : ℝ, 0 ≤ β₁ → 0 ≤ β₂ → 0 < σ → 0 < T →
    ∀ (N : ℕ) [NeZero N] (r : Fin (N+1) → ℝ),
    r (Fin.last N) = σ →
    (∀ i : Fin N, r i.castSucc = (r i.succ + β₂*(T/N)*σ) / (1+β₁*(T/N)*σ*r i.succ)) →
    (∀ k, 0 ≤ r k) ∧ (∀ i : Fin N, 1 ≤ 1+β₁*(T/N)*σ*r i.succ) ∧
    (∀ i : Fin N, r i.castSucc ≤ r i.succ + β₂*(T/N)*σ) ∧
    (∀ k : Fin (N+1), r k ≤ (1+β₂*(T - (k : ℕ)*(T/N)))*σ)

/-- Appendix A.3(ii), the matrix Riccati recursion: on every grid `τ = T / N` there are matrices
`P_N = G`, `Pᵢ = (I + β₁τP_{i+1}Gᵀ)⁻¹(P_{i+1} + β₂τG)` with `P_{i+1}Gᵀ` positive semidefinite and
the inverted block positive definite with spectrum in `[1, ∞)`, and `maxᵢ ‖Pᵢ‖ ≤ (1 + β₂T)‖G‖`. -/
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
      (∀ k, ‖GX (Pr k)‖ ≤ (1+β₂*T)*‖GX G‖)

end APosteriori.PaperSpec
