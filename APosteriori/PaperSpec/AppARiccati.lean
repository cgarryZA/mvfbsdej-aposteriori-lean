/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppA
import APosteriori.PaperSpec.Sec4

/-!
# Appendix A.3 of the a-posteriori paper: the Riccati recursions

Statement and equation numbers refer to the a-posteriori paper at `3abc637a`. The matrix norm is the
Euclidean operator norm (`GX`), for every rank case of `G`.

## Main definitions

* `APosteriori.PaperSpec.app_wp_scalar_map_printed` — the monotonicity threshold and the
  invariance of `[0, K_P]` under the scalar Riccati map, as printed.
* `APosteriori.PaperSpec.app_wp_scalar_map` — the monotonicity threshold and the invariant
  intervals of the scalar Riccati map.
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

/-- Appendix A.3(ii), the scalar recursion `r_N = σ`, `rᵢ = (r_{i+1} + β₂τσ)/(1 + β₁τσ r_{i+1})`
in a singular direction `σ ≥ 0` on the grid `τ = T / N`: it is nonnegative, its denominators are at
least one, it vanishes when `σ = 0`, and under `τσ√(β₁β₂) ≤ 1` it is bounded by
`max{σ, √(β₂/β₁)}` when `β₁ > 0` and by `(1 + β₂T)σ` when `β₁ = 0`, which gives the bound `K_P`
since `σ ≤ ‖G‖`. -/
def app_wp_scalar_riccati : Prop :=
  ∀ β₁ β₂ σ T : ℝ, 0 ≤ β₁ → 0 ≤ β₂ → 0 ≤ σ → 0 < T →
    ∀ (N : ℕ) [NeZero N] (r : Fin (N+1) → ℝ),
    r (Fin.last N) = σ →
    (∀ i : Fin N, r i.castSucc = (r i.succ + β₂*(T/N)*σ) / (1+β₁*(T/N)*σ*r i.succ)) →
    (∀ k, 0 ≤ r k) ∧ (∀ i : Fin N, 1 ≤ 1+β₁*(T/N)*σ*r i.succ) ∧
    (σ = 0 → ∀ k, r k = 0) ∧
    ((T/N)*σ*Real.sqrt (β₁*β₂) ≤ 1 → ∀ k,
      r k ≤ if 0 < β₁ then max σ (Real.sqrt (β₂/β₁)) else (1+β₂*T)*σ)

/-- Appendix A.3(ii), the scalar map as printed ("The scalar iteration
`x ↦ (x + β₂τσ_k)/(1 + β₁τσ_k x)` is increasing on `[0, ∞)` precisely when `β₁β₂τ²σ_k² ≤ 1`. Under
that condition it also leaves `[0, K_P]` invariant"), with `K_P = max{‖G‖, √(β₂/β₁)}` when
`β₁ > 0` and `K_P = (1 + β₂T)‖G‖` when `β₁ = 0`, "increasing" read as monotone: for all
`β₁, β₂ ≥ 0`, every singular value `0 ≤ σ ≤ ‖G‖` and every grid `τ = T / N`, the map is monotone on
`[0, ∞)` exactly when `β₁β₂τ²σ² ≤ 1`, and under that condition and the mesh condition
`τ‖G‖√(β₁β₂) ≤ 1` it sends `[0, K_P]` into itself. -/
def app_wp_scalar_map_printed : Prop :=
  ∀ β₁ β₂ σ g T : ℝ, 0 ≤ β₁ → 0 ≤ β₂ → 0 ≤ σ → σ ≤ g → 0 < T → ∀ N : ℕ, 0 < N →
    (MonotoneOn (fun x : ℝ => (x + β₂ * (T / N) * σ) / (1 + β₁ * (T / N) * σ * x))
        (Set.Ici 0) ↔ β₁ * β₂ * (T / N) ^ 2 * σ ^ 2 ≤ 1) ∧
    ((T / N) * g * Real.sqrt (β₁ * β₂) ≤ 1 → β₁ * β₂ * (T / N) ^ 2 * σ ^ 2 ≤ 1 →
      Set.MapsTo (fun x : ℝ => (x + β₂ * (T / N) * σ) / (1 + β₁ * (T / N) * σ * x))
        (Set.Icc 0 (if 0 < β₁ then max g (Real.sqrt (β₂ / β₁)) else (1 + β₂ * T) * g))
        (Set.Icc 0 (if 0 < β₁ then max g (Real.sqrt (β₂ / β₁)) else (1 + β₂ * T) * g)))

/-- Appendix A.3(ii), the scalar map, corrected: the map `x ↦ (x + β₂τσ)/(1 + β₁τσx)` is monotone
on `[0, ∞)` exactly when `β₁β₂τ²σ² ≤ 1`, and under that condition it sends `[0, K]` into itself
for every `K ≥ 0` with `β₂ ≤ β₁K²`; for `β₁ > 0` these are the `K ≥ √(β₂/β₁)`, `K_P` among them,
while for `β₁ = 0 < β₂` there is none, the bound `K_P = (1 + β₂T)‖G‖` then holding by summation
(`APosteriori.PaperSpec.app_wp_scalar_riccati`). -/
def app_wp_scalar_map : Prop :=
  ∀ β₁ β₂ σ τ : ℝ, 0 ≤ β₁ → 0 ≤ β₂ → 0 ≤ σ → 0 < τ →
    (MonotoneOn (fun x : ℝ => (x+β₂*τ*σ)/(1+β₁*τ*σ*x)) (Set.Ici 0) ↔
      β₁*β₂*τ^2*σ^2 ≤ 1) ∧
    ∀ K : ℝ, 0 ≤ K → β₁*β₂*τ^2*σ^2 ≤ 1 → β₂ ≤ β₁*K^2 →
      Set.MapsTo (fun x : ℝ => (x+β₂*τ*σ)/(1+β₁*τ*σ*x)) (Set.Icc 0 K) (Set.Icc 0 K)

/-- Appendix A.3(ii), the matrix Riccati recursion: on every grid `τ = T / N` there are matrices
`P_N = G`, `Pᵢ = (I + β₁τP_{i+1}Gᵀ)⁻¹(P_{i+1} + β₂τG)` with `P_{i+1}Gᵀ` positive semidefinite and
the inverted block positive definite with spectrum in `[1, ∞)`, and under the mesh condition
`τ‖G‖√(β₁β₂) ≤ 1` every `‖P_k‖` is at most `K_P = max{‖G‖, √(β₂/β₁)}` (`β₁ > 0`) or
`(1 + β₂T)‖G‖` (`β₁ = 0`). -/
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
