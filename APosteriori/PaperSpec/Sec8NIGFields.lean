/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.Benchmark
import APosteriori.EnlGridDrivers

/-!
# §6.1.6 of the a-posteriori paper: the evaluated fields at the NIG profile

Statement and equation numbers refer to the a-posteriori paper at `8d96ee2b`. The NIG benchmark is
the linear benchmark (`benchCoeffs`) at `n = m = 1`, `G = 1`, over the marks
`E = {1, …, J} × (ℝ ∖ {0})` with `ν = ∑_j δ_j ⊗ ν₀`, `J = 4`, each type carrying one copy of the
NIG Lévy measure `ν₀`, and the jump floor `h₀ χ_NIG` with the typewise profile
`χ_NIG(j, e) = a_j e`, `(a_1, a_2, a_3, a_4) = (1, 0.7, 0.4, 0)/√1.65`. The types are indexed by
`Fin 4`, and `ν` is `Measure.count ⊗ ν₀` on `Fin 4 × ℝ`.

## Main definitions

* `APosteriori.PaperSpec.sec8_nig_fields` — `Yᵢ = Aᵢ Xᵢ + pᵢ` with the scalar Riccati recursion
  `A`, and the evaluated fields `hᵢ(j, e) = γᵢ a_j e`, `Uᵢ(j, e) = uᵢ a_j e`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori

universe u w

/-- §6.1.6, the evaluated fields at the NIG profile ("The affine decoupling and pointwise
Kunita–Watanabe calculation of Section 6.1.5 therefore apply with the typewise profile
`χ_NIG(j, e) = a_j e`, `(a_1, a_2, a_3, a_4) = (1, 0.7, 0.4, 0)/√1.65`. The evaluated fields then
have the form `h_i(j, e) = γ_i a_j e` and `U_i(j, e) = u_i a_j e` for deterministic scalar
coefficients `γ_i, u_i`"). For a σ-finite measure `ν₀` on `ℝ` (the NIG measure among them), the
marks `Fin 4 × ℝ` with `ν = count ⊗ ν₀` and the linear benchmark at `n = m = 1`, `G = 1`,
`β₁, β₂ ≥ 0`, any `ā, c̄, Ḡ` and `σ₀`, on the uniform grid `τ = T / N`, with a jump floor
`h₀ ∈ L²(ν)` equal to `h χ_NIG` `ν`-almost everywhere: let `A_N = 1`,
`Aᵢ = (A_{i+1} + τ β₂) / (1 + τ β₁ A_{i+1})`. Then every exact discrete solution has
`Yᵢ = Aᵢ Xᵢ + pᵢ` almost surely for some `pᵢ ∈ ℝ` at every node, and, almost surely, for
`ν`-almost every `(j, e)`, the jump coefficient `hᵢ = h₀ − β₁ Uᵢ` read along the solution and the
jump integrand are `hᵢ(j, e) = γᵢ a_j e` and `Uᵢ(j, e) = uᵢ a_j e`, with
`γᵢ = h / (1 + β₁ A_{i+1})` and `uᵢ = A_{i+1} h / (1 + β₁ A_{i+1})`. -/
def sec8_nig_fields : Prop :=
  let a : Fin 4 → ℝ := fun j => (![1, 0.7, 0.4, 0] : Fin 4 → ℝ) j / Real.sqrt 1.65
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (ν₀ : Measure ℝ)
    [SigmaFinite ν₀] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, 0, w} P d
      ((Measure.count : Measure (Fin 4)).prod ν₀)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (abar cbar Gbar β₁ β₂ h : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d))
    (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ((Measure.count : Measure (Fin 4)).prod ν₀))
    (A : Fin (N + 1) → ℝ) (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
    0 ≤ β₁ → 0 ≤ β₂ → A (Fin.last N) = 1 →
    (∀ i : Fin N, A i.castSucc = (A i.succ + T / N * β₂) / (1 + T / N * β₁ * A i.succ)) →
    (∀ᵐ p ∂(Measure.count : Measure (Fin 4)).prod ν₀, h₀ p 0 = h * (a p.1 * p.2)) →
    Θ.IsScheme →
    Θ.Follows (benchCoeffs ((Measure.count : Measure (Fin 4)).prod ν₀)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    (∀ k : Fin (N + 1), ∃ p : ℝ, (Θ.bwd 0).Y k =ᵐ[P] fun ω => A k * (Θ.fwd 0).X k ω + p)
    ∧ ∀ i : Fin N, ∀ᵐ ω ∂P, ∀ᵐ p ∂(Measure.count : Measure (Fin 4)).prod ν₀,
      ((Θ.fwd 0).s i ω).snd p = h / (1 + β₁ * A i.succ) * (a p.1 * p.2)
      ∧ ((Θ.bwd 0).Z i ω).snd p = A i.succ * h / (1 + β₁ * A i.succ) * (a p.1 * p.2)

end APosteriori.PaperSpec
