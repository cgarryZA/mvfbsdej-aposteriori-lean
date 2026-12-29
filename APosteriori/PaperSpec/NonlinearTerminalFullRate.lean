/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NonlinearTerminal
import APosteriori.PaperSpec.Setting
import APosteriori.Reg

/-!
# First-order path regularity with a nonlinear terminal condition

This statement is not in the manuscript at `8d96ee2b`. It is the conclusion `Reg(τ) ≤ C τ` of
Proposition `B:prop:nlreg` (coefficients `b = b₁(t, x, y) + b₂(t, μ)`, `σ = σ₀ − κ_F Gᵀ z`,
`h = H₀ − κ_F Gᵀ u`, `f = f₁(t, x, y) + f₂(t, μ)`, `g = g₁(x) + g₂(ρ)`) for the scalar system
`n = m = 1`, `G = 1`, `κ_F = κ > 0`, `b₁ = −κ y`, `f₁ = κ⁻¹ x`, `g₁ = g` nondecreasing and
Lipschitz, `b₂ = f₂ = g₂ = 0`. The explicit constant printed for this system concerns only the jump
part of `Reg(τ)`: it is the bound `nonlinear_terminal_jump_rate`.

## Main definitions

* `APosteriori.PaperSpec.nonlinear_terminal_rate` — `Reg(τ) ≤ C τ` with `C` independent of the
  grid.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.Enlarged

universe u v w

/-- For `n = m = 1`, `G = 1`, `κ > 0`, the coefficients `b = −κ y`, `σ = σ₀ − κ z`,
`h(e) = h₀(e) − κ u(e)`, `f = κ⁻¹ x` and a nondecreasing Lipschitz terminal map `g`, every
solution in `𝒮` over any horizon `T > 0` and any σ-finite mark measure, including infinite activity,
has a constant `C < ∞` with `Reg(τ) ≤ C τ` on every uniform grid, `τ = T / N`. Here `Reg(τ)` is the
full modulus: the increments of `X` and `Y`, and the cell-projection errors of `Z` and `U`. -/
def nonlinear_terminal_rate : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ T : ℝ, 0 < T → ∀ κ : ℝ, 0 < κ →
    ∀ (g : ℝ → ℝ) (K : ℝ≥0), Monotone g → LipschitzWith K g →
    ∀ (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)),
    ∀ (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ)
      (Z : Fin 1 → ℝ → Ω → Fin d → ℝ) (U : Fin 1 → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℕ,
      reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U ≤ C * ENNReal.ofReal (T / N)

end APosteriori.PaperSpec
