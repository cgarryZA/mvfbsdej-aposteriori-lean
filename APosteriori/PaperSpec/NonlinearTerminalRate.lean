/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NonlinearTerminal
import APosteriori.PaperSpec.Setting
import APosteriori.Reg

/-!
# A first-order rate with a nonlinear terminal condition

This statement is not in the manuscript at `4fe69c21`. It bounds the jump part of `Reg(τ)` for the
scalar system with `b = −κ y`, `σ = σ₀ − κ z`, `h = h₀ − κ u`, `f = κ⁻¹ x` and a nondecreasing
Lipschitz terminal map `g`.

## Main definitions

* `APosteriori.PaperSpec.nonlinear_terminal_jump_rate` — the bound `‖h₀‖² τ / (4 κ²)`.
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
satisfies `∑_i 𝔼 ∫_{t_i}^{t_{i+1}} ‖U_t − Ǔ_i‖²_{L²(ν)} dt ≤ ‖h₀‖² τ / (4 κ²)` on every uniform
grid, with `Ǔ_i` the conditional cell average and `τ = T / N`. -/
def nonlinear_terminal_jump_rate : Prop :=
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
    ∀ N : ℕ, cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (uFib ν U)
      ≤ ENNReal.ofReal (‖h₀‖ ^ 2 * (T / N) / (4 * κ ^ 2))

end APosteriori.PaperSpec
