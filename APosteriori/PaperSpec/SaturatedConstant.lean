/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.SaturatedFeedback
import APosteriori.PaperSpec.Sec6
import APosteriori.PaperSpec.Setting
import APosteriori.Reg

/-!
# The explicit constant for a diffusion that is nonlinear in `z`

This statement is not in the manuscript at `8d96ee2b`. It is the bound `Reg_Z(τ) ≤ 2 z_*² τ` with
`2 z_* + tanh z_* = 1` for the scalar system without jumps whose diffusion coefficient is
`σ = 1 − z − tanh z`, together with the assumptions of that system and the rate `Reg(τ) = O(τ)`.
Here `Reg_Z(τ) = ∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} |Z_s − Ž_i|² ds` is the `Z`-part of `Reg(τ)`, with
`Ž_i` the conditional cell average.

## Main definitions

* `APosteriori.PaperSpec.znl_constant` — the scalar system with the constant `2 z_*²`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
  APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.Law
  APosteriori.CoupledFBSDEJ

universe u v w

/-- The equation `2 z + tanh z = 1` has exactly one real solution `z_*`; it satisfies `z_* > 0` and
`2 z_*² < 0.228`. Let `n = m = d = 1`, `ν = 0`, `ξ₀ ∈ L²(ℱ₀)`, `T > 0`, and let `g` be nondecreasing
and `1`-Lipschitz. The system `dX = −Y dt + (1 − Z − tanh Z) dW`, `X₀ = ξ₀`, `dY = −X dt + Z dW`,
`Y_T = g(X_T)` satisfies joint Borel measurability, Assumptions 2.2–2.5 with `L = 2`, `G = 1`,
`α = 0`, `β₁ = β₂ = 1` and the time regularity with `ω ≡ 0`. For every solution in `𝒮`,
`Reg_Z(τ) ≤ 2 z_*² τ` on every uniform grid, `τ = T / N`, `N ≥ 1`, and there is `K < ∞`, independent
of the grid, with `Reg(τ) ≤ K τ`. The number `z_*` is fixed before the probability space, the noise,
`T`, `ξ₀` and `g`. -/
def znl_constant : Prop :=
  ∃ zs : ℝ, (∀ z : ℝ, 2 * z + Real.tanh z = 1 ↔ z = zs) ∧ 0 < zs ∧ 2 * zs ^ 2 < 0.228 ∧
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 (0 : Measure E)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ), 0 < T →
    ∀ g : ℝ → ℝ, Monotone g → LipschitzWith 1 g →
    ∀ ξ₀ : Ω → EuclideanSpace ℝ (Fin 1),
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ → MemLp ξ₀ 2 P →
    let C : Coeffs (0 : Measure E) 1 1 1 := satFeedbackCoeffs 1 g 0
    (JointBorel T C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T 2 C
      ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1 C
      ∧ CoeffTimeRegular T C ∧ ∀ τ : ℝ, timeModulus T C τ = 0)
    ∧ ∀ (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ)
      (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ) (U : Fin 1 → ℝ → Ω → E → ℝ),
      ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
      (∀ N : ℕ, 0 < N → cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (zMat Z)
        ≤ ENNReal.ofReal (2 * zs ^ 2 * (T / N)))
      ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 0 < N →
        reg (enlJoint 𝒢₀ D h𝒢₀) P (0 : Measure E) T N X Y Z U ≤ ENNReal.ofReal (K * (T / N))

end APosteriori.PaperSpec
