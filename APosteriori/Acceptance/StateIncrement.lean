/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.StateIncrement
import APosteriori.StateIncrement
import APosteriori.TimeModulusExamples
import APosteriori.ZeroDiffusionInstance

/-!
# First-order state part of the path-regularity modulus: proof

## Main statements

* `APosteriori.Acceptance.finact_state_increment` — the state part of `Reg(τ)` is at most `C τ`.
* `APosteriori.Acceptance.finact_state_increment_hypotheses` — an instance with a finite mark
  measure and nonlinear jump feedback satisfies the hypotheses and has a solution.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.PaperSpec APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
  APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.Law

universe u v w

/-- The state part of the path-regularity modulus is at most a constant times the mesh. -/
theorem finact_state_increment : APosteriori.PaperSpec.finact_state_increment.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm hd T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
    hreg X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  obtain ⟨K, hK, hle⟩ := h.exists_regState_le hn hm hd hT hJ h22.origin h23 hG h25 hreg
  refine ⟨K.toReal, ENNReal.toReal_nonneg, fun N hN => (hle N hN).trans_eq ?_⟩
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK]

/-- **The hypotheses are satisfiable.** At `n = m = d = 1`, `G = 1`, `T = 1`, `ν` the Dirac mass at
`0` and `H₀ = 1`, the coefficients `b = −y`, `σ = 0`, `h = H₀ − u − tanh(⟨u, H₀⟩) H₀`, `f = x`
and `g(x) = x + (sin x)/2` satisfy the hypotheses with `α = 1/2`, `β₁ = 0` and `β₂ = 1`, and the
system has a solution in `𝒮` over some probability space. -/
theorem finact_state_increment_hypotheses :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ CoeffTimeRegular 1 (zeroDiffCoeffs 1 unitFloor)
      ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
        (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
        (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
        (U : Fin 1 → ℝ → Ω → ℝ → ℝ),
        JointBorel 1 (zeroDiffCoeffs 1 unitFloor)
          ∧ Assumption22 (enlJoint ⊥ D bot_le) P 1 (zeroDiffCoeffs 1 unitFloor) (fun _ => 0)
          ∧ Assumption23 (enlJoint ⊥ D bot_le) P 1 (2 + ‖unitFloor‖ ^ 2)
            (zeroDiffCoeffs 1 unitFloor)
          ∧ Assumption25 (enlJoint ⊥ D bot_le) P 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) 0 1
            (zeroDiffCoeffs 1 unitFloor)
          ∧ PaperSpec.ContinuousSolution D bot_le hind₀ 1 (zeroDiffCoeffs 1 unitFloor)
            (fun _ => 0) X Y Z U := by
  refine ⟨by rw [Matrix.rank_one, Fintype.card_fin, min_self],
    coeffTimeRegular_of_timeIndependent fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  obtain ⟨Ω, i, P, iP, D, hind₀, X, Y, Z, U, γ, h⟩ := exists_zeroDiff_instance
  obtain ⟨hJ, h22, h23, h25⟩ := APosteriori.Spec.zeroDiff_assumptions (d := 1) (H₀ := unitFloor)
    (T := 1) (ℱ := enlJoint ⊥ D bot_le) (P := P) (ξ₀ := fun _ => 0) stronglyMeasurable_const
    (memLp_const 0)
  exact ⟨Ω, i, P, iP, D, hind₀, X, Y, Z, U, hJ, h22, h23, h25, γ, h⟩

end APosteriori.Acceptance
