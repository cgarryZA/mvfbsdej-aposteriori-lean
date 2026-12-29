/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NonlinearTerminalInstance
import APosteriori.PaperSpec.RoughProfile
import APosteriori.RoughProfileReg

/-!
# A time-dependent jump profile without the first-order rate: proofs

## Main statements

* `APosteriori.Acceptance.rough_profile_assumptions` — the assumptions of the system.
* `APosteriori.Acceptance.rough_profile_modulus` — its coefficient time modulus.
* `APosteriori.Acceptance.rough_profile_solution` — its solution.
* `APosteriori.Acceptance.rough_profile_lower_bound` — `Reg(τ) ≥ ⅛ ‖H₀‖² T^{1/2} τ^{1/2}` at
  `τ = T 2^{−j}`.
* `APosteriori.Acceptance.rough_profile_hypotheses` — an instance with `d = 1`, an infinite mark
  measure and a nonzero profile has a solution.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.Enlarged

universe u v w

/-- The scalar linear system with the profile `a(t) H₀` satisfies the assumptions of the
convergence theory with `G = 1` and `α = β₁ = β₂ = 1`. -/
theorem rough_profile_assumptions :
    APosteriori.PaperSpec.rough_profile_assumptions.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ d P _ D h𝒢₀ T hT σ₀ H₀ ξ₀ hξm hξ
  obtain ⟨hJ, h22, h23, h25⟩ := Spec.rough_assumptions (T := T) (σ₀ := σ₀) (H₀ := H₀)
    (ℱ := enlJoint 𝒢₀ D h𝒢₀) (P := P) hξm hξ
  exact ⟨hJ, h22, ⟨1, h23⟩, by rw [Matrix.rank_one, Fintype.card_fin, min_self], h25,
    coeffTimeRegular_rough hT⟩

/-- The coefficient time modulus `ω(τ) = ‖H₀‖ sup_{|t − s| ≤ τ} |a(t) − a(s)|` is `O(τ^{1/4})`
and, for `H₀ ≠ 0`, not `O(τ^{1/2})`. -/
theorem rough_profile_modulus : APosteriori.PaperSpec.rough_profile_modulus.{v} := by
  intro E _ ν _ _ d T hT σ₀ H₀
  obtain ⟨K, -, hK⟩ := exists_timeModulus_rough_le (ν := ν) (σ₀ := σ₀) (H₀ := H₀) hT
  exact ⟨timeModulus_rough, ⟨K, fun τ _ => hK τ⟩, not_timeModulus_rough_le_sqrt hT⟩

/-- The system has a solution, and every solution is `Y = X`, `Z = ½ σ₀`, `U_t = ½ a(t) H₀`. -/
theorem rough_profile_solution :
    APosteriori.PaperSpec.rough_profile_solution.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ d P _ D h𝒢₀ hind₀ T hT σ₀ H₀ ξ₀
  refine ⟨fun hd hξm hξ => ?_, fun X Y Z U hsol => ?_⟩
  · obtain ⟨X, Y, Z, U, γ, h⟩ := Spec.exists_solutionSEnl_rough (σ₀ := σ₀) (H₀ := H₀) D h𝒢₀
      hind₀ hd hT hξm hξ
    exact ⟨X, Y, Z, U, γ, h⟩
  · obtain ⟨γ, h⟩ := hsol
    exact ⟨h.rough_state_eq (crossWitnessEnl D h𝒢₀ hind₀) hT,
      h.rough_integrands_eq (crossWitnessEnl D h𝒢₀ hind₀) hT⟩

/-- On the grid of step `τ = T 2^{−j}`, `Reg(τ) ≥ ⅛ ‖H₀‖² T^{1/2} τ^{1/2}`; hence `Reg(τ)` is not
`O(τ)`. -/
theorem rough_profile_lower_bound :
    APosteriori.PaperSpec.rough_profile_lower_bound.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ d P _ D h𝒢₀ hind₀ T hT σ₀ H₀ ξ₀ hH X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  refine ⟨fun j => (ENNReal.ofReal_le_ofReal (le_of_eq ?_)).trans
    (h.le_reg_rough (crossWitnessEnl D h𝒢₀ hind₀) hT j),
    h.not_reg_rough_le (crossWitnessEnl D h𝒢₀ hind₀) hT hH⟩
  push_cast
  ring

/-- **The hypotheses are satisfiable.** At `T = 1`, `d = 1`, `σ₀ = 1`, a mark measure of infinite
mass and a nonzero profile `H₀`, the system has a solution in `𝒮` over some probability space. -/
theorem rough_profile_hypotheses :
    nuInf 1 Set.univ = ⊤ ∧ h0Inf 1 (EuclideanSpace.single (0 : Fin 1) 1) ≠ 0
      ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P 1 (nuInf 1))
        (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
        (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
        (U : Fin 1 → ℝ → Ω → ℝ → ℝ),
        PaperSpec.ContinuousSolution D bot_le hind₀ 1
          (roughCoeffs (nuInf 1) 1 (EuclideanSpace.single (0, 0) 1)
            (h0Inf 1 (EuclideanSpace.single 0 1))) (fun _ => 0) X Y Z U := by
  refine ⟨nuInf_univ one_pos, h0Inf_ne_zero one_pos (by simp), ?_⟩
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyStochCalc.Driver.LevyDriver.exists 1 ℝ (nuInf 1)
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  obtain ⟨X, Y, Z, U, γ, h⟩ := Spec.exists_solutionSEnl_rough
    (σ₀ := EuclideanSpace.single (0, 0) 1) (H₀ := h0Inf 1 (EuclideanSpace.single 0 1))
    D bot_le hind₀ one_pos one_pos (ξ₀ := fun _ => 0) stronglyMeasurable_const (memLp_const 0)
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, X, Y, Z, U, γ, h⟩

end APosteriori.Acceptance
