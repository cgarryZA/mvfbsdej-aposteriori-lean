/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NonlinearTerminalInstance
import APosteriori.PaperSpec.TransferExample
import APosteriori.TimeModulusExamples
import APosteriori.TransferExampleRate

/-!
# Transfer of a Brownian integrand to the jump integrand: proofs

## Main statements

* `APosteriori.Acceptance.transfer_assumptions` — the assumptions of the enlarged system.
* `APosteriori.Acceptance.transfer_solution` — the solution of the enlarged system.
* `APosteriori.Acceptance.transfer_jump_defect` — `Reg_U(τ) = (c²/4) Reg_Z(τ)`.
* `APosteriori.Acceptance.transfer_rate_reduction` — a first-order rate for the jump integrand of
  every such system gives one for the Brownian integrand of every scalar system without jumps.
* `APosteriori.Acceptance.transfer_hypotheses` — an instance with a unit mass at one mark and a
  nonaffine terminal map satisfies the hypotheses, and both systems have solutions.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.Enlarged

universe u v w

/-- The enlarged system satisfies the assumptions with `G = I₂` and constants `min {α, 1}`,
`min {β₁, 1} − c/2`, `min {β₂, 1}`, and its time modulus does not increase. -/
theorem transfer_assumptions : APosteriori.PaperSpec.transfer_assumptions.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ T hT C₁ ξ₁ L α β₁ β₂ hJ h22 h23 h25 c hc0 hc
  obtain ⟨hJ', h22', h23', h25'⟩ := assumptions_transfer D h𝒢₀ hT hJ h22 h23 h25 hc0 hc
  exact ⟨hJ', h22', h23', by simp [Matrix.rank_one], h25', timeModulus_transfer_le,
    coeffTimeRegular_transfer⟩

/-- The enlarged system has a solution, and every solution is `X = (X¹, R)`, `Y = (Y¹, R)`,
`Z = (Z¹, 0)`, `U = (0, (c/2) Z¹)`. -/
theorem transfer_solution : APosteriori.PaperSpec.transfer_solution.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T hT C₁ ξ₁ L α β₁ β₂ hJ h22 h23 h25 c hc0 hc X₁ Y₁ Z₁ U₁
    h₁
  obtain ⟨γ₁, h₁⟩ := h₁
  refine ⟨?_, fun X Y Z U h => ?_⟩
  · obtain ⟨R, X', Y', Z', U', -, -, -, -, -, h⟩ :=
      exists_solutionSEnl_transfer (c := c) D h𝒢₀ hind₀ hT hJ h₁
    exact ⟨_, _, Z', U', _, h⟩
  · obtain ⟨γ, h⟩ := h
    exact exists_ae_eq_transfer D h𝒢₀ hind₀ hT hJ h22 h23 h25 hc0 hc h₁ h

/-- The jump part of `Reg(τ)` of the enlarged system is `c²/4` times the Brownian part of `Reg(τ)`
of the system without jumps. -/
theorem transfer_jump_defect : APosteriori.PaperSpec.transfer_jump_defect.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T hT C₁ ξ₁ L α β₁ β₂ hJ h22 h23 h25 c hc0 hc X₁ Y₁ Z₁ U₁
    h₁ X Y Z U h N
  obtain ⟨γ₁, h₁⟩ := h₁
  obtain ⟨γ, h⟩ := h
  exact cellDefect_uFib_transfer D h𝒢₀ hind₀ hT hJ h22 h23 h25 hc0 hc h₁ h N

/-- A first-order rate for the jump integrand of every such system gives one for the Brownian
integrand of every scalar system without jumps. -/
theorem transfer_rate_reduction : APosteriori.PaperSpec.transfer_rate_reduction.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T hT hrate C₁ ξ₁ L α β₁ β₂ K hβ hJ h22 h23 h25 hω
    X₁ Y₁ Z₁ U₁ h₁
  obtain ⟨γ₁, h₁⟩ := h₁
  have hm : 0 < min 1 β₁ := lt_min one_pos hβ
  have hc0 : 0 < min 1 β₁ / 2 := half_pos hm
  have hc : min 1 β₁ / 2 < min 1 β₁ := half_lt_self hm
  obtain ⟨hJ', h22', h23', h25'⟩ := assumptions_transfer D h𝒢₀ hT hJ h22 h23 h25 hc0 hc
  obtain ⟨R, X', Y', Z', U', -, -, -, -, -, h⟩ :=
    exists_solutionSEnl_transfer (c := min 1 β₁ / 2) D h𝒢₀ hind₀ hT hJ h₁
  obtain ⟨K', hK'⟩ := hrate _ _ _ _ _ _ K hJ' h22' h23' h25'
    (fun τ hτ => (timeModulus_transfer_le τ).trans (hω τ hτ)) _ _ Z' U' ⟨_, h⟩
  exact ⟨_, exists_cellDefect_zMat_le_of_transfer D h𝒢₀ hind₀ hT hJ h22 h23 h25 hc0 hc h₁ h hK'⟩

/-- **The hypotheses are satisfiable.** With a unit mass at one mark, `T = 1`, `c = 1/2`, the
coefficients `b₁ = −y`, `σ₁ = 1 − z`, `f₁ = x`, `g₁(x) = x + max x 0` and `X¹_0 = 0`, some
probability space carries a driver for which the system without jumps satisfies the assumptions with
`α = 0`, `β₁ = β₂ = 1` and has time modulus zero, and both systems have solutions. The terminal map
is not affine. -/
theorem transfer_hypotheses :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < min 1 1
      ∧ (¬ ∃ a b : ℝ, ∀ x, kinkTerminal x = a * x + b)
      ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
        (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
        (C₁ : Coeffs (0 : Measure ℝ) 1 1 1) (L : ℝ),
        C₁ = nlTermCoeffs 0 1 kinkTerminal (EuclideanSpace.single (0, 0) 1) 0
        ∧ JointBorel 1 C₁
        ∧ Assumption22 (enlJoint ⊥ (brownianPart D) bot_le) P 1 C₁ (fun _ => 0)
        ∧ Assumption23 (enlJoint ⊥ (brownianPart D) bot_le) P 1 L C₁
        ∧ Assumption25 (enlJoint ⊥ (brownianPart D) bot_le) P 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
            0 1 1 C₁
        ∧ (∀ τ : ℝ, timeModulus 1 C₁ τ = 0)
        ∧ (∃ (X₁ Y₁ : Fin 1 → ℝ → Ω → ℝ) (Z₁ : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
            (U₁ : Fin 1 → ℝ → Ω → ℝ → ℝ), PaperSpec.ContinuousSolution (brownianPart D) bot_le
              (indep_brownianPart D hind₀) 1 C₁ (fun _ => 0) X₁ Y₁ Z₁ U₁)
        ∧ ∃ (X Y : Fin 2 → ℝ → Ω → ℝ) (Z : Fin 2 → ℝ → Ω → Fin 1 → ℝ)
            (U : Fin 2 → ℝ → Ω → ℝ → ℝ), PaperSpec.ContinuousSolution D bot_le hind₀ 1
              (transferCoeffs (Measure.dirac 0) (1 / 2) C₁) (fun _ => snocX 0 0) X Y Z U := by
  refine ⟨by norm_num, by norm_num, kinkTerminal_not_affine, ?_⟩
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyStochCalc.Driver.LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  obtain ⟨hJ, h22, h23, h25⟩ := Spec.nlTerm_assumptions (ν := (0 : Measure ℝ)) (P := P) (T := 1)
    (ℱ := enlJoint ⊥ (brownianPart D) bot_le)
    (σ₀ := EuclideanSpace.single ((0, 0) : Fin 1 × Fin 1) 1)
    (h₀ := 0) one_pos lipschitzWith_kinkTerminal monotone_kinkTerminal (ξ₀ := fun _ => 0)
    stronglyMeasurable_const (memLp_const 0)
  rw [inv_one] at h25
  obtain ⟨X₁, Y₁, Z₁, U₁, γ₁, h₁⟩ := (Spec.exists_solutionSEnl_unique_of_assumptions
    (brownianPart D) bot_le (indep_brownianPart D hind₀) one_pos one_pos hJ h22 h23
    (by simp [Matrix.rank_one]) h25).1
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, _, _, rfl, hJ, h22, h23, h25, fun τ => ?_,
    ⟨X₁, Y₁, Z₁, U₁, γ₁, h₁⟩, ?_⟩
  · exact timeModulus_eq_zero_of_timeIndependent
      (fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) τ
  · exact (transfer_solution ⊥ _ P D bot_le hind₀ 1 one_pos _ _ _ _ _ _ hJ h22 h23 h25 (1 / 2)
      (by norm_num) (by norm_num) X₁ Y₁ Z₁ U₁ ⟨γ₁, h₁⟩).1

end APosteriori.Acceptance
