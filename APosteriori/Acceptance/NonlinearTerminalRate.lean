/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NonlinearTerminalInstance
import APosteriori.NonlinearTerminalRate
import APosteriori.PaperSpec.NonlinearTerminalRate

/-!
# A first-order rate with a nonlinear terminal condition: proof

## Main statements

* `APosteriori.Acceptance.nonlinear_terminal_jump_rate` — the jump part of `Reg(τ)` is at most
  `‖h₀‖² τ / (4 κ²)`.
* `APosteriori.Acceptance.nonlinear_terminal_jump_rate_hypotheses` — an instance with a nonaffine
  terminal map, an infinite mark measure and a nonzero jump floor has a solution.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.Enlarged

universe u v w

/-- The jump part of `Reg(τ)` of the scalar system with a nondecreasing Lipschitz terminal map is
at most `‖h₀‖² τ / (4 κ²)`. -/
theorem nonlinear_terminal_jump_rate :
    APosteriori.PaperSpec.nonlinear_terminal_jump_rate.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ d P _ D h𝒢₀ hind₀ T hT κ hκ g K hgm hgL σ₀ h₀ ξ₀ X Y Z U hsol N
  obtain ⟨γ, h⟩ := hsol
  exact SolutionS.cellDefect_uFib_nlTerm_le (crossWitnessEnl D h𝒢₀ hind₀) h hT hκ hgm
    hgL.continuous N

/-- **The hypotheses are satisfiable.** At `κ = 1`, `T = 1`, `g(x) = x + max x 0`, `σ₀ = 1`, a mark
measure of infinite mass and a nonzero jump floor, the system has a solution in `𝒮` over some
probability space, and the terminal map is nondecreasing, Lipschitz and not affine. -/
theorem nonlinear_terminal_jump_rate_hypotheses :
    nuInf 1 Set.univ = ⊤ ∧ h0Inf 1 (EuclideanSpace.single (0 : Fin 1) 1) ≠ 0
      ∧ Monotone kinkTerminal ∧ LipschitzWith 2 kinkTerminal
      ∧ (¬ ∃ a b : ℝ, ∀ x, kinkTerminal x = a * x + b)
      ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P 1 (nuInf 1))
        (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
        (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
        (U : Fin 1 → ℝ → Ω → ℝ → ℝ),
        PaperSpec.ContinuousSolution D bot_le hind₀ 1
          (nlTermCoeffs (nuInf 1) 1 kinkTerminal (EuclideanSpace.single (0, 0) 1)
            (h0Inf 1 (EuclideanSpace.single 0 1))) (fun _ => 0) X Y Z U := by
  refine ⟨nuInf_univ one_pos, h0Inf_ne_zero one_pos (by simp), monotone_kinkTerminal,
    lipschitzWith_kinkTerminal, kinkTerminal_not_affine, ?_⟩
  obtain ⟨Ω, i, P, iP, D, hind₀, X, Y, Z, U, γ, h⟩ := exists_nlTerm_instance
    (EuclideanSpace.single (0, 0) 1)
  exact ⟨Ω, i, P, iP, D, hind₀, X, Y, Z, U, γ, h⟩

end APosteriori.Acceptance
