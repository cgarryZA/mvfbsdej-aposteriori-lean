/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.ZeroDiffusion
import APosteriori.ZeroDiffusionInstance

/-!
# Zero diffusion: the Brownian integrand vanishes: proof

## Main statements

* `APosteriori.Acceptance.finact_zero_diffusion` — if `σ ≡ 0`, then `Z = 0`.
* `APosteriori.Acceptance.finact_zero_diffusion_hypotheses` — an instance with a finite mark measure
  and a jump coefficient that is not affine in `u` satisfies the hypotheses and has a solution.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.PaperSpec APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
  APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.Law

universe u v w

/-- If `σ ≡ 0` on `[0, T]`, the component `Z` of every solution in `𝒮` vanishes. -/
theorem finact_zero_diffusion : APosteriori.PaperSpec.finact_zero_diffusion.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25 hσ X Y Z U
    hsol
  obtain ⟨γ, h⟩ := hsol
  have hZ := APosteriori.Spec.energy_Z_eq_zero_of_assumptions hT hJ h22 h23 hG h25 hσ h
  exact ⟨ae_zMat_eq_zero_of_energy_eq_zero h.toPaperWeakTuple hZ,
    cellDefect_zMat_eq_zero_of_energy_eq_zero hT.le h.toPaperWeakTuple hZ⟩

/-- **The hypotheses are satisfiable.** At `n = m = d = 1`, `G = 1`, `T = 1`, `ν` the Dirac mass at
`0` and `H₀ = 1`, the coefficients `b = −y`, `σ = 0`, `h = H₀ − u − tanh(⟨u, H₀⟩) H₀`, `f = x`
and `g(x) = x + (sin x)/2` satisfy the hypotheses with `α = 1/2`, `β₁ = 0` and `β₂ = 1`, the jump
coefficient is not affine in `u`, and the system has a solution in `𝒮` over some probability
space. -/
theorem finact_zero_diffusion_hypotheses :
    (∀ μ : P2 (TupleH (Measure.dirac (0 : ℝ)) 1 1 1),
      ¬ ∃ (A : Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac (0 : ℝ)) →ₗ[ℝ]
            Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac (0 : ℝ)))
        (B : Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac (0 : ℝ))),
        ∀ u, (zeroDiffCoeffs 1 unitFloor).h 0 (0, 0, 0, u) μ = A u + B)
      ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (θ : TupleH (Measure.dirac (0 : ℝ)) 1 1 1)
        (μ : P2 (TupleH (Measure.dirac (0 : ℝ)) 1 1 1)),
        (zeroDiffCoeffs 1 unitFloor).σ t θ μ = 0)
      ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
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
  refine ⟨zeroDiff_h_not_affine unitFloor_ne_zero 0, fun _ _ _ _ => rfl,
    by rw [Matrix.rank_one, Fintype.card_fin, min_self], ?_⟩
  obtain ⟨Ω, i, P, iP, D, hind₀, X, Y, Z, U, γ, h⟩ := exists_zeroDiff_instance
  obtain ⟨hJ, h22, h23, h25⟩ := APosteriori.Spec.zeroDiff_assumptions (d := 1) (H₀ := unitFloor)
    (T := 1) (ℱ := enlJoint ⊥ D bot_le) (P := P) (ξ₀ := fun _ => 0) stronglyMeasurable_const
    (memLp_const 0)
  exact ⟨Ω, i, P, iP, D, hind₀, X, Y, Z, U, hJ, h22, h23, h25, γ, h⟩

end APosteriori.Acceptance
