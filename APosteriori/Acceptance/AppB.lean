/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppB
import APosteriori.DiscgapAux
import APosteriori.TimeDrift
import APosteriori.Acceptance.Sec6

/-!
# The freezing error of Appendix B of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.lem_freezing_error` — Lemma B.1: the coefficient-freezing sum and the
  gap between the grid sampling and the auxiliary tuple are at most `K (ω(τ)² + Reg(τ))`, with `K`
  depending on `L`, `T` and the moments of the solution.
* `APosteriori.Acceptance.lem_freezing_error_hypotheses` — the hypotheses of Lemma B.1 hold for
  the linear benchmark with the drift term `1_{[1/2, 1]}(t)`, whose time modulus is finite and
  does not vanish.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori APosteriori.Spec MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged
        APosteriori.CoupledFBSDEJ LevyStochCalc.Driver

universe u v w

/-- Lemma B.1, the coefficient-freezing sum and the sampled-to-auxiliary gap. -/
theorem lem_freezing_error : APosteriori.PaperSpec.lem_freezing_error.{u, v, w} := by
  refine ⟨fun L T M =>
    max (max (ENNReal.ofReal (20 * L ^ 2 * max T 1)) (24 * M)) (discGapConst L T M), ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ _ T hT L C ξ₀ hJ h22 h23 X Y Z U γ h
  have hL := lipInterior_iff_diagonalLipschitzH.mp h23.interior
  have hM := freezeMoment_lt_top h
  refine ⟨max_lt (max_lt ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num) hM))
    (discGapConst_lt_top_of_lt_top L T hM), fun N _ hτ hω => ⟨?_, ?_⟩⟩
  · refine (freezeSum_le_mul h.toPaperWeakSolution hT (NeZero.pos N) hL).trans ?_
    gcongr
    exact le_max_left _ _
  · have hI : (sampledCand h hτ).toTuple.EvalMemLp C T :=
      (sampledCand h hτ).toTuple.evalMemLp_of_timeModulus_lt_top hT hJ
        (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ) hL hω
    refine ⟨hI, (Dpi_sampledCand_auxSampled_le h hτ hJ hI hL).trans ?_⟩
    gcongr
    exact le_max_right _ _

/-- **The hypotheses of Lemma B.1 at a coefficient that is not time-regular**: over a Lévy driver
with `d = 1` and `ν = δ₀`, with `T = 1`, the linear benchmark of `sec6_hypotheses` with the drift
term `1_{[1/2, 1]}(t)` satisfies the joint Borel measurability of §2.3 and Assumptions 2.2–2.3 and
has a solution in `𝒮`; its time modulus is at most `1` at every `τ`, and it fails Assumption
6.4. -/
theorem lem_freezing_error_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)) (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1) (L : ℝ)
      (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ)
      (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ) (U : Fin 1 → ℝ → Ω → ℝ → ℝ),
      C = Coeffs.addTimeDrift (benchCoeffs (Measure.dirac (0 : ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1
          (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2))))
          ((Set.Icc (1 / 2 : ℝ) 1).indicator fun _ => EuclideanSpace.single 0 1)
      ∧ JointBorel 1 C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P 1 C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 L C
      ∧ APosteriori.PaperSpec.ContinuousSolution D h𝒢₀ hind₀ 1 C ξ₀ X Y Z U
      ∧ (∀ τ, timeModulus 1 C τ ≤ 1) ∧ ¬ CoeffTimeRegular 1 C := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, -, -, -, -, hC, -, hJ, h22, h23,
    hI, h25, -, -⟩ := sec6_hypotheses
  set φ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    (Set.Icc (1 / 2 : ℝ) 1).indicator fun _ => EuclideanSpace.single 0 1
  have hφm : Measurable φ := measurable_const.indicator measurableSet_Icc
  have hφ2 : MemLp φ 2 (volume.restrict (Set.Ioo 0 1)) :=
    memLp_indicator_const 2 measurableSet_Icc _ (Or.inr ((Measure.restrict_apply_le _ _).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne)
  have hti : TimeIndependent 1 C := by
    rw [hC]
    exact timeIndependent_bench 1
  have hJ' := jointBorel_addTimeDrift hJ hφm
  have h22' := assumption22_addTimeDrift h22 hφ2
  have h23' := assumption23_addTimeDrift (φ := φ) h23
  obtain ⟨⟨X, Y, Z, U, hsol⟩, -⟩ := sec6_continuous_wellposed.{0, 0, 0} 𝒢₀
    (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind₀ one_pos one_pos 1 one_pos one_pos L α β₁ β₂ 1
    (C.addTimeDrift φ) ξ₀ hJ' h22' h23' hI (assumption25_addTimeDrift h25)
  have hφc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖φ t - φ s‖ ≤ 1 :=
    fun t _ s _ => (norm_indicator_sub_le _ _ t s).trans_eq (by simp)
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, ξ₀, C.addTimeDrift φ, L, X, Y,
    Z, U, by rw [hC], hJ', h22', h23', hsol, fun τ => ?_,
    not_coeffTimeRegular_addTimeDrift_indicator hti (by norm_num) (by norm_num) (by simp)⟩
  exact (timeModulus_addTimeDrift_le hti zero_le_one hφc τ).trans_eq ENNReal.ofReal_one

end APosteriori.Acceptance
