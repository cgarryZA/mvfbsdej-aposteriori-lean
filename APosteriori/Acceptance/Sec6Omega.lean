/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec3Nodes
import APosteriori.PaperSpec.Sec6
import APosteriori.NodewiseRegularHorizon
import APosteriori.Acceptance.Sec4

/-!
# Time regularity of the coefficients: proofs

## Main statements

* `APosteriori.Acceptance.sec5_time_regular_reps` — under (A5) Convention 3.1 holds on every grid;
  the interior conditions of (A2) and (A4) hold at every `t ∈ [0, T]`, the grid nodes among them.
* `APosteriori.Acceptance.rem_omega_independent` — time-independent coefficients have zero
  time modulus.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori APosteriori.Spec MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged
        LevyStochCalc.Driver

universe u v w

/-- §5 after (A5): time regularity carries the interior conditions to every grid node. -/
theorem sec5_time_regular_reps : APosteriori.PaperSpec.sec5_time_regular_reps.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ _ hd T hT L α β₁ β₂ G C ξ₀ hJ _ h23 _ h25 hreg
  have hI := forall_Icc_of_coeffTimeRegular hT hJ hreg (supportsUniform_enlJoint D h𝒢₀ hd)
    (lipInterior_iff_diagonalLipschitzH.mp h23.interior) h25.diagonalMonotone
  exact convention31_of_forall_Ico hT (fun t ht => (hI t ⟨ht.1, ht.2.le⟩).1)
    fun t ht => (hI t ⟨ht.1, ht.2.le⟩).2

/-- §5 (after (A5)), time-independent coefficients have zero time modulus. -/
theorem rem_omega_independent : APosteriori.PaperSpec.rem_omega_independent.{v} := by
  intro E _ ν _ _ n m d T C h τ
  exact timeModulus_eq_zero_of_timeIndependent h τ

/-- **The hypotheses of the time-regular representatives of §5 hold at the benchmark of
Theorem 4.1**, which is time independent and so satisfies (A5). -/
theorem sec5_time_regular_reps_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1))
      (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1) (L α β₁ β₂ : ℝ),
      JointBorel 1 C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P 1 C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 L C ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P 1 1 α β₁ β₂ C ∧ CoeffTimeRegular 1 C := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, -, ξ₀, C, L, α, β₁, β₂, -, hC, -, hJ, h22, h23, hI, h25, -⟩ :=
    sec4_hypotheses
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, ξ₀, C, L, α, β₁, β₂, hJ, h22, h23, hI,
    h25, ?_⟩
  rw [hC]
  exact coeffTimeRegular_bench 1

/-- **The hypothesis of the zero modulus holds** for the benchmark, which is time independent. -/
theorem rem_omega_independent_hypotheses :
    TimeIndependent 1 (benchCoeffs (Measure.dirac (0 : ℝ)) (d := 1)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1 0 0) :=
  timeIndependent_bench 1

end APosteriori.Acceptance
