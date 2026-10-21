/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec3Nodes
import APosteriori.PaperSpec.Sec6
import APosteriori.Acceptance.Sec4
import LevyStochCalc.Driver.Existence

/-!
# Time regularity of the coefficients, Remarks 3.2(i) and 6.5: proofs

## Main statements

* `APosteriori.Acceptance.rem_nodewise_regular` — under Assumption 6.4 the interior conditions
  of Assumptions 2.3 and 2.5 hold at every `t ∈ [0, T)`, so Convention 3.1 holds on every grid.
* `APosteriori.Acceptance.rem_omega_holder` — growth-weighted Hölder coefficients have the
  maximum-of-four modulus bound, a vanishing modulus and the half-order bound for `τ ≤ 1`.
* `APosteriori.Acceptance.rem_omega_independent` — time-independent coefficients have zero
  time modulus.
* `APosteriori.Acceptance.rem_omega_not_implied` — the standing assumptions do not imply
  Assumption 6.4.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori APosteriori.Spec MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged
        LevyStochCalc.Driver

universe u v w

/-- Remark 3.2(i), time regularity carries the interior conditions to every node. -/
theorem rem_nodewise_regular : APosteriori.PaperSpec.rem_nodewise_regular.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ _ T hT L α β₁ β₂ G C ξ₀ hJ _ h23 _ h25 hreg
  have hI : ∀ t ∈ Set.Ico (0 : ℝ) T,
      LipInteriorAt (MVFBSDEJ.WellPosedness.Enlarged.enlJoint 𝒢₀ D h𝒢₀) P t L C
        ∧ Mono27At (MVFBSDEJ.WellPosedness.Enlarged.enlJoint 𝒢₀ D h𝒢₀) P t G β₁ β₂ C :=
    fun t ht => by
      obtain ⟨hl, hm⟩ := forall_Ico_of_coeffTimeRegular (jointBorel_iff.mp hJ).1 hreg
        (lipInterior_iff_diagonalLipschitzH.mp h23.interior) h25.diagonalMonotone t ht
      have hl' := lipInteriorAt_iff_diagonalLipschitzHAt.mpr hl
      exact ⟨hl', Mono27At.of_lipInteriorAt hJ ⟨ht.1, ht.2.le⟩ hl' hm⟩
  exact ⟨hI, convention31_of_forall_Ico hT (fun t ht => (hI t ht).1) fun t ht => (hI t ht).2⟩

/-- Remark 6.5, growth-weighted Hölder coefficients. -/
theorem rem_omega_holder : APosteriori.PaperSpec.rem_omega_holder.{v} := by
  intro E _ ν _ _ n m d T a Kb Kσ Kh Kf C ha hKb hKσ hKh hKf hb hσ hh hf
  set K := max (max Kb Kσ) (max Kh Kf)
  have hK : 0 ≤ K := (hKb.trans (le_max_left _ _)).trans (le_max_left _ _)
  have hb' := hb.mono ((le_max_left Kb Kσ).trans (le_max_left _ (max Kh Kf)))
  have hσ' := hσ.mono ((le_max_right Kb Kσ).trans (le_max_left _ (max Kh Kf)))
  have hh' := hh.mono ((le_max_left Kh Kf).trans (le_max_right (max Kb Kσ) _))
  have hf' := hf.mono ((le_max_right Kh Kf).trans (le_max_right (max Kb Kσ) _))
  exact ⟨coeffTimeRegular_of_growthHolder hK ha hb' hσ' hh' hf',
    fun τ _ => timeModulus_le_of_growthHolder_max hK ha.le hb hσ hh hf,
    fun ha2 τ hτ => timeModulus_le_sqrt_of_growthHolder hK ha2 hb' hσ' hh' hf' hτ.1 hτ.2⟩

/-- Remark 6.5, time-independent coefficients have zero time modulus. -/
theorem rem_omega_independent : APosteriori.PaperSpec.rem_omega_independent.{v} := by
  intro E _ ν _ _ n m d T C h τ
  exact timeModulus_eq_zero_of_timeIndependent h τ

/-- Remark 6.5, the standing assumptions do not imply time regularity. -/
theorem rem_omega_not_implied : APosteriori.PaperSpec.rem_omega_not_implied.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T hT
  obtain ⟨-, hJ, h22, h23, h25, -, -, -, hnreg⟩ := benchYAbsY_fails_convention31
    (ℱ := MVFBSDEJ.WellPosedness.Enlarged.enlJoint 𝒢₀ D h𝒢₀) (P := P) (ν := ν) (d := 1)
    (σ₀ := 0) (h₀ := 0) (abar := 1 / 5) (cbar := 1 / 5) (Gbar := 1 / 5) (β₁ := 1) (β₂ := 1) hT
    one_pos zero_le_one (by norm_num) (by norm_num) (ξ₀ := fun _ => 0) stronglyMeasurable_const
    (memLp_const 0)
  exact ⟨_, _, _, _, _, _, hJ, h22, h23, h25, hnreg⟩

/-- **The hypotheses of Remark 3.2(i) hold at the benchmark of Theorems 4.1–4.3**, which is time
independent and so satisfies Assumption 6.4. -/
theorem rem_nodewise_regular_hypotheses :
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

/-- **The hypotheses of the Hölder bound hold** for the time-independent benchmark at `a = 1`,
with all constants `0`. -/
theorem rem_omega_holder_hypotheses :
    let C := benchCoeffs (Measure.dirac (0 : ℝ)) (d := 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5)
      (1 / 5) (1 / 5) 1 1 0 0
    (0 : ℝ) < 1 ∧ GrowthHolder 1 1 0 C.b ∧ GrowthHolder 1 1 0 C.σ ∧ GrowthHolder 1 1 0 C.h
      ∧ GrowthHolder 1 1 0 C.f := by
  intro C
  have h := timeIndependent_bench (ν := Measure.dirac (0 : ℝ)) (d := 1)
    (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (abar := 1 / 5) (cbar := 1 / 5) (Gbar := 1 / 5)
    (β₁ := 1) (β₂ := 1) (σ₀ := 0) (h₀ := 0) 1
  refine ⟨one_pos, fun t ht s hs θ μ => ?_, fun t ht s hs θ μ => ?_, fun t ht s hs θ μ => ?_,
    fun t ht s hs θ μ => ?_⟩
  · rw [(h t ht s hs θ μ).1, sub_self, norm_zero, zero_mul, zero_mul]
  · rw [(h t ht s hs θ μ).2.1, sub_self, norm_zero, zero_mul, zero_mul]
  · rw [(h t ht s hs θ μ).2.2.1, sub_self, norm_zero, zero_mul, zero_mul]
  · rw [(h t ht s hs θ μ).2.2.2, sub_self, norm_zero, zero_mul, zero_mul]

/-- **The hypothesis of the zero modulus holds** for the benchmark, which is time independent. -/
theorem rem_omega_independent_hypotheses :
    TimeIndependent 1 (benchCoeffs (Measure.dirac (0 : ℝ)) (d := 1)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1 0 0) :=
  timeIndependent_bench 1

/-- **The hypotheses of the counterexample to time regularity hold**: some probability space
carries a Lévy driver with `d = 1` and `ν = δ_∗`, independent of `𝒢₀ = ⊥`, and `T = 1 > 0`. -/
theorem rem_omega_not_implied_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P 1 (Measure.dirac ())),
      Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P ∧ (0 : ℝ) < 1 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyStochCalc.Driver.LevyDriver.exists.{0, 0} 1 Unit
    (Measure.dirac ())
  exact ⟨Ω, inferInstance, P, inferInstance, D, indep_bot_left _, one_pos⟩

end APosteriori.Acceptance
