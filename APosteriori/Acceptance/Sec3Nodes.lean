/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec3Nodes
import APosteriori.InteriorPairing
import APosteriori.Acceptance.Sec4
import APosteriori.Acceptance.Conv31Benchmarks
import APosteriori.RedefineHypotheses

/-!
# The nodewise representatives of Convention 3.1 and Remark 3.2: proofs

## Main statements

* `APosteriori.Acceptance.rem_nodewise_linear_Lhat` — the linear representatives are Lipschitz
  with constant `L̂` and meet the interior inequality of Assumption 2.5 with equality.
* `APosteriori.Acceptance.rem_nodewise_redefine_exceptional` — the coefficients replaced by the
  linear representatives on a measurable null set off which the interior conditions hold satisfy
  Convention 3.1 with `L̂` on every grid, and such a set exists.
* `APosteriori.Acceptance.rem_nodewise_redefined_hypotheses` — the coefficients replaced by the
  linear representatives on a measurable null set satisfy the joint Borel measurability of §2.2
  and Assumptions 2.2–2.5 with `L̂`.
* `APosteriori.Acceptance.rem_nodewise_choices_model` — coefficients agreeing off a null set of
  times have the same solutions in `𝒮`.
* `APosteriori.Acceptance.rem_nodewise_choices_scheme` — the linear benchmark and its redefinition
  on `{T/2}` by the linear representatives both satisfy Convention 3.1 on the grid with two steps
  and define different evaluations at its node `T/2`.
* `APosteriori.Acceptance.conv_nodewise_not_implied` — the `y|y|` perturbation at `T/2` of the
  linear benchmark fails Convention 3.1 at the node `T/2`.
-/

open MeasureTheory
open scoped Matrix

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
        MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Remark 3.2, the linear representatives meet the nodewise bounds with `L̂`. -/
theorem rem_nodewise_linear_Lhat : APosteriori.PaperSpec.rem_nodewise_linear_Lhat.{v} := by
  intro E _ ν n m d G L β₁ β₂ t hβ₁ hβ₂ θ θ' μ μ'
  refine ⟨(norm_sum_linearGenerator_le hβ₁ hβ₂ t θ θ' μ μ').trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold tupleNorm; positivity)), ?_⟩
  show pairing27 G (linearGenerator G β₁ β₂) t θ θ' μ μ' = _
  rw [pairing27_eq_interiorPairing, interiorPairing_linearGenerator]
  simp only [dissipation, diagDiff, adjoint_GX, adjoint_GZ, adjoint_GU]

/-- **The hypotheses of the linear representatives hold** at `β₁ = β₂ = 1`. -/
theorem rem_nodewise_linear_Lhat_hypotheses : (0 : ℝ) ≤ 1 := zero_le_one

open APosteriori.Spec MVFBSDEJ.WellPosedness.Enlarged in
/-- Remark 3.2, the redefinition on an exceptional null set gives Convention 3.1 with `L̂` on every
grid. -/
theorem rem_nodewise_redefine_exceptional :
    APosteriori.PaperSpec.rem_nodewise_redefine_exceptional.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ _ _ _ T hT L α β₁ β₂ G C ξ₀ hJ _ h23 _ h25
  refine ⟨?_, fun S _ hS _ hoff N => ?_⟩
  · have hp : ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) T →
        LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P t L C
          ∧ Mono27At (enlJoint 𝒢₀ D h𝒢₀) P t G β₁ β₂ C :=
      (ae_restrict_iff' measurableSet_Icc).mp (h23.interior.and h25.interior)
    obtain ⟨B, hB, hB0, hBS⟩ : ∃ B : Set ℝ, MeasurableSet B ∧ volume B = 0 ∧
        ∀ t, ¬ (t ∈ Set.Icc (0 : ℝ) T → LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P t L C
          ∧ Mono27At (enlJoint 𝒢₀ D h𝒢₀) P t G β₁ β₂ C) → t ∈ B :=
      ⟨toMeasurable volume _, measurableSet_toMeasurable _ _,
        (measure_toMeasurable _).trans (ae_iff.mp hp), fun t ht => subset_toMeasurable _ _ ht⟩
    refine ⟨B ∩ Set.Icc 0 T, Set.inter_subset_right, hB.inter measurableSet_Icc,
      measure_mono_null Set.inter_subset_left hB0, fun t ht htS => ?_⟩
    by_contra hn
    exact htS ⟨hBS t fun h => hn (h ht), ht⟩
  · have hβ₁ := h25.constants.β₁_nonneg
    have hβ₂ := h25.constants.β₂_nonneg
    have hJ' : JointBorel T (redefineOn C S G β₁ β₂) :=
      jointBorel_iff.mpr ⟨coeffBorelW2_redefineOn hS (jointBorel_iff.mp hJ).1,
        by rw [redefineOn_g]; exact (jointBorel_iff.mp hJ).2⟩
    have key : ∀ t ∈ Set.Icc (0 : ℝ) T,
        LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P t (max L (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)))
            (redefineOn C S G β₁ β₂)
          ∧ Mono27At (enlJoint 𝒢₀ D h𝒢₀) P t G β₁ β₂ (redefineOn C S G β₁ β₂) := by
      intro t ht
      by_cases htS : t ∈ S
      · have hl : LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P t
            (max L (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖))) (redefineOn C S G β₁ β₂) :=
          lipInteriorAt_iff_diagonalLipschitzHAt.mpr
            ((diagonalLipschitzHAt_redefineOn_iff_of_mem htS).mpr
              (diagonalLipschitzHAt_linearGenerator hβ₁ hβ₂ (le_max_right _ _) t))
        exact ⟨hl, Mono27At.of_lipInteriorAt hJ' ht hl
          ((diagonalMonotoneAt_redefineOn_iff_of_mem htS).mpr
            (diagonalMonotoneAt_linearGenerator t))⟩
      · obtain ⟨hl, hm⟩ := hoff t ht htS
        have e := redefineOn_of_notMem (C := C) (G := G) (β₁ := β₁) (β₂ := β₂) htS
        exact ⟨lipInteriorAt_iff_diagonalLipschitzHAt.mpr
            ((diagonalLipschitzHAt_redefineOn_iff_of_notMem htS).mpr
              ((lipInteriorAt_iff_diagonalLipschitzHAt.mp hl).mono (le_max_left _ _))),
          (mono27At_congr (fun θ μ => (e θ μ).1.symm) (fun θ μ => (e θ μ).2.1.symm)
            (fun θ μ => (e θ μ).2.2.1.symm) (fun θ μ => (e θ μ).2.2.2.symm)).mp hm⟩
    exact convention31_of_forall_Ico hT (fun t ht => (key t ⟨ht.1, ht.2.le⟩).1)
      (fun t ht => (key t ⟨ht.1, ht.2.le⟩).2) N

open MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc.Driver ProbabilityTheory in
/-- **The hypotheses of the redefinition on an exceptional null set hold at the `y|y|`
perturbation of the reported benchmark, whose exceptional set is not empty.** Over a probability
space carrying a Lévy driver with `d = 1` and `ν = δ₀` and an independent initial σ-algebra `𝒢₀`,
with the paper's filtration, `T = 1` and an initial datum of law `𝒩(0, 1)`: the linear benchmark at
`n = m = 1`, `G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2` with `y|y|` added to the
drift at `1/2` satisfies the joint Borel measurability of §2.2 and Assumptions 2.2–2.5 with some
constants `L, α, β₁, β₂`; the measurable null set `S = {1/2} ⊆ [0, 1]` is one off which its
interior conditions hold at every `t ∈ [0, 1]`; and at the point of `S` the interior bound of
Assumption 2.3 fails for every constant and the interior inequality of Assumption 2.5 with `G = 1`
fails for all constants. -/
theorem rem_nodewise_redefine_exceptional_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (_ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)) (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1)
      (L α β₁ β₂ : ℝ) (S : Set ℝ),
      C = Spec.benchYAbsYCoeffs 1 (1 / 5) (1 / 5) (1 / 5) 1 1
          (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ HasLaw (fun ω => ξ₀ ω 0) (gaussianReal 0 1) P ∧ S = {(1 : ℝ) / 2}
      ∧ (0 : ℕ) < 1 ∧ (0 : ℝ) < 1
      ∧ JointBorel 1 C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P 1 C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 L C ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P 1 1 α β₁ β₂ C
      ∧ S ⊆ Set.Icc 0 1 ∧ MeasurableSet S ∧ volume S = 0
      ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ S →
          LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P t L C
            ∧ Mono27At (enlJoint 𝒢₀ D h𝒢₀) P t 1 β₁ β₂ C)
      ∧ S.Nonempty
      ∧ ∀ t ∈ S, (∀ L' : ℝ, ¬ LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P t L' C)
          ∧ ∀ β₁' β₂' : ℝ, ¬ Mono27At (enlJoint 𝒢₀ D h𝒢₀) P t 1 β₁' β₂' C := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, _, _, _, _, _, _, -, hξ, -, h22, -⟩ :=
    sec4_hypotheses
  obtain ⟨h23, h25, hI⟩ := rem_joint_admiss_every_t (enlJoint 𝒢₀ D h𝒢₀) P
    (Measure.dirac (0 : ℝ)) 1 1 1 1 one_pos one_pos one_pos (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (1 / 5) (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
    (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
    rem_joint_admiss_hypotheses.1 one_pos zero_le_one (fun h => absurd h (lt_irrefl 1))
    (by norm_num) (by norm_num) rem_joint_admiss_hypotheses.2.2
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, ξ₀, _, _, _, _, _, {(1 : ℝ) / 2},
    rfl, hξ, rfl, one_pos, one_pos, Spec.jointBorel_benchYAbsY 1,
    Spec.assumption22_benchYAbsY h22.initial_meas h22.initial_memLp,
    Spec.assumption23_benchYAbsY_iff.mpr h23, rem_joint_admiss_hypotheses.1,
    Spec.assumption25_benchYAbsY_iff.mpr h25, ?_, measurableSet_singleton _,
    Real.volume_singleton, fun t ht htS => ?_, Set.singleton_nonempty _, fun t ht => ?_⟩
  · rw [Set.singleton_subset_iff]
    norm_num
  · have hne : t ≠ (1 : ℝ) / 2 := htS
    obtain ⟨hl, hm⟩ := hI t ht
    exact ⟨(Spec.lipInteriorAt_congr (fun θ μ => (Spec.benchYAbsYCoeffs_of_ne hne θ μ).1.symm)
        (fun θ μ => (Spec.benchYAbsYCoeffs_of_ne hne θ μ).2.1.symm)
        (fun θ μ => (Spec.benchYAbsYCoeffs_of_ne hne θ μ).2.2.1.symm)
        (fun θ μ => (Spec.benchYAbsYCoeffs_of_ne hne θ μ).2.2.2.symm)).mp hl,
      (Spec.mono27At_congr (fun θ μ => (Spec.benchYAbsYCoeffs_of_ne hne θ μ).1.symm)
        (fun θ μ => (Spec.benchYAbsYCoeffs_of_ne hne θ μ).2.1.symm)
        (fun θ μ => (Spec.benchYAbsYCoeffs_of_ne hne θ μ).2.2.1.symm)
        (fun θ μ => (Spec.benchYAbsYCoeffs_of_ne hne θ μ).2.2.2.symm)).mp hm⟩
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    exact ⟨Spec.not_lipInteriorAt_benchYAbsY_half, Spec.not_mono27At_benchYAbsY_half⟩

open APosteriori.Spec MVFBSDEJ.WellPosedness.Enlarged in
/-- Remark 3.2, the coefficients redefined on a measurable null set satisfy the joint Borel
measurability of §2.2 and Assumptions 2.2–2.5 with `L̂ = max(L, β₁‖G‖, β₂‖G‖)`. -/
theorem rem_nodewise_redefined_hypotheses :
    APosteriori.PaperSpec.rem_nodewise_redefined_hypotheses.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ _ _ _ T _ L α β₁ β₂ G C ξ₀ hJ h22 h23 _ h25 S _ hS hS0
  exact ⟨jointBorel_redefineOn hS hJ, assumption22_redefineOn hS0 h22,
    assumption23_redefineOn hS0 h23 (le_max_left _ _), assumption25_redefineOn hS0 h25⟩

open MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc.Driver ProbabilityTheory in
/-- **The hypotheses of the redefined coefficients hold at the `y|y|` perturbation of the reported
benchmark with the exceptional set `{1/2}`.** Over a probability space carrying a Lévy driver with
`d = 1` and `ν = δ₀` and an independent initial σ-algebra `𝒢₀`, with the paper's filtration,
`T = 1` and an initial datum of law `𝒩(0, 1)`: the linear benchmark at `n = m = 1`, `G = 1`,
`ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2` with `y|y|` added to the drift at `1/2`
satisfies the joint Borel measurability of §2.2 and Assumptions 2.2–2.5 with some constants
`L, α, β₁, β₂`; `S = {1/2} ⊆ [0, 1]` is measurable and Lebesgue-null; and at the point of `S` the
interior bound of Assumption 2.3 fails for every constant and the interior inequality of
Assumption 2.5 with `G = 1` fails for all constants. -/
theorem rem_nodewise_redefined_hypotheses_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (_ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)) (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1)
      (L α β₁ β₂ : ℝ) (S : Set ℝ),
      C = Spec.benchYAbsYCoeffs 1 (1 / 5) (1 / 5) (1 / 5) 1 1
          (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ HasLaw (fun ω => ξ₀ ω 0) (gaussianReal 0 1) P ∧ S = {(1 : ℝ) / 2}
      ∧ (0 : ℕ) < 1 ∧ (0 : ℝ) < 1
      ∧ JointBorel 1 C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P 1 C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 L C ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P 1 1 α β₁ β₂ C
      ∧ S ⊆ Set.Icc 0 1 ∧ MeasurableSet S ∧ volume S = 0
      ∧ ∀ t ∈ S, (∀ L' : ℝ, ¬ LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P t L' C)
          ∧ ∀ β₁' β₂' : ℝ, ¬ Mono27At (enlJoint 𝒢₀ D h𝒢₀) P t 1 β₁' β₂' C := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, S, hC, hξ, hS, hn, hT, hJ, h22,
    h23, hrk, h25, hSI, hSm, hS0, -, -, hfail⟩ := rem_nodewise_redefine_exceptional_hypotheses
  exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, S, hC, hξ,
    hS, hn, hT, hJ, h22, h23, hrk, h25, hSI, hSm, hS0, hfail⟩

open APosteriori.Spec MVFBSDEJ.WellPosedness.Enlarged in
/-- Remark 3.2, coefficients agreeing off a null set of times define the same continuous-time
model. -/
theorem rem_nodewise_choices_model : APosteriori.PaperSpec.rem_nodewise_choices_model.{u, v, w} :=
    by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ T hT L C C' S hS0 hC hJ hJ' horig h23 ξ₀ X Y Z U
  have hL := lipInterior_iff_diagonalLipschitzH.mp h23.interior
  refine exists_congr fun γ => ?_
  have e := paperWeakSolution_iff_of_agreeOff (D := D) (ℱ := enlJoint 𝒢₀ D h𝒢₀)
    (hℱW := isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
    (hℱN := isPoissonFiltration_enlJoint D h𝒢₀ hind₀) (ξ₀ := fun i ω => ξ₀ ω i) (X := X)
    (Y := Y) (Z := Z) (U := U) (γ := γ) hT.le hS0 hC (jointBorel_iff.mp hJ).1
    (jointBorel_iff.mp hJ').1 (originValues_iff_coeffOrigin.mp horig) hL
  exact ⟨fun h => ⟨e.mp h.toPaperWeakSolution, h.X_supE, h.Y_supE⟩,
    fun h => ⟨e.mpr h.toPaperWeakSolution, h.X_supE, h.Y_supE⟩⟩

open MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc.Driver ProbabilityTheory in
/-- **The hypotheses of the choices on a null set hold at the reported benchmark and its `y|y|`
perturbation.** Over a probability space carrying a Lévy driver with `d = 1` and `ν = δ₀` and an
independent initial σ-algebra `𝒢₀`, with the paper's filtration and `T = 1`: the linear benchmark
`C` at `n = m = 1`, `G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2` and the coefficients
`C'` equal to `C` with `y|y|` added to the drift at `1/2` agree off the null set `{1/2}`, are both
jointly Borel, `C` satisfies the origin values of Assumption 2.2 and Assumption 2.3 with some `L`,
and `C'` differs from `C` at `1/2`. -/
theorem rem_nodewise_choices_model_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (_ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (C C' : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1) (L : ℝ),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ C' = Spec.benchYAbsYCoeffs 1 (1 / 5) (1 / 5) (1 / 5) 1 1
          (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ (0 : ℝ) < 1 ∧ volume ({(1 : ℝ) / 2} : Set ℝ) = 0 ∧ AgreeOff {(1 : ℝ) / 2} C C'
      ∧ JointBorel 1 C ∧ JointBorel 1 C' ∧ OriginValues 1 C
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 L C
      ∧ ∃ (θ : TupleH (Measure.dirac (0 : ℝ)) 1 1 1)
          (μ : P2 (TupleH (Measure.dirac (0 : ℝ)) 1 1 1)),
        C'.b ((1 : ℝ) / 2) θ μ ≠ C.b ((1 : ℝ) / 2) θ μ := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, -, -, -, -, hC, -, hJ, h22, h23, -⟩ :=
    sec4_hypotheses
  subst hC
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, _, _, L, rfl, rfl, one_pos,
    Real.volume_singleton,
    { b := fun t ht θ μ => (Spec.benchYAbsYCoeffs_of_ne ht θ μ).1
      σ := fun t ht θ μ => (Spec.benchYAbsYCoeffs_of_ne ht θ μ).2.1
      h := fun t ht θ μ => (Spec.benchYAbsYCoeffs_of_ne ht θ μ).2.2.1
      f := fun t ht θ μ => (Spec.benchYAbsYCoeffs_of_ne ht θ μ).2.2.2
      g := rfl }, hJ, Spec.jointBorel_benchYAbsY 1, h22.origin, h23,
    (0, WithLp.toLp 2 fun _ => 1, 0, 0), lawP2 P fun _ => (0, WithLp.toLp 2 fun _ => 1, 0, 0),
    fun h => ?_⟩
  have hp := add_eq_left.mp h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hp
  simp [Spec.yAbsYPerturbAt] at h3

open MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc.Driver ProbabilityTheory in
/-- **The hypotheses of the two existential statements hold on the paper's basis**: a probability
space carrying a Lévy driver with `d = 1` and `ν = δ₀` and an independent initial σ-algebra `𝒢₀`,
whose enlarged filtration is a filtration of the space, at the horizon `T = 1`. -/
theorem conv_nodewise_not_implied_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (_ : 𝒢₀ ≤ ‹_›), Indep 𝒢₀ (⨆ t, D.filtration t) P ∧ (0 : ℝ) < 1 := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, -⟩ := sec4_hypotheses
  exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, one_pos⟩

/-- Convention 3.1, the `dt`-a.e. conditions do not imply the conditions at the nodes: the `y|y|`
perturbation at `T/2` of the linear benchmark fails Convention 3.1 on the grid with two steps. -/
theorem conv_nodewise_not_implied : APosteriori.PaperSpec.conv_nodewise_not_implied.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ d T hT
  obtain ⟨-, hJ, -, h23, h25, -, -, hfail, -⟩ := Spec.benchYAbsY_fails_convention31 (ℱ := ℱ)
    (P := P) (ν := ν) (d := d) (σ₀ := 0) (h₀ := 0) (abar := 1 / 5) (cbar := 1 / 5)
    (Gbar := 1 / 5) (β₁ := 1) (β₂ := 1) hT one_pos zero_le_one (by norm_num) (by norm_num)
    (ξ₀ := 0) stronglyMeasurable_const MemLp.zero
  exact ⟨_, _, _, _, _, _, 2 * 1, hJ, fun _ hξ hξ2 => Spec.assumption22_benchYAbsY hξ hξ2, h23,
    MVFBSDEJ.WellPosedness.System.rank_one_eq_min, h25, hfail 1 one_pos _ _ _ _⟩

open APosteriori.Spec in
/-- Remark 3.2, different choices on a null set may define different schemes: the linear
benchmark at `G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 0`, with Lipschitz constant
`L` and monotonicity constants `β̂₁ = β̂₂ = min(1, λ)`, and its redefinition on `{T/2}` by the
linear representatives with `β̂₁, β̂₂` both satisfy Assumptions 2.2–2.5 and Convention 3.1 on the
grid with two steps with `L̂ = max(L, β̂₁‖G‖, β̂₂‖G‖)`, and their drifts differ at its node `T/2`
along the deterministic input `(1, 0, 0, 0)`: the benchmark's is `ā 𝔼X = 1/5` and the linear
representative's is `0`. -/
theorem rem_nodewise_choices_scheme : APosteriori.PaperSpec.rem_nodewise_choices_scheme.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ d T hT
  obtain ⟨hC31, -, -, h23, h25, -, -, -, -⟩ := benchYAbsY_fails_convention31 (ℱ := ℱ)
    (P := P) (ν := ν) (d := d) (σ₀ := 0) (h₀ := 0) (abar := 1 / 5) (cbar := 1 / 5)
    (Gbar := 1 / 5) (β₁ := 1) (β₂ := 1) hT one_pos zero_le_one (by norm_num) (by norm_num)
    (ξ₀ := 0) stronglyMeasurable_const MemLp.zero
  have h23' := assumption23_benchYAbsY_iff.mp h23
  have h25' := assumption25_benchYAbsY_iff.mp h25
  have hJ := jointBorel_bench (ν := ν) (d := d) (G := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (abar := 1 / 5) (cbar := 1 / 5) (Gbar := 1 / 5) (β₁ := 1) (β₂ := 1) (σ₀ := 0) (h₀ := 0) T
  have h22 : ∀ ξ₀ : Ω → EuclideanSpace ℝ (Fin 1), StronglyMeasurable[ℱ 0] ξ₀ → MemLp ξ₀ 2 P →
      Assumption22 ℱ P T (benchCoeffs (d := d) ν (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
        (1 / 5) 1 1 0 0) ξ₀ :=
    fun _ hξ hξ2 => ⟨hξ, hξ2, originValues_iff_coeffOrigin.mpr (coeffOrigin_bench T)⟩
  have hS0 : volume ({T / 2} : Set ℝ) = 0 := Real.volume_singleton
  have hC31' := (hC31 (2 * 1)).redefineOn (S := {T / 2}) hT.le (measurableSet_singleton _) hJ
    h25'.constants.β₁_nonneg h25'.constants.β₂_nonneg
  have hθ := mk_mem_diagonalInputs (ℱ := ℱ) (P := P) (t := gridPt T (2 * 1) 1)
    (stronglyMeasurable_const
      (b := ((WithLp.toLp 2 fun _ => 1, 0, 0, 0) : TupleH ν 1 1 d)))
    (memLp_const _)
  refine ⟨_, redefineOn _ {T / 2} 1 _ _, {T / 2}, 1, _, _, _, _, 2 * 1, 1,
    measurableSet_singleton _, hS0, agreeOff_redefineOn _ _ _ _ _,
    ⟨hJ, h22, h23'.mono (le_max_left _ _), MVFBSDEJ.WellPosedness.System.rank_one_eq_min, h25',
      (hC31 (2 * 1)).mono (le_max_left _ _)⟩,
    ⟨jointBorel_redefineOn (measurableSet_singleton _) hJ,
      fun ξ₀ hξ hξ2 => assumption22_redefineOn hS0 (h22 ξ₀ hξ hξ2),
      assumption23_redefineOn hS0 h23' (le_max_left _ _), assumption25_redefineOn hS0 h25', hC31'⟩,
    by norm_num, _, hθ, fun h => ?_⟩
  obtain ⟨ω, hω⟩ := h.1.exists
  rw [gridPt_two_mul_self one_pos] at hω
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hω
  simp [benchCoeffs, redefineOn, linearGenerator, lawP2_const, tupleMean_dirac,
    APosteriori.kerPerpProj_one, GX_one] at h3

end APosteriori.Acceptance
