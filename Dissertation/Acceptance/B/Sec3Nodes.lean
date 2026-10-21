/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec3Nodes
import Dissertation.Aposteriori.InteriorPairing
import Dissertation.Acceptance.B.Sec4

/-!
# The nodewise representatives of Convention 3.1 and Remark 3.2: proofs

## Main statements

* `Dissertation.Acceptance.B.rem_nodewise_linear_Lhat` — the linear representatives are Lipschitz
  with constant `L̂` and meet the interior inequality of Assumption 2.5 with equality.
* `Dissertation.Acceptance.B.rem_nodewise_redefine_nodes` — one measurable null set on which the
  coefficients are replaced by the linear representatives gives Convention 3.1 with `L̂` on every
  grid.
* `Dissertation.Acceptance.B.rem_nodewise_choices_model` — coefficients agreeing off a null set of
  times have the same solutions in `𝒮`.
* `Dissertation.Acceptance.B.rem_nodewise_choices_scheme`,
  `Dissertation.Acceptance.B.conv_nodewise_not_implied` — the linear benchmark and its `y|y|`
  perturbation at `T/2` define different evaluations at the node `T/2`, where the perturbation
  fails Convention 3.1.
-/

open MeasureTheory
open scoped Matrix

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori Dissertation.WellPosedness.System
  Dissertation.WellPosedness.Spec Dissertation.WellPosedness Dissertation.Law

universe u v w

/-- Remark 3.2, the linear representatives meet the nodewise bounds with `L̂`. -/
theorem rem_nodewise_linear_Lhat : PaperSpec.B.rem_nodewise_linear_Lhat.{v} := by
  intro E _ ν n m d G L β₁ β₂ t hβ₁ hβ₂ θ θ' μ μ'
  refine ⟨(norm_sum_linearGenerator_le hβ₁ hβ₂ t θ θ' μ μ').trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold tupleNorm; positivity)), ?_⟩
  show pairing27 G (linearGenerator G β₁ β₂) t θ θ' μ μ' = _
  rw [pairing27_eq_interiorPairing, interiorPairing_linearGenerator]
  simp only [dissipation, diagDiff, adjoint_GX, adjoint_GZ, adjoint_GU]

/-- **The hypotheses of the linear representatives hold** at `β₁ = β₂ = 1`. -/
theorem rem_nodewise_linear_Lhat_hypotheses : (0 : ℝ) ≤ 1 := zero_le_one

open Dissertation.Aposteriori.Spec Dissertation.WellPosedness.Enlarged in
/-- Remark 3.2, one null-set redefinition gives Convention 3.1 with `L̂` on every grid. -/
theorem rem_nodewise_redefine_nodes : PaperSpec.B.rem_nodewise_redefine_nodes.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ _ _ _ T hT L α β₁ β₂ G C ξ₀ hJ _ h23 _ h25
  have hL := lipInterior_iff_diagonalLipschitzH.mp h23.interior
  obtain ⟨S, hS, hS0, -, hI⟩ := exists_redefineOn h25.constants.β₁_nonneg
    h25.constants.β₂_nonneg hL h25.diagonalMonotone
  have hJ' : JointBorel T (redefineOn C S G β₁ β₂) :=
    jointBorel_iff.mpr ⟨coeffBorelW2_redefineOn hS (jointBorel_iff.mp hJ).1,
      by rw [redefineOn_g]; exact (jointBorel_iff.mp hJ).2⟩
  have hI' : ∀ t ∈ Set.Icc (0 : ℝ) T,
      LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P t (max L (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)))
          (redefineOn C S G β₁ β₂)
        ∧ Mono27At (enlJoint 𝒢₀ D h𝒢₀) P t G β₁ β₂ (redefineOn C S G β₁ β₂) := fun t ht => by
    have hl := lipInteriorAt_iff_diagonalLipschitzHAt.mpr (hI t ht).1
    exact ⟨hl, Mono27At.of_lipInteriorAt hJ' ht hl (hI t ht).2⟩
  exact ⟨S, hS, hS0, agreeOff_redefineOn C S G β₁ β₂,
    convention31_of_forall_Ico hT (fun t ht => (hI' t ⟨ht.1, ht.2.le⟩).1)
      (fun t ht => (hI' t ⟨ht.1, ht.2.le⟩).2)⟩

open Dissertation.Aposteriori.Spec Dissertation.WellPosedness.Enlarged in
/-- Remark 3.2, coefficients agreeing off a null set of times define the same continuous-time
model. -/
theorem rem_nodewise_choices_model : PaperSpec.B.rem_nodewise_choices_model.{u, v, w} := by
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

open Dissertation.WellPosedness.Enlarged LevyStochCalc.Driver ProbabilityTheory in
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

open Dissertation.WellPosedness.Enlarged LevyStochCalc.Driver ProbabilityTheory in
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
theorem conv_nodewise_not_implied : PaperSpec.B.conv_nodewise_not_implied.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ d T hT
  obtain ⟨-, hJ, -, h23, h25, -, -, hfail, -⟩ := Spec.benchYAbsY_fails_convention31 (ℱ := ℱ)
    (P := P) (ν := ν) (d := d) (σ₀ := 0) (h₀ := 0) (abar := 1 / 5) (cbar := 1 / 5)
    (Gbar := 1 / 5) (β₁ := 1) (β₂ := 1) hT one_pos zero_le_one (by norm_num) (by norm_num)
    (ξ₀ := 0) stronglyMeasurable_const MemLp.zero
  exact ⟨_, _, _, _, _, _, 2 * 1, hJ, fun _ hξ hξ2 => Spec.assumption22_benchYAbsY hξ hξ2, h23,
    Existence.rank_one_eq_min, h25, hfail 1 one_pos _ _ _ _⟩

/-- Remark 3.2, different choices on a null set may define different schemes: the linear
benchmark and its `y|y|` perturbation at `T/2` agree off `{T/2}` and their drifts differ at the
node `T/2` of the grid with two steps along the deterministic input `(0, 1, 0, 0)`. -/
theorem rem_nodewise_choices_scheme : PaperSpec.B.rem_nodewise_choices_scheme.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ d T hT
  obtain ⟨-, hJ, -, h23, h25, -, -, -, -⟩ := Spec.benchYAbsY_fails_convention31 (ℱ := ℱ)
    (P := P) (ν := ν) (d := d) (σ₀ := 0) (h₀ := 0) (abar := 1 / 5) (cbar := 1 / 5)
    (Gbar := 1 / 5) (β₁ := 1) (β₂ := 1) hT one_pos zero_le_one (by norm_num) (by norm_num)
    (ξ₀ := 0) stronglyMeasurable_const MemLp.zero
  have hagree : AgreeOff {T / 2}
      (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1 0 0)
      (Spec.benchYAbsYCoeffs (ν := ν) (d := d) T (1 / 5) (1 / 5) (1 / 5) 1 1 0 0) :=
    { b := fun t ht θ μ => (Spec.benchYAbsYCoeffs_of_ne ht θ μ).1
      σ := fun t ht θ μ => (Spec.benchYAbsYCoeffs_of_ne ht θ μ).2.1
      h := fun t ht θ μ => (Spec.benchYAbsYCoeffs_of_ne ht θ μ).2.2.1
      f := fun t ht θ μ => (Spec.benchYAbsYCoeffs_of_ne ht θ μ).2.2.2
      g := rfl }
  have hθ := mk_mem_diagonalInputs (ℱ := ℱ) (P := P) (t := gridPt T (2 * 1) 1)
    (stronglyMeasurable_const (b := ((0, WithLp.toLp 2 fun _ => 1, 0, 0) : TupleH ν 1 1 d)))
    (memLp_const _)
  refine ⟨_, _, {T / 2}, 1, _, _, _, _, 2 * 1, 1, measurableSet_singleton _,
    Real.volume_singleton, hagree,
    ⟨Spec.jointBorel_bench T, fun _ hξ hξ2 => ⟨hξ, hξ2, originValues_iff_coeffOrigin.mpr
      (coeffOrigin_bench T)⟩, Spec.assumption23_benchYAbsY_iff.mp h23,
      Existence.rank_one_eq_min, Spec.assumption25_benchYAbsY_iff.mp h25⟩,
    ⟨hJ, fun _ hξ hξ2 => Spec.assumption22_benchYAbsY hξ hξ2, h23, h25⟩, by norm_num, _, hθ,
    fun h => ?_⟩
  obtain ⟨ω, hω⟩ := h.1.exists
  rw [Spec.gridPt_two_mul_self one_pos] at hω
  have hp := left_eq_add.mp hω
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hp
  simp [Spec.yAbsYPerturbAt] at h3

end Dissertation.Acceptance.B
