/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec3Nodes
import Dissertation.Aposteriori.Spec.Convention31
import Dissertation.Acceptance.B.Sec4

/-!
# The nodewise representatives of Remark 3.2: proofs

## Main statements

* `Dissertation.Acceptance.B.rem_nodewise_linear` — the linear replacement is Lipschitz with
  constant `max(β₁‖G‖, β₂‖G‖)` and meets (2.7) with equality.
* `Dissertation.Acceptance.B.rem_nodewise_counterexample` — the `y|y|` perturbation at `T/2`
  keeps the continuous assumptions and breaks the nodewise ones on every even grid.
* `Dissertation.Acceptance.B.rem_nodewise_redefine` — one measurable null set on which the
  coefficients are replaced by the linear generator serves every grid and leaves the solutions in
  `𝒮` unchanged.
* `Dissertation.Acceptance.B.rem_nodewise_counterexample_model` — the `y|y|` perturbation at `T/2`
  has the solutions in `𝒮` of the benchmark.
-/

open MeasureTheory
open scoped Matrix

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori Dissertation.WellPosedness.System
  Dissertation.WellPosedness.Spec Dissertation.WellPosedness Dissertation.Law

universe u v w

/-- The printed integrand of (2.7) is the pairing of the channel differences, for any mark
measure. -/
theorem pairing27_eq_interiorPairing {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {n m d : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d) (t : ℝ)
    (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) :
    pairing27 G C t θ θ' μ μ'
      = interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C t θ θ' μ μ') := by
  have hU : inner ℝ (C.h t θ μ - C.h t θ' μ')
        (ContinuousLinearMap.adjoint (GU G ν) (θ.2.2.2 - θ'.2.2.2))
      = ∫ e, inner ℝ (C.h t θ μ e - C.h t θ' μ' e) (GX Gᵀ (θ.2.2.2 e - θ'.2.2.2 e)) ∂ν := by
    rw [adjoint_GU, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (C.h t θ μ) (C.h t θ' μ'),
      coeFn_GU Gᵀ ν (θ.2.2.2 - θ'.2.2.2), Lp.coeFn_sub θ.2.2.2 θ'.2.2.2] with e h1 h2 h3
    rw [h1, h2, h3, Pi.sub_apply, Pi.sub_apply]
  unfold pairing27 interiorPairing
  simp only [diagDiff]
  rw [adjoint_GX, adjoint_GZ, hU]

/-- Remark 3.2, the linear generator meets the nodewise bounds. -/
theorem rem_nodewise_linear : PaperSpec.B.rem_nodewise_linear.{v} := by
  intro E _ ν n m d G β₁ β₂ t hβ₁ hβ₂ θ θ' μ μ'
  refine ⟨norm_sum_linearGenerator_le hβ₁ hβ₂ t θ θ' μ μ', ?_⟩
  show pairing27 G (linearGenerator G β₁ β₂) t θ θ' μ μ' = _
  rw [pairing27_eq_interiorPairing, interiorPairing_linearGenerator]
  simp only [dissipation, diagDiff, adjoint_GX, adjoint_GZ, adjoint_GU]

/-- **The hypotheses of the linear replacement hold** at `β₁ = β₂ = 1`. -/
theorem rem_nodewise_linear_hypotheses : (0 : ℝ) ≤ 1 := zero_le_one

/-- Remark 3.2, the `y|y|` perturbation at `T/2` keeps the continuous assumptions with their
constants and breaks the nodewise ones on every even grid. -/
theorem rem_nodewise_counterexample : PaperSpec.B.rem_nodewise_counterexample.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ T abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ hT hβ₁ hβ₂ hGbar hdet hξ hξ2
  obtain ⟨hC31, hJ, h22, h23, h25, -, hfail, -⟩ := Spec.benchYAbsY_fails_convention31 (ℱ := ℱ)
    (P := P) (ν := ν) (d := 1) (σ₀ := σ₀) (h₀ := h₀) (abar := abar) (cbar := cbar)
    (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) hT hβ₁ hβ₂ hGbar hdet hξ hξ2
  exact ⟨⟨_, _, _, _, ⟨Spec.jointBorel_bench T, ⟨hξ, hξ2, originValues_iff_coeffOrigin.mpr
      (coeffOrigin_bench T)⟩, Spec.assumption23_benchYAbsY_iff.mp h23,
      Spec.assumption25_benchYAbsY_iff.mp h25, hC31⟩, h23, h25⟩, hJ, h22,
    fun _ => Spec.assumption23_benchYAbsY_iff, fun _ _ _ _ => Spec.assumption25_benchYAbsY_iff,
    fun k hk => ⟨(hfail k hk).1, fun b₁ b₂ _ _ => (hfail k hk).2 b₁ b₂⟩⟩

open Dissertation.WellPosedness.Enlarged LevyStochCalc.Driver ProbabilityTheory in
/-- **The hypotheses of the counterexample hold at the reported benchmark**: `T = 1`,
`ā = c̄ = Ḡ = 1/5` and `β₁ = β₂ = 1` meet the hypotheses of Remark D.2, and over a probability
space carrying a Lévy driver with `d = 1` and `ν = δ₀`, with the paper's filtration, the initial
datum `X₀ ∼ N(0, 1)` is `ℱ₀`-measurable and square integrable. -/
theorem rem_nodewise_counterexample_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)),
      HasLaw (fun ω => ξ₀ ω 0) (gaussianReal 0 1) P
      ∧ StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ ∧ MemLp ξ₀ 2 P
      ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 / 5
      ∧ (1 / 5 : ℝ) ^ 2 / 4 < (1 + 1 / 5) * 1 := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, N₀, hC, hlaw, hJ, h22, -⟩ :=
    sec4_hypotheses
  exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, ξ₀, hlaw, h22.initial_meas,
    h22.initial_memLp, one_pos, one_pos, zero_le_one, by norm_num, by norm_num⟩

open Dissertation.Aposteriori.Spec Dissertation.WellPosedness.Enlarged in
/-- Remark 3.2(ii), one null-set redefinition serves every grid and the continuous equation. -/
theorem rem_nodewise_redefine : PaperSpec.B.rem_nodewise_redefine.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ _ T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 _ h25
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
  have horig := originValues_iff_coeffOrigin.mp h22.origin
  refine ⟨S, hS, hS0, agreeOff_redefineOn C S G β₁ β₂, hI',
    convention31_of_forall_Ico hT (fun t ht => (hI' t ⟨ht.1, ht.2.le⟩).1)
      (fun t ht => (hI' t ⟨ht.1, ht.2.le⟩).2), fun X Y Z U => exists_congr fun γ => ?_⟩
  have e := paperWeakSolution_redefineOn_iff (D := D) (ℱ := enlJoint 𝒢₀ D h𝒢₀)
    (hℱW := isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
    (hℱN := isPoissonFiltration_enlJoint D h𝒢₀ hind₀) (ξ₀ := fun i ω => ξ₀ ω i) (X := X) (Y := Y)
    (Z := Z) (U := U) (γ := γ) (G := G) (β₁ := β₁) (β₂ := β₂) hT.le hS hS0
    (jointBorel_iff.mp hJ).1 horig hL
  exact ⟨fun h => ⟨e.mp h.toPaperWeakSolution, h.X_supE, h.Y_supE⟩,
    fun h => ⟨e.mpr h.toPaperWeakSolution, h.X_supE, h.Y_supE⟩⟩

open Dissertation.Aposteriori.Spec Dissertation.WellPosedness.Enlarged in
/-- Remark 3.2, the continuous model of the `y|y|` perturbation is that of the benchmark: the two
coefficient systems agree off the null set `{T/2}`. -/
theorem rem_nodewise_counterexample_model :
    PaperSpec.B.rem_nodewise_counterexample_model.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ hT hβ₁ hβ₂ hGbar hdet
    X Y Z U
  obtain ⟨-, hJ, h22, h23, -⟩ := Spec.benchYAbsY_fails_convention31
    (ℱ := enlJoint 𝒢₀ D h𝒢₀) (P := P) (ν := ν) (d := 1) (σ₀ := σ₀) (h₀ := h₀) (abar := abar)
    (cbar := cbar) (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) hT hβ₁ hβ₂ hGbar hdet
    (ξ₀ := 0) stronglyMeasurable_const MemLp.zero
  set C := benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀
  set C₀ := benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀
  have hS : MeasurableSet ({T / 2} : Set ℝ) := measurableSet_singleton _
  have hS0 : volume ({T / 2} : Set ℝ) = 0 := Real.volume_singleton
  have hagree : AgreeOff {T / 2} C₀ C :=
    { b := fun t ht θ μ => (benchYAbsYCoeffs_of_ne ht θ μ).1
      σ := fun t ht θ μ => (benchYAbsYCoeffs_of_ne ht θ μ).2.1
      h := fun t ht θ μ => (benchYAbsYCoeffs_of_ne ht θ μ).2.2.1
      f := fun t ht θ μ => (benchYAbsYCoeffs_of_ne ht θ μ).2.2.2
      g := rfl }
  have hL := lipInterior_iff_diagonalLipschitzH.mp h23.interior
  have hL₀ := lipInterior_iff_diagonalLipschitzH.mp
    (Spec.assumption23_benchYAbsY_iff.mp h23).interior
  have horig := originValues_iff_coeffOrigin.mp h22.origin
  have hmeas := (jointBorel_iff.mp hJ).1
  have hmeas₀ := (jointBorel_iff.mp (Spec.jointBorel_bench (G := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (ν := ν) (abar := abar) (cbar := cbar) (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀)
    (h₀ := h₀) T)).1
  refine exists_congr fun γ => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, hA⟩ := h.toPaperWeakSolution.toPaperWeakTuple.exists_paperAdmissible_of_coeffBorelW2
      hT.le hmeas₀ (coeffOrigin_bench T) hL₀
    exact ⟨Aposteriori.PaperWeakSolution.of_agreeOff hS0 hagree.symm
      (Aposteriori.PaperAdmissible.coeffProcMeas hA) h.toPaperWeakSolution, h.X_supE, h.Y_supE⟩
  · obtain ⟨_, hA⟩ := h.toPaperWeakSolution.toPaperWeakTuple.exists_paperAdmissible_of_coeffBorelW2
      hT.le hmeas horig hL
    exact ⟨Aposteriori.PaperWeakSolution.of_agreeOff hS0 hagree
      (Aposteriori.PaperAdmissible.coeffProcMeas hA) h.toPaperWeakSolution, h.X_supE, h.Y_supE⟩

end Dissertation.Acceptance.B
