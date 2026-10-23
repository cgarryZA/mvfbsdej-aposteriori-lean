/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8Completed
import APosteriori.InfMarkFeatures
import APosteriori.EnlGridDrivers

/-!
# Section 6 of the a-posteriori paper: Remark 6.1 for covariance-completed increments, proofs

## Main statements

* `APosteriori.Acceptance.rem_exact_effectivity_completed` — Remark 6.1, `Dπ = A` and
  `Eπ = (1 + β₁²) A`, for increments with the increment isometries on a subspace `V ⊆ L²(ν)`.
* `APosteriori.Acceptance.rem_exact_effectivity_completed_hypotheses` — the hypotheses hold on
  the feature span `V_4 = span{q₀, …, q₃} ⊆ L²(ν_∞)` of §6.1.5, `Λ = 1`, with a nonzero
  perturbation of the jump integrand along `q₀`.
-/

open MeasureTheory ProbabilityTheory Filter WithLp

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver

universe u v

/-- Remark 6.1 for covariance-completed increments. -/
theorem rem_exact_effectivity_completed :
    APosteriori.PaperSpec.rem_exact_effectivity_completed.{u, v} := by
  intro Ω mΩ P _ E _ ν V N _ D abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Θπ Θ hπ hfπ hξ hX hY hM
  exact Θ.Dpi_scalarBenchEpi hπ hfπ hX hY hM hξ

/-- **The hypotheses of `rem_exact_effectivity_completed` hold on the feature span of §6.1.5,
with a nonzero perturbation.** For `ν_∞(de) = e⁻² de` on `(0, 1]` (`Λ = 1`) and the feature span
`V_4 = span{q₀, q₁, q₂, q₃} ⊆ L²(ν_∞)`, the increments of a Lévy driver with intensity `ν_∞` on
the cell `(0, 1]`, restricted to the integrands in `ℝ ⊕₂ V_4`, are grid drivers on `ℝ ⊕₂ V_4`
(`N = 1`, `τ = 1`). The zero tuple solves the scheme of the scalar linear benchmark with
`ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = 0`, `h₀ = 0` from `ξ₀ = 0`, and the candidate whose
jump integrand is shifted by `q₀` has its states and martingale and the perturbation energy
`A = ‖q₀‖²_{L²(ν_∞)} = 1`. -/
theorem rem_exact_effectivity_completed_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (N : ℕ)
      (_ : NeZero N)
      (D : HGridDrivers P N (WithLp 2 (EuclideanSpace ℝ (Fin 1)
        × Submodule.span ℝ (Set.range fun j : Fin 4 =>
          MemLp.toLp (weightedFeature j) (memLp_weightedFeature 1 j)))))
      (Θπ : HVecTuple D 1 1) (Θ : HVecCand D 1 1),
      Θπ.IsScheme ∧ Θπ.FollowsScalarBench 0 (1 / 5) (1 / 5) 1 1 0 0
      ∧ (Θπ.fwd 0).X 0 =ᵐ[P] (fun _ => (0 : ℝ))
      ∧ (∀ k, Θ.X 0 k =ᵐ[P] (Θπ.fwd 0).X k) ∧ (∀ k, Θ.Y 0 k =ᵐ[P] (Θπ.bwd 0).Y k)
      ∧ (∀ k, Θ.M 0 k =ᵐ[P] (Θπ.bwd 0).M k)
      ∧ 0 < ∑ i, D.τ * ∫ ω, ‖Θ.Z 0 i ω - (Θπ.bwd 0).Z i ω‖ ^ 2 ∂P := by
  set V : Submodule ℝ (Lp ℝ 2 (nuInf 1)) := Submodule.span ℝ (Set.range fun j : Fin 4 =>
    MemLp.toLp (weightedFeature j) (memLp_weightedFeature 1 j))
  obtain ⟨Ω, _, P, _, ⟨L⟩⟩ := LevyDriver.exists 1 ℝ (nuInf 1)
  let L' : LevyDriver.{0, 0, 0} P 1 (nuInf 1) := L
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, L'.filtration t) P := indep_bot_left _
  set D : HGridDrivers P 1 (WithLp 2 (EuclideanSpace ℝ (Fin 1) × V)) :=
    (levyL2GridDriversEnl ⊥ L' bot_le hind₀ one_pos 1).restrict (prodSubmoduleₗᵢ 1 V) with hD
  let Θπ : HVecTuple D 1 1 := ⟨fun _ => HForwardData.zero, fun _ => HBackwardData.zero⟩
  have hq : MemLp.toLp (weightedFeature 0) (memLp_weightedFeature 1 0) ∈ V :=
    Submodule.subset_span ⟨0, rfl⟩
  set ζ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × V) := toLp 2 (0, ⟨_, hq⟩)
  refine ⟨Ω, inferInstance, P, inferInstance, 1, inferInstance, D, Θπ,
    Θπ.cand.shiftZ fun _ => ζ, ⟨fun _ => HForwardData.isScheme_zero,
      fun _ => HBackwardData.isScheme_zero⟩, ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩,
    EventuallyEq.rfl, fun _ => EventuallyEq.rfl, fun _ => EventuallyEq.rfl,
    fun _ => EventuallyEq.rfl, ?_⟩
  · funext ω
    simp [Θπ, HForwardData.zero, HBackwardData.zero]
  · funext ω
    change (0 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × V)) = _
    rw [HVecCand.scalarBench_s_eq]
    simp only [Θπ, HBackwardData.zero, Pi.zero_apply, smul_zero, sub_zero, Prod.mk_zero_zero,
      WithLp.toLp_zero]
  · funext ω
    simp [Θπ, HForwardData.zero, HBackwardData.zero]
  · funext ω
    simp [Θπ, HForwardData.zero, HBackwardData.zero]
  · have e := Θπ.cand.sum_integral_norm_shiftZ_sub fun _ => ζ
    simp only [Fin.sum_univ_one] at e
    change ∑ i, D.τ * ∫ ω, ‖(Θπ.cand.shiftZ fun _ => ζ).Z 0 i ω - Θπ.cand.Z 0 i ω‖ ^ 2 ∂P > 0
    rw [Fin.sum_univ_one, e, prod_norm_sq_eq_of_L2]
    have hn : ‖(ζ.snd : Lp ℝ 2 (nuInf 1))‖ ^ 2 = 1 := by
      change ‖MemLp.toLp (weightedFeature 0) (memLp_weightedFeature 1 0)‖ ^ 2 = 1
      rw [OneStep.norm_toLp_sq]
      simpa [pow_two] using integral_weightedFeature_mul (Λ := 1) zero_le_one 0 0
    have hn' : ‖ζ.snd‖ ^ 2 = 1 := hn
    rw [hn']
    simp [hD, ζ]

end APosteriori.Acceptance
