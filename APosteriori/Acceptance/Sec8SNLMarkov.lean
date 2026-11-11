/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8SNLMarkov
import APosteriori.BenchmarkSNLMarkov
import APosteriori.Acceptance.Sec3

/-!
# The Markov form of the exact solution of the state-nonlinear benchmark: proofs

## Main statements

* `APosteriori.Acceptance.sec8_snl_markov` — every exact discrete solution has `Yᵢ = vᵢ(Xᵢ)`.
* `APosteriori.Acceptance.sec8_snl_markov_hypotheses` — at the printed `σ₀ = h₀ = ½`, `ν(E) = 1`,
  `T = 1` and `X₀ ∼ N(0, 1)`, on some grid, an exact discrete solution and the value recursion
  exist.
-/

open MeasureTheory ProbabilityTheory LevyStochCalc.Driver

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec APosteriori
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System APosteriori.Spec
        APosteriori.CoupledFBSDEJ

universe u v w

/-- §6.2.5: the Markov form of every exact discrete solution of the state-nonlinear benchmark. -/
theorem sec8_snl_markov : APosteriori.PaperSpec.sec8_snl_markov.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T N _ hτ σ₀ h₀ vv Θ hlast hrec hS hF k
  exact HVecTuple.Y_ae_eq_of_snlCoeffs hS hF hlast hrec k

/-- **The hypotheses of `sec8_snl_markov` hold at the printed data**: over a probability space
carrying a Lévy driver with `d = 1` and `ν = δ₀` on `ℝ` (`ν(E) = 1`), with an independent initial
datum of law `N(0, 1)` generating `𝒢₀`, on some grid of the horizon `T = 1` there is an exact
discrete solution of the state-nonlinear benchmark at `σ₀ = h₀ = ½` started at that datum,
together with the value recursion. -/
theorem sec8_snl_markov_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (N : ℕ) (_ : NeZero N) (hτ : 0 < (1 : ℝ) / N) (vv : Fin (N + 1) → ℝ → ℝ)
      (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
      vv (Fin.last N) = snlF
      ∧ (∀ (i : Fin N) (x : ℝ), vv i.castSucc x
        = snlH (1 / 2) (1 / 2) (1 / N) ((Measure.dirac (0 : ℝ)).real Set.univ) (vv i.succ)
            (x - 1 / N * Real.tanh (vv i.castSucc x)) + 1 / N * snlF x)
      ∧ Θ.IsScheme ∧ Θ.Follows (snlCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) (1 / 2)) 1
      ∧ HasLaw ((Θ.fwd 0).X 0) (gaussianReal 0 1) P
      ∧ (Measure.dirac (0 : ℝ)).real Set.univ = 1 := by
  obtain ⟨Ω, _, P, _, D, ξ, hξm, hξlaw, hind⟩ :
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) (X₀ : Ω → ℝ),
        Measurable X₀ ∧ HasLaw X₀ (gaussianReal 0 1) P ∧
          Indep (MeasurableSpace.comap X₀ inferInstance) (⨆ t, D.filtration t) P :=
    LevyDriver.exists_gaussianInitial 1 ℝ (Measure.dirac (0 : ℝ)) 0 1
  have h𝒢₀ : MeasurableSpace.comap ξ inferInstance ≤ ‹MeasurableSpace Ω› := hξm.comap_le
  have hξ𝒢 : StronglyMeasurable[MeasurableSpace.comap ξ inferInstance] ξ :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hξ2 : MemLp ξ 2 P := by
    have h := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2
    rw [← hξlaw.map_eq] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id hξm.aemeasurable).mp h
  let ξ₀ : Ω → EuclideanSpace ℝ (Fin 1) := fun ω => ξ ω • EuclideanSpace.single 0 1
  have hξ₀m : StronglyMeasurable[MVFBSDEJ.WellPosedness.Enlarged.enlJoint
      (MeasurableSpace.comap ξ inferInstance) D h𝒢₀ 0] ξ₀ :=
    (hξ𝒢.smul_const _).mono
      (MVFBSDEJ.WellPosedness.Enlarged.le_enlJoint_zero (D := D) (h𝒢₀ := h𝒢₀))
  have hξ₀2 : MemLp ξ₀ 2 P := by
    have e : ξ₀ = ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) ∘ ξ := by
      funext ω
      simp [ξ₀, ContinuousLinearMap.smulRight_apply]
    rw [e]
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp_memLp' hξ2
  obtain ⟨hJ, h22, h23, h25, h31, -, -⟩ := snl_assumptions
    (ℱ := MVFBSDEJ.WellPosedness.Enlarged.enlJoint (MeasurableSpace.comap ξ inferInstance) D
      h𝒢₀) (P := P) (ν := Measure.dirac (0 : ℝ)) (σ₀ := 1 / 2) (h₀ := 1 / 2) one_pos hξ₀m hξ₀2
  obtain ⟨τ₀, hτ₀, hwp⟩ := thm_wp.{0, 0, 0} (MeasurableSpace.comap ξ inferInstance)
    (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind one_pos one_pos 1 one_pos _ _ _ _ 1 _ ξ₀ hJ h22
    h23 MVFBSDEJ.WellPosedness.System.rank_one_eq_min h25
  obtain ⟨N, hN'⟩ := exists_nat_gt (1 / τ₀)
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hτ₀).trans hN'
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs : (1 : ℝ) / N < τ₀ := (one_div_lt hτ₀ hNpos).mp hN'
  obtain ⟨Θ, hs, hf, h0, -⟩ := hwp N hτ (h31 N) hτs
  refine ⟨Ω, MeasurableSpace.comap ξ inferInstance, inferInstance, P, inferInstance, D, h𝒢₀,
    hind, N, inferInstance, hτ, snlVal (1 / 2) (1 / 2) (1 / N)
      ((Measure.dirac (0 : ℝ)).real Set.univ) N, Θ, snlVal_last N, snlVal_rec hτ N, hs, hf,
    hξlaw.congr ?_, by simp⟩
  filter_upwards [h0 0] with ω hω
  rw [hω]
  simp [ξ₀]

end APosteriori.Acceptance
