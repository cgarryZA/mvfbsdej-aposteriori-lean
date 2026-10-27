/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8Sine
import APosteriori.BenchmarkSineIntegrand

/-!
# The sine-terminal benchmark of §6.1.3: proofs

## Main statements

* `APosteriori.Acceptance.sec8_sine_monotonicity` — the positive terminal slope gives
  Assumption 2.5 with `α = a − εk` and `β₁ = 0`.
* `APosteriori.Acceptance.sec8_sine_nonzero_M` — every exact discrete solution has a martingale
  of positive terminal energy.
* `APosteriori.Acceptance.sec8_sine_reference` — every exact discrete solution has the closed
  forms `Y = Ȳ`, `Z = Z̄` and `ΔM = ΔM̄`.
* `APosteriori.Acceptance.sec8_sine_printed_data` — at the printed data the noise is
  nondegenerate, Assumption 2.5 holds with `α = 2/5`, `β₁ = 0`, `β₂ = 1/2`, and the martingale of
  every exact discrete solution has positive terminal energy.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver

universe u v w

/-- §6.1.3, the monotonicity of the sine-terminal benchmark. -/
theorem sec8_sine_monotonicity : APosteriori.PaperSpec.sec8_sine_monotonicity.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ T β₂ a ε k σ₀ h₀ hε hk hα hβ₂
  refine ⟨fun x => ?_, Spec.sine_assumption25_of_nonneg hε hk hα hβ₂⟩
  nlinarith [Real.neg_one_le_cos (k * x), mul_nonneg hε hk]

/-- **The hypotheses of the monotonicity hold at the experiments' values** `a = 1`,
`ε = 3/10`, `k = 2`, `β₂ = 1/2`, with `α = a − εk = 2/5`. -/
theorem sec8_sine_monotonicity_hypotheses :
    (0 : ℝ) ≤ 3 / 10 ∧ (0 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 - 3 / 10 * 2 ∧ (0 : ℝ) < 1 / 2 := by
  norm_num

/-- §6.1.3, the martingale of the sine-terminal benchmark has positive terminal energy. -/
theorem sec8_sine_nonzero_M : APosteriori.PaperSpec.sec8_sine_nonzero_M.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T hT β₂ a ε k σ₀ h₀ N _ hτ Θ hε hk hnd hS hF
  refine HVecTuple.integral_M_last_sq_pos_of_sineCoeffs' hS hF hε hk ?_
  rcases hnd with h | h
  · exact Or.inl h
  · refine Or.inr fun hall => h ?_
    filter_upwards [hall, coeFn_lpCoord (0 : Fin 1) h₀] with e h1 h2
    rwa [h2] at h1

/-- Over a probability space carrying a Lévy driver with `d = 1` and `ν = δ₀`, with `𝒢₀ = ⊥` and
`T = 1`, at the printed `β₂ = 1/2`, `a = 1`, `ε = 3/10`, `k = 2`, `σ₀ = 2/5` and `h₀ = 3/10`, some
grid carries an exact discrete solution following the sine-terminal coefficients with initial
datum `0`. -/
private theorem exists_sine_printed_solution :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      Θ.IsScheme
      ∧ Θ.Follows (sineCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) 1 (3 / 10) 2
          (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (3 / 10)))) 1 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists.{0, 0} 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  have hα : (0 : ℝ) < 1 - |(3 / 10 : ℝ)| * |(2 : ℝ)| := by norm_num [abs_of_pos]
  have hβ₂ : (0 : ℝ) < 1 / 2 := by norm_num
  have hτ₀ := Spec.apostMesh_sine_pos (T := 1) zero_le_one hα hβ₂
    (max |(1 / 2 : ℝ)| (sineLipT 1 (3 / 10) 2))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (max |(1 / 2 : ℝ)| (sineLipT 1 (3 / 10) 2)) 1 (1 - |(3 / 10 : ℝ)| * |(2 : ℝ)|) 0 (1 / 2))
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hτ₀).trans hN
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs := ((one_div_lt hτ₀ hNpos).mp hN).le
  obtain ⟨Θ, hs, hf, -⟩ := Spec.wellPosed_two_sided_sine D bot_le hind₀ hτ hα hβ₂
    (σ₀ := EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5))
    (h₀ := Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (3 / 10)))
    (ξ₀ := fun _ => 0) stronglyMeasurable_const (memLp_const 0) hτs
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θ, hs, hf⟩

/-- **The hypotheses of the nonzero martingale hold at the printed data.** Over a probability
space carrying a Lévy driver with `d = 1` and `ν = δ₀`, with `𝒢₀ = ⊥` and `T = 1`, at
`β₂ = 1/2`, `a = 1`, `ε = 3/10`, `k = 2`, `σ₀ = 2/5` and `h₀ = 3/10`, some grid carries an exact
discrete solution, with initial datum `0`, following the sine-terminal coefficients. -/
theorem sec8_sine_nonzero_M_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      (3 / 10 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 0
      ∧ (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5 : ℝ)) (0, 0) ≠ 0
      ∧ Θ.IsScheme
      ∧ Θ.Follows (sineCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) 1 (3 / 10) 2
          (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (3 / 10)))) 1 := by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θ, hs, hf⟩ := exists_sine_printed_solution
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θ, by norm_num,
    two_ne_zero, by simp, hs, hf⟩

/-- §6.1.3, the exact discrete reference of the sine-terminal benchmark: every exact solution
has `Y = Ȳ`, `Z = Z̄` and `ΔM = ΔM̄`. -/
theorem sec8_sine_reference : APosteriori.PaperSpec.sec8_sine_reference.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T _ β₂ a ε k σ₀ h₀ N _ hτ Θ hS hF
  exact ⟨fun j => HVecTuple.Y_ae_eq_sineYbar_of_sineCoeffs hS hF j,
    fun i => HVecTuple.Z_ae_eq_sineZbar_of_sineCoeffs hS hF i,
    fun i => HVecTuple.dM_ae_eq_sineDMbar_of_sineCoeffs hS hF i⟩

/-- §6.1.3 at the printed data. -/
theorem sec8_sine_printed_data : APosteriori.PaperSpec.sec8_sine_printed_data.{u, v, w} := by
  intro E _ _ e₀ σ₀ h₀
  have hσ : σ₀ (0, 0) ≠ 0 := by simp [σ₀]
  have hα : (1 : ℝ) - 3 / 10 * 2 = 2 / 5 := by norm_num
  refine ⟨⟨by norm_num, hσ, hα, by norm_num⟩, ?_, ?_⟩
  · intro Ω mΩ ℱ P _
    have h := sec8_sine_monotonicity ℱ P (Measure.dirac e₀) 1 (1 / 2) 1 (3 / 10) 2 σ₀ h₀
      (by norm_num) zero_le_two (by norm_num) (by norm_num)
    rwa [hα] at h
  · intro Ω 𝒢₀ mΩ P _ D h𝒢₀ hind₀ N _ hτ Θ hS hF
    exact sec8_sine_nonzero_M 𝒢₀ (Measure.dirac e₀) P D h𝒢₀ hind₀ 1 one_pos (1 / 2) 1 (3 / 10) 2
      σ₀ h₀ N hτ Θ (by norm_num) two_ne_zero (Or.inl hσ) hS hF

/-- **The hypotheses of §6.1.3 at the printed data hold.** Over a probability space carrying a
Lévy driver with `d = 1` and the single mark `ν = δ₀`, with `𝒢₀ = ⊥` and `T = 1`, at
`β₂ = 1/2`, `a = 1`, `ε = 3/10`, `k = 2`, `σ₀ = 2/5` and `h₀ = 3/10`, some grid carries an exact
discrete solution, with initial datum `0`, following the sine-terminal coefficients. -/
theorem sec8_sine_printed_data_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      Θ.IsScheme
      ∧ Θ.Follows (sineCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) 1 (3 / 10) 2
          (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (3 / 10)))) 1 :=
  exists_sine_printed_solution

end APosteriori.Acceptance
