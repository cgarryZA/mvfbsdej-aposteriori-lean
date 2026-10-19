/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8ContMark
import Dissertation.Aposteriori.MarkProfileFeedback
import Dissertation.Aposteriori.InfMarkFeatures
import Dissertation.Aposteriori.HVecBenchmark
import Dissertation.Aposteriori.HVecEnlTheorems
import Dissertation.Acceptance.B.Sec8FullLaw
import LevyStochCalc.Poisson.CompensatedProfileMoments
import Dissertation.Aposteriori.BenchmarkInstances

/-!
# §8.1.4 of the a-posteriori paper: proofs

## Main statements

* `Dissertation.Acceptance.B.sec8_contmark_reference` — the affine relation and the exact jump
  integrand of the continuous-mark benchmark.
* `Dissertation.Acceptance.B.sec8_contmark_basis` — the cosine basis in `L²(Λ de)`, and
  `sec8_contmark_basis_hypotheses` — its hypothesis holds at `Λ = 1`.
* `Dissertation.Acceptance.B.sec8_contmark_isometry` — the compensated-Poisson isometry, and
  `sec8_contmark_isometry_hypotheses` — its hypotheses hold at `ν = de` on `[0, 1]` with `g = χ`.
* `Dissertation.Acceptance.B.sec8_contmark_reference_hypotheses` — the hypotheses hold at
  `Λ = 1` with `h = 1`, and `A > 0`, so the integrand is not zero.
-/

open MeasureTheory ProbabilityTheory Filter

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori LevyStochCalc.Driver

universe u w

/-- §8.1.4, the exact discrete reference of the continuous-mark benchmark. -/
theorem sec8_contmark_reference : PaperSpec.B.sec8_contmark_reference.{u, w} := by
  intro Ω 𝒢₀ mΩ ν _ P _ d D h𝒢₀ hind₀ T N _ hτ abar cbar Gbar β₁ β₂ h σ₀ h₀ A Θ hβ₁ hβ₂ hlast
    hrec hh hs hf
  exact HVecTuple.scalarBench_profile (χ := fun e => 1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e))
    hτ.le hβ₁ hβ₂ hlast hrec hh hs hf

/-- The measure `Λ de` on `[0, 1]` is finite. -/
theorem isFiniteMeasure_smul_restrict_Icc (Λ : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal Λ • volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

/-- §8.1.4, the cosine basis in `L²(Λ de)` and the off-profile directions. -/
theorem sec8_contmark_basis : PaperSpec.B.sec8_contmark_basis := by
  intro Λ hΛ
  haveI := isFiniteMeasure_smul_restrict_Icc Λ
  have hmem : ∀ j : ℕ, MemLp (cosBasis j) 2
      (ENNReal.ofReal Λ • volume.restrict (Set.Icc (0 : ℝ) 1)) := fun j =>
    MemLp.of_bound (continuous_cosBasis j).aestronglyMeasurable 2
      (ae_of_all _ fun e => by rw [Real.norm_eq_abs]; exact abs_cosBasis_le j e)
  have hgram : ∀ j k : ℕ, ∫ e, cosBasis j e * cosBasis k e
      ∂(ENNReal.ofReal Λ • volume.restrict (Set.Icc (0 : ℝ) 1)) = if j = k then Λ else 0 := by
    intro j k
    rw [integral_smul_measure, ENNReal.toReal_ofReal hΛ.le, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_cosBasis_mul]
    split_ifs <;> simp
  have hχ : ∀ e : ℝ, 1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e)
      = cosBasis 0 e + 1 / 2 * cosBasis 1 e := fun e => by
    simp only [cosBasis, ↓reduceIte, one_ne_zero, Nat.cast_one, one_mul]
    ring
  refine ⟨hmem, hgram, hχ, fun j hj => ?_⟩
  simp_rw [hχ, mul_add]
  have hi0 : Integrable (fun e => cosBasis j e * cosBasis 0 e)
      (ENNReal.ofReal Λ • volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (hmem j).integrable_mul (hmem 0)
  have hi1 : Integrable (fun e => cosBasis j e * (1 / 2 * cosBasis 1 e))
      (ENNReal.ofReal Λ • volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine (((hmem j).integrable_mul (hmem 1)).const_mul (1 / 2)).congr
      (ae_of_all _ fun e => ?_)
    simp only [Pi.mul_apply]
    ring
  rw [integral_add hi0 hi1, hgram, if_neg (by omega)]
  simp_rw [show ∀ e, cosBasis j e * (1 / 2 * cosBasis 1 e) = 1 / 2 * (cosBasis j e * cosBasis 1 e)
    from fun e => by ring]
  rw [integral_const_mul, hgram, if_neg (by omega)]
  ring

/-- **The hypothesis of the basis statement holds at the printed `Λ = 1`.** -/
theorem sec8_contmark_basis_hypotheses : (0 : ℝ) < 1 := one_pos

/-- **The hypotheses of §8.1.4 hold at the printed `Λ = 1`.** With `ν = de` on `[0, 1]` and the
jump floor `h₀ = χ ∈ L²(ν)` (`h = 1`), for some number `N` of steps the linear benchmark of
`exists_scalarBench_solution` has an exact discrete solution, the scalar Riccati recursion at
`τ = 1/N`, `β₁ = β₂ = 1` has a solution, and that solution is positive, so the integrand
`A_{i+1} χ / (1 + A_{i+1})` is not zero. -/
theorem sec8_contmark_reference_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (volume.restrict (Set.Icc (0 : ℝ) 1)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
      (A : Fin (N + 1) → ℝ) (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      A (Fin.last N) = 1
      ∧ (∀ i : Fin N, A i.castSucc = (A i.succ + 1 / N * 1) / (1 + 1 / N * 1 * A i.succ))
      ∧ (∀ᵐ e ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          h₀ e 0 = 1 * (1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e)))
      ∧ Θ.IsScheme
      ∧ Θ.Follows (benchCoeffs (volume.restrict (Set.Icc (0 : ℝ) 1))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) 1)
          h₀) 1
      ∧ ∀ k, 0 < A k := by
  set χ : ℝ → ℝ := fun e => 1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e) with hχ
  have hχc : Continuous χ := by fun_prop
  have hmem : MemLp (fun e => χ e • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 2
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine MemLp.of_bound (hχc.smul continuous_const).aestronglyMeasurable 2
      (ae_of_all _ fun e => ?_)
    have hn : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hc := Real.abs_cos_le_one (Real.pi * e)
    calc |χ e| ≤ |1| + |Real.sqrt 2 / 2 * Real.cos (Real.pi * e)| := abs_add_le _ _
      _ ≤ 2 := by
        rw [abs_one, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2)]
        nlinarith [abs_nonneg (Real.cos (Real.pi * e))]
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θ, hs, hf⟩ :=
    exists_scalarBench_solution (volume.restrict (Set.Icc (0 : ℝ) 1)) hmem.toLp
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, hmem.toLp,
    fullRicRec (1 / N) 1 1 N, Θ, ?_, fun i => ?_, ?_, hs, hf,
    fullRicRec_pos hτ.le zero_le_one zero_le_one⟩
  · rw [fullRicRec, Fin.reverseInduction_last]
  · simp only [fullRicRec, Fin.reverseInduction_castSucc]
  · filter_upwards [hmem.coeFn_toLp] with e he
    rw [he, one_mul]
    simp [hχ]

/-- §8.1.4, the compensated-Poisson isometry. -/
theorem sec8_contmark_isometry : PaperSpec.B.sec8_contmark_isometry.{u, w} := by
  intro Ω _ ν _ P _ d D T N hT i g hg
  have hτ : 0 ≤ T / N := div_nonneg hT (Nat.cast_nonneg N)
  rw [LevyStochCalc.Poisson.integral_compensatedProfile_sq D.N hg
    (mul_nonneg (Nat.cast_nonneg _) hτ) (mul_le_mul_of_nonneg_right (by linarith) hτ)]
  ring

/-- **The hypotheses of the isometry hold at the printed `Λ = 1` with the profile `g = χ`:** `T = 1`
and `χ ∈ L²(de)` on `[0, 1]`. -/
theorem sec8_contmark_isometry_hypotheses :
    (0 : ℝ) ≤ 1 ∧ MemLp (fun e : ℝ => 1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e)) 2
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨zero_le_one, MemLp.of_bound (by fun_prop) 2 (ae_of_all _ fun e => ?_)⟩
  rw [Real.norm_eq_abs]
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  calc |1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e)|
      ≤ |1| + |Real.sqrt 2 / 2 * Real.cos (Real.pi * e)| := abs_add_le _ _
    _ ≤ 2 := by
      rw [abs_one, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2)]
      nlinarith [abs_nonneg (Real.cos (Real.pi * e)), Real.abs_cos_le_one (Real.pi * e)]

end Dissertation.Acceptance.B
