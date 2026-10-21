/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8InfMark
import APosteriori.InfMarkEnergy
import APosteriori.Acceptance.Sec8ContMark

/-!
# §8.1.5 of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.sec8_infmark_completion` — the completion with the cell covariance
  `τ Σ(η)`.
* `APosteriori.Acceptance.sec8_infmark_completion_hypotheses` — its hypotheses hold, with
  `Σ(η)₀₀ = Λ η > 0`.
* `APosteriori.Acceptance.sec8_infmark_measure`, `sec8_infmark_gram`, `sec8_infmark_cov`,
  `sec8_infmark_offprofile` — the moments of `ν`, the Gram matrix `Λ I`, `Σ(η) = O(η)` and the
  off-profile ratio.
* `APosteriori.Acceptance.sec8_infmark_integrand` — the exact jump integrand lies in
  `span{q₀, q₁}`, and `sec8_infmark_integrand_hypotheses` — its hypotheses hold at `Λ = 1`.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver

universe u w

/-- §8.1.5, the Gaussian completion with the cell covariance `τ Σ(η)`. -/
theorem sec8_infmark_completion : APosteriori.PaperSpec.sec8_infmark_completion.{u} := by
  intro Ω mΩ P _ τ Λ η hτ hΛ hη hη1 L W G hL hLm hW hWm hGm hlaw m hm hL0 hLL hWL hind a b ha
    hb haE hbE
  have hC : (τ • markGram (nuInf Λ) (Set.Ioc 0 η) 4).PosSemidef :=
    (posSemidef_markGram Λ _ 4).smul hτ.le
  obtain ⟨h1, h2, h3⟩ := completion_condExp_sum_of_memLp
    (A := τ • markGram (nuInf Λ) (Set.Ioi η) 4) hL hLm hW hWm hGm hlaw hC hm hL0
    (fun j k => hLL j k) hWL hind ha hb (memLp_of_integrable_energy hm hΛ ha haE)
    (memLp_of_integrable_energy hm hΛ hb hbE)
  refine ⟨h1, h2, ?_⟩
  filter_upwards [h3] with ω h
  rw [h, integral_sum_mul_sum, markGram_univ_eq_add hη.le, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### A product of two Gaussian laws -/

/-- **The hypotheses of the completion hold, with a nondegenerate completion.** At
`τ = 1/2`, `Λ = 1`, `η = 1/4`, on the product of the Gaussian laws `N(0, τ Γ(η))` and
`N(0, τ Σ(η))` with `m = ⊥` and `W = 0`, and `Σ(η)₀₀ = Λ η = 1/4 > 0`. -/
theorem sec8_infmark_completion_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (L : Fin 4 → Ω → ℝ) (W : Ω → ℝ) (G : Ω → EuclideanSpace ℝ (Fin 4)),
      (∀ j, MemLp (L j) 2 P) ∧ (∀ j, Measurable (L j)) ∧ MemLp W 2 P ∧ Measurable W
      ∧ Measurable G
      ∧ P.map G = multivariateGaussian 0 ((1 / 2 : ℝ) • markGram (nuInf 1) (Set.Ioc 0 (1 / 4)) 4)
      ∧ (∀ j, P[L j | ⊥] =ᵐ[P] 0)
      ∧ (∀ j k, P[fun ω => L j ω * L k ω | ⊥] =ᵐ[P]
          fun _ => 1 / 2 * markGram (nuInf 1) (Set.Ioi (1 / 4)) 4 j k)
      ∧ (∀ j, P[fun ω => W ω * L j ω | ⊥] =ᵐ[P] 0)
      ∧ Indep (MeasurableSpace.comap G inferInstance)
          (⊥ ⊔ (⨆ j, MeasurableSpace.comap (L j) inferInstance)
            ⊔ MeasurableSpace.comap W inferInstance) P
      ∧ markGram (nuInf 1) (Set.Ioc 0 (1 / 4)) 4 0 0 = 1 / 4 := by
  have hΓ : ((1 / 2 : ℝ) • markGram (nuInf 1) (Set.Ioi (1 / 4)) 4).PosSemidef :=
    (posSemidef_markGram 1 _ 4).smul (by norm_num)
  obtain ⟨hL, hmap, hL0, hLL, hWL, hind⟩ := prodGaussian_completion
    (C := (1 / 2 : ℝ) • markGram (nuInf 1) (Set.Ioc 0 (1 / 4)) 4) hΓ
  refine ⟨EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), inferInstance,
    (multivariateGaussian 0 ((1 / 2 : ℝ) • markGram (nuInf 1) (Set.Ioi (1 / 4)) 4)).prod
      (multivariateGaussian 0 ((1 / 2 : ℝ) • markGram (nuInf 1) (Set.Ioc 0 (1 / 4)) 4)),
    inferInstance, fun j ω => ω.1 j, fun _ => 0, Prod.snd, hL,
    fun j => by fun_prop, memLp_const 0, measurable_const, measurable_snd, hmap, hL0,
    fun j k => hLL j k, hWL, hind, ?_⟩
  rw [markGram_zero_zero_Ioc zero_le_one (by norm_num) (by norm_num) 3]
  norm_num

/-- §8.1.5, the moments of the Lévy measure. -/
theorem sec8_infmark_measure : APosteriori.PaperSpec.sec8_infmark_measure := fun _ hΛ =>
  ⟨nuInf_univ hΛ, lintegral_ofReal_nuInf hΛ, lintegral_ofReal_sq_nuInf hΛ.le,
    withDensity_sq_nuInf hΛ.le, fun _ hf => lintegral_enorm_mul_sq_nuInf hf⟩

/-- §8.1.5, the Gram matrix of the weighted features. -/
theorem sec8_infmark_gram : APosteriori.PaperSpec.sec8_infmark_gram := fun Λ hΛ j k =>
  ⟨memLp_weightedFeature Λ j, integral_weightedFeature_mul hΛ.le j k⟩

/-- §8.1.5, the size of the small-jump covariance. -/
theorem sec8_infmark_cov : APosteriori.PaperSpec.sec8_infmark_cov := fun _ hΛ _ hη hη1 j k =>
  abs_setIntegral_Ioc_weightedFeature_mul_le hΛ.le hη hη1 j k

/-- §8.1.5, the off-profile ratio under truncation-only scoring. -/
theorem sec8_infmark_offprofile : APosteriori.PaperSpec.sec8_infmark_offprofile.{u} := by
  intro Ω _ P Λ η hΛ hη hη1 j N τ a σjj S Dfull Dtrunc hσ hS hfull htrunc
  have hΓ := setIntegral_Ioi_weightedFeature_sq hΛ.le hη j
  have hpos := setIntegral_Ioi_weightedFeature_sq_pos hΛ hη hη1 j
  rw [hΓ, ← hσ] at hpos
  have hq : ∫ e, weightedFeature j e ^ 2 ∂nuInf Λ = Λ := by
    simp only [sq]
    rw [integral_weightedFeature_mul hΛ.le, if_pos rfl]
  have hfull' : Dfull = Λ * S := by
    have h := sum_integral_setIntegral_mul_weightedFeature_sq (Λ := Λ) P Set.univ j τ a
    simp only [Measure.restrict_univ] at h
    rw [hfull, h, hq, hS]
  have htrunc' : Dtrunc = (Λ - σjj) * S := by
    rw [htrunc, sum_integral_setIntegral_mul_weightedFeature_sq P (Set.Ioi η) j τ a, hΓ, ← hσ,
      hS]
  have hσ0 : 0 ≤ σjj := by
    rw [hσ]
    exact setIntegral_nonneg measurableSet_Ioc fun e _ => sq_nonneg _
  refine ⟨hfull', htrunc', hpos, fun Epi => ?_, ?_, fun h4 => ?_⟩
  · rw [hfull', htrunc', mul_div_assoc', ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
  · rw [one_le_div hpos]
    linarith
  · have hσle : σjj ≤ 2 * Λ * η := by
      have h := abs_setIntegral_Ioc_weightedFeature_mul_le hΛ.le hη hη1.le j j
      rw [hσ]
      simp only [sq]
      exact (le_abs_self _).trans h
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg (sub_nonneg.2 hσle) (by linarith : (0 : ℝ) ≤ 1 + 4 * η),
      mul_nonneg (mul_nonneg hΛ.le hη) (by linarith : (0 : ℝ) ≤ 1 - 4 * η)]

/-- **The hypotheses of the moment and Gram statements hold at the printed `Λ = 1`.** -/
theorem sec8_infmark_Lambda_hypotheses : (0 : ℝ) < 1 := one_pos

/-- **The hypotheses of the covariance bound hold at the printed `Λ = 1`, `η = 10⁻³`.** -/
theorem sec8_infmark_cov_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 1000 ∧ (1 / 1000 : ℝ) ≤ 1 := by
  norm_num

/-- **The hypotheses of the off-profile statement hold at the printed `Λ = 1`, `η = 10⁻³`**, and
the coefficient `a ≡ 1` on one step of length `1` over a one-point probability space has
`S = ∑ᵢ τ E aᵢ² = 1 > 0`, so the two energies are `Λ S` and `(Λ − Σ(η)ⱼⱼ) S` with `S ≠ 0`. -/
theorem sec8_infmark_offprofile_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 1000 ∧ (1 / 1000 : ℝ) < 1 ∧ (1 / 1000 : ℝ) ≤ 1 / 4
      ∧ 0 < ∑ _i : Fin 1, (1 : ℝ) * ∫ _ω, (1 : ℝ) ^ 2 ∂(Measure.dirac ()) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp

/-- §8.1.5, the exact jump integrand at infinite activity. -/
theorem sec8_infmark_integrand : APosteriori.PaperSpec.sec8_infmark_integrand.{u, w} := by
  intro Ω 𝒢₀ mΩ Λ hΛ P _ d D h𝒢₀ hind₀ T N _ hτ abar cbar Gbar β₁ β₂ h σ₀ h₀ A Θ hβ₁ hβ₂ hlast
    hrec hh hs hf
  obtain ⟨h1, h2⟩ := HVecTuple.scalarBench_profile
    (χ := fun e => e * (1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e))) hτ.le hβ₁ hβ₂ hlast hrec
    hh hs hf
  refine ⟨h1, fun i => ?_⟩
  filter_upwards [h2 i] with ω hω
  filter_upwards [hω] with e he
  refine ⟨he, ?_⟩
  rw [he]
  simp only [weightedFeature, cosBasis, ↓reduceIte, one_ne_zero, Nat.cast_one, one_mul]
  ring

/-- **The hypotheses of the infinite-activity integrand hold at the printed `Λ = 1`.** With the
jump floor `h₀ = χ_∞ ∈ L²(ν_∞)` (`h0Inf`, `h = 1`), for some number `N` of steps the linear
benchmark of `exists_scalarBench_solution` over `ν_∞` has an exact discrete solution, the scalar
Riccati recursion at `τ = 1/N`, `β₁ = β₂ = 1` has a solution, and that solution is positive, so
the integrand is not zero. -/
theorem sec8_infmark_integrand_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (nuInf 1))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (A : Fin (N + 1) → ℝ)
      (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      A (Fin.last N) = 1
      ∧ (∀ i : Fin N, A i.castSucc = (A i.succ + 1 / N * 1) / (1 + 1 / N * 1 * A i.succ))
      ∧ (∀ᵐ e ∂nuInf 1, h0Inf 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) e 0
          = 1 * (e * (1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e))))
      ∧ Θ.IsScheme
      ∧ Θ.Follows (benchCoeffs (nuInf 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1
          (EuclideanSpace.single (0, 0) 1) (h0Inf 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))
          1
      ∧ ∀ k, 0 < A k := by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θ, hs, hf⟩ :=
    exists_scalarBench_solution (nuInf 1) (h0Inf 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ,
    fullRicRec (1 / N) 1 1 N, Θ, ?_, fun i => ?_, ?_, hs, hf,
    fullRicRec_pos hτ.le zero_le_one zero_le_one⟩
  · rw [fullRicRec, Fin.reverseInduction_last]
  · simp only [fullRicRec, Fin.reverseInduction_castSucc]
  · filter_upwards [coeFn_h0Inf 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))] with e he
    rw [he, one_mul]
    simp [chiInf]

end APosteriori.Acceptance
