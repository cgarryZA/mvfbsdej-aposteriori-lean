/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8NIGFields
import APosteriori.MarkProfileFields
import APosteriori.BenchmarkMarkInstance
import APosteriori.FullRicRec
import APosteriori.ScalarRiccatiMat
import APosteriori.Acceptance.Sec8NIG

/-!
# The evaluated fields at the NIG profile, §6.1.6 of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.sec8_nig_fields` — the affine relation and the evaluated fields
  `hᵢ(j, e) = γᵢ a_j e`, `Uᵢ(j, e) = uᵢ a_j e` at the NIG profile.
* `APosteriori.Acceptance.sec8_nig_fields_hypotheses` — its hypotheses hold over the NIG measure
  `NIG(1, 1)` with the jump floor `½ χ_NIG`, which is not zero, and a positive Riccati recursion.
* `APosteriori.Acceptance.sec8_riccati_nig_hypotheses` — the hypotheses of the §6.1.1 statements
  hold over the same marks and jump floor, with the matrix Riccati recursion.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver
open APosteriori.PaperSpec (nigMeasure)

universe u w

/-- §6.1.6, the evaluated fields at the NIG profile. -/
theorem sec8_nig_fields : APosteriori.PaperSpec.sec8_nig_fields.{u, w} := by
  intro Ω 𝒢₀ mΩ ν₀ _ P _ d D h𝒢₀ hind₀ T N _ hτ abar cbar Gbar β₁ β₂ h σ₀ h₀ A Θ hβ₁ hβ₂ hlast
    hrec hh hs hf
  exact ⟨(HVecTuple.scalarBench_profile
      (χ := fun p : Fin 4 × ℝ => (![1, 0.7, 0.4, 0] : Fin 4 → ℝ) p.1 / Real.sqrt 1.65 * p.2)
      hτ.le hβ₁ hβ₂ hlast hrec hh hs hf).1,
    HVecTuple.scalarBench_fields
      (χ := fun p : Fin 4 × ℝ => (![1, 0.7, 0.4, 0] : Fin 4 → ℝ) p.1 / Real.sqrt 1.65 * p.2)
      hτ.le hβ₁ hβ₂ hlast hrec hh hs hf⟩

/-- The NIG measure `NIG(1, 1)` is σ-finite. -/
theorem sigmaFinite_nigMeasure_one : SigmaFinite (nigMeasure 1 1) :=
  (sec8_nig_moments 1 1 one_pos one_pos).1

/-- **The jump floor `½ χ_NIG` over `count ⊗ NIG(1, 1)`.** The function
`(j, e) ↦ ½ a_j e`, `a = (1, 0.7, 0.4, 0)/√1.65`, is square integrable for `count ⊗ NIG(1, 1)` on
`Fin 4 × ℝ` and not almost everywhere zero. -/
theorem memLp_half_chiNIG :
    MemLp (fun p : Fin 4 × ℝ => (1 / 2 * ((![1, 0.7, 0.4, 0] : Fin 4 → ℝ) p.1 / Real.sqrt 1.65
        * p.2)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 2
      ((Measure.count : Measure (Fin 4)).prod (nigMeasure 1 1))
    ∧ ¬ ∀ᵐ p ∂(Measure.count : Measure (Fin 4)).prod (nigMeasure 1 1),
      (![1, 0.7, 0.4, 0] : Fin 4 → ℝ) p.1 / Real.sqrt 1.65 * p.2 = 0 := by
  haveI := sigmaFinite_nigMeasure_one
  set ν := (Measure.count : Measure (Fin 4)).prod (nigMeasure 1 1) with hν
  set a : Fin 4 → ℝ := fun j => (![1, 0.7, 0.4, 0] : Fin 4 → ℝ) j / Real.sqrt 1.65 with ha
  have hs : 1 ≤ Real.sqrt 1.65 := Real.one_le_sqrt.mpr (by norm_num)
  have hspos : 0 < Real.sqrt 1.65 := lt_of_lt_of_le one_pos hs
  have hc : ∀ j, |(![1, 0.7, 0.4, 0] : Fin 4 → ℝ) j| ≤ 1 := fun j => by
    fin_cases j <;> norm_num
  have ha1 : ∀ j, |a j| ≤ 1 := fun j => by
    simp only [ha, abs_div, abs_of_pos hspos]
    exact (div_le_one hspos).mpr ((hc j).trans hs)
  have hl : ∫⁻ p, ENNReal.ofReal (p.2 ^ 2) ∂ν = ((4 : ℕ) : ℝ≥0∞) :=
    ((sec8_nig_types 1 one_pos).1 4 (by norm_num)).2.1
  have hsnd : MemLp (fun p : Fin 4 × ℝ => p.2) 2 ν := by
    refine (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr
      ⟨(measurable_snd.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal
          (ae_of_all _ fun p : Fin 4 × ℝ => sq_nonneg p.2)).mpr ?_⟩
    rw [hl]
    exact ENNReal.natCast_lt_top 4
  have hχ : MemLp (fun p : Fin 4 × ℝ => a p.1 * p.2) 2 ν := by
    refine hsnd.of_le
      (((measurable_of_countable a).comp measurable_fst).mul measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha1 p.1)
  refine ⟨(ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp_memLp' (hχ.const_mul (1 / 2)), ?_⟩
  intro hz
  obtain ⟨-, h0, huniv, -⟩ := sec8_nig_moments 1 1 one_pos one_pos
  have hcompl : nigMeasure 1 1 ({0}ᶜ : Set ℝ) = ⊤ := by
    rw [measure_compl (measurableSet_singleton 0) (by rw [h0]; exact ENNReal.zero_ne_top), huniv,
      h0, tsub_zero]
  have hS : ν ({(0 : Fin 4)} ×ˢ ({0}ᶜ : Set ℝ)) ≠ 0 := by
    rw [hν, Measure.prod_prod, hcompl, Measure.count_singleton]
    simp
  obtain ⟨p, ⟨hp1, hp2⟩, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS
    (ae_restrict_of_ae hz)
  rw [Set.mem_singleton_iff] at hp1
  have hp2' : p.2 ≠ 0 := hp2
  have ha0 : a 0 ≠ 0 := by
    simp only [ha]
    exact div_ne_zero (by norm_num) (by positivity)
  have : a p.1 * p.2 = 0 := hp
  rw [hp1] at this
  exact mul_ne_zero ha0 hp2' this

/-- **The hypotheses of the evaluated fields at the NIG profile hold.** Over the marks `Fin 4 × ℝ`
with `ν = count ⊗ NIG(1, 1)` and the jump floor `h₀ = ½ χ_NIG ∈ L²(ν)` (`h = 1/2`), which is not
`ν`-almost everywhere zero, for some number `N` of steps the linear benchmark at `n = m = d = 1`,
`G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = 1/2`, `T = 1`, has an exact discrete solution,
and the scalar Riccati recursion at `τ = 1/N` has a positive solution, so the fields
`hᵢ = γᵢ χ_NIG` and `Uᵢ = uᵢ χ_NIG` are not zero. -/
theorem sec8_nig_fields_hypotheses :
    ∃ (_ : SigmaFinite (nigMeasure 1 1)) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 ((Measure.count : Measure (Fin 4)).prod (nigMeasure 1 1)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2
        ((Measure.count : Measure (Fin 4)).prod (nigMeasure 1 1)))
      (A : Fin (N + 1) → ℝ) (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      A (Fin.last N) = 1
      ∧ (∀ i : Fin N, A i.castSucc = (A i.succ + 1 / N * 1) / (1 + 1 / N * 1 * A i.succ))
      ∧ (∀ᵐ p ∂(Measure.count : Measure (Fin 4)).prod (nigMeasure 1 1),
          h₀ p 0 = 1 / 2 * ((![1, 0.7, 0.4, 0] : Fin 4 → ℝ) p.1 / Real.sqrt 1.65 * p.2))
      ∧ (¬ ∀ᵐ p ∂(Measure.count : Measure (Fin 4)).prod (nigMeasure 1 1), h₀ p 0 = 0)
      ∧ Θ.IsScheme
      ∧ Θ.Follows (benchCoeffs ((Measure.count : Measure (Fin 4)).prod (nigMeasure 1 1))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1
          (EuclideanSpace.single (0, 0) (1 / 2)) h₀) 1
      ∧ ∀ k, 0 < A k := by
  haveI := sigmaFinite_nigMeasure_one
  obtain ⟨hmem, hnz⟩ := memLp_half_chiNIG
  have hh := hmem.coeFn_toLp
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θ, hs, hf⟩ :=
    exists_benchSolution_of_measure ((Measure.count : Measure (Fin 4)).prod (nigMeasure 1 1))
      (abar := 1 / 5) (cbar := 1 / 5) (Gbar := 1 / 5) (EuclideanSpace.single (0, 0) (1 / 2))
      hmem.toLp (by norm_num) (by norm_num)
  refine ⟨inferInstance, Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ,
    hmem.toLp, fullRicRec (1 / N) 1 1 N, Θ, ?_, fun i => ?_, ?_, fun hz => hnz ?_, hs, hf,
    fullRicRec_pos hτ.le zero_le_one zero_le_one⟩
  · rw [fullRicRec, Fin.reverseInduction_last]
  · simp only [fullRicRec, Fin.reverseInduction_castSucc]
  · filter_upwards [hh] with p hp
    rw [hp]
    simp
  · filter_upwards [hh, hz] with p hp hp0
    rw [hp] at hp0
    simpa using hp0

/-- **The hypotheses of §6.1.1 hold over the NIG marks.** Over the marks `Fin 4 × ℝ` with
`ν = count ⊗ NIG(1, 1)` and the jump floor `h₀ = ½ χ_NIG ∈ L²(ν)`, which is not `ν`-almost
everywhere zero, for some number `N` of steps the linear benchmark at `n = m = d = 1`, `G = 1`,
`ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = 1/2`, `T = 1`, has an exact discrete solution, and the
matrix Riccati recursion has a solution with positive entries, so the jump integrand
`(1 + β₁ P_{i+1})⁻¹ P_{i+1} h₀` is not zero. -/
theorem sec8_riccati_nig_hypotheses :
    ∃ (_ : SigmaFinite (nigMeasure 1 1)) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 ((Measure.count : Measure (Fin 4)).prod (nigMeasure 1 1)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2
        ((Measure.count : Measure (Fin 4)).prod (nigMeasure 1 1)))
      (Pr : Fin (N + 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      Pr (Fin.last N) = 1
      ∧ (∀ i : Fin N, Pr i.castSucc
          = (1 + (1 * (1 / (N : ℝ))) • (Pr i.succ * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ))⁻¹
            * (Pr i.succ + (1 * (1 / (N : ℝ))) • 1))
      ∧ (∀ᵐ p ∂(Measure.count : Measure (Fin 4)).prod (nigMeasure 1 1),
          h₀ p 0 = 1 / 2 * ((![1, 0.7, 0.4, 0] : Fin 4 → ℝ) p.1 / Real.sqrt 1.65 * p.2))
      ∧ (¬ ∀ᵐ p ∂(Measure.count : Measure (Fin 4)).prod (nigMeasure 1 1), h₀ p 0 = 0)
      ∧ Θ.IsScheme
      ∧ Θ.Follows (benchCoeffs ((Measure.count : Measure (Fin 4)).prod (nigMeasure 1 1))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1
          (EuclideanSpace.single (0, 0) (1 / 2)) h₀) 1
      ∧ ∀ k, 0 < Pr k 0 0 := by
  obtain ⟨_, Ω, _, P, _, D, hind₀, N, _, hτ, h₀, A, Θ, hlast, hrec, hh, hnz, hs, hf, hA⟩ :=
    sec8_nig_fields_hypotheses
  refine ⟨inferInstance, Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, h₀,
    fun k => A k • 1, Θ, ?_, fun i => ?_, hh, hnz, hs, hf, fun k => by simpa using hA k⟩
  · simp only [hlast, one_smul]
  · have hne : 1 + 1 * (1 / (N : ℝ)) * A i.succ ≠ 0 := by
      have := hA i.succ
      positivity
    dsimp only
    rw [riccati_step_scalar hne, hrec i]
    congr 1
    ring

end APosteriori.Acceptance
