/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.ContMarkMeasure
import LevyStochCalc.Poisson.CompensatedProfile

/-!
# Energies in the feature span of the infinite-activity benchmark

For the Lévy measure `ν_∞ = Λ e⁻² de` on `(0, 1]` of §8.1.5 and the weighted features `qⱼ`, the
squared `L²(ν_∞)` norm of `∑ⱼ xⱼ qⱼ` is `Λ ∑ⱼ xⱼ²`; so a node-measurable coefficient vector whose
element of the feature span is square integrable has square-integrable coordinates. A product of
two centred Gaussian laws meets the hypotheses of the Gaussian completion.

## Main statements

* `integral_sum_weightedFeature_sq` — `‖∑ⱼ xⱼ qⱼ‖²_{L²(ν_∞)} = Λ ∑ⱼ xⱼ²`.
* `memLp_of_integrable_energy` — square-integrable coordinates from a square-integrable element of
  the feature span.
* `prodGaussian_completion` — the hypotheses of the completion on a product of Gaussian laws.
-/

open MeasureTheory ProbabilityTheory Filter

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ LevyStochCalc.Driver

/-- The squared `L²(ν_∞)` norm of an element `∑ⱼ xⱼ qⱼ` of the feature span is `Λ ∑ⱼ xⱼ²`. -/
theorem integral_sum_weightedFeature_sq {Λ : ℝ} (hΛ : 0 ≤ Λ) {J : ℕ} (x : Fin J → ℝ) :
    ∫ e, (∑ j, x j * weightedFeature j e) ^ 2 ∂nuInf Λ = Λ * ∑ j, x j ^ 2 := by
  have hg : ∀ j k : Fin J, markGram (nuInf Λ) Set.univ J j k = if j = k then Λ else 0 := by
    intro j k
    simp only [markGram, Matrix.of_apply, Measure.restrict_univ]
    rw [integral_weightedFeature_mul hΛ]
    simp only [Fin.val_inj]
  simp only [sq]
  rw [integral_sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hg, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- A node-measurable coefficient vector whose element `∑ⱼ aⱼ qⱼ` of the feature span is square
integrable has square-integrable coordinates. -/
theorem memLp_of_integrable_energy {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Λ : ℝ} (hΛ : 0 < Λ) {J : ℕ} {a : Fin J → Ω → ℝ}
    (ha : ∀ j, StronglyMeasurable[m] (a j))
    (hE : Integrable (fun ω => ∫ e, (∑ j, a j ω * weightedFeature j e) ^ 2 ∂nuInf Λ) P)
    (j : Fin J) : MemLp (a j) 2 P := by
  have hs : Integrable (fun ω => ∑ j, a j ω ^ 2) P := by
    have h := hE.const_mul Λ⁻¹
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp only [integral_sum_weightedFeature_sq hΛ.le]
    field_simp
  have hm' : AEStronglyMeasurable[mΩ] (a j) P := ((ha j).mono hm).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm']
  refine hs.mono' (hm'.pow 2) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (f := fun j => a j ω ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ j)

/-! ### A product of two Gaussian laws -/

section Instance

variable {J : ℕ} {Γ C : Matrix (Fin J) (Fin J) ℝ}

/-- **The hypotheses on a product of two Gaussian laws.** On `ℝᴶ × ℝᴶ` with the law
`N(0, Γ) ⊗ N(0, C)`, the first factor `L` and the second factor `G`, with `m = ⊥` and `W = 0`,
satisfy the hypotheses of the completion: `L` is centred with second moments `Γ`, `G` has law
`N(0, C)` and is independent of `L`. -/
theorem prodGaussian_completion (hΓ : Γ.PosSemidef) :
    (∀ j, MemLp (fun ω : EuclideanSpace ℝ (Fin J) × EuclideanSpace ℝ (Fin J) => ω.1 j) 2
      ((multivariateGaussian 0 Γ).prod (multivariateGaussian 0 C)))
    ∧ ((multivariateGaussian 0 Γ).prod (multivariateGaussian 0 C)).map Prod.snd
      = multivariateGaussian 0 C
    ∧ (∀ j, ((multivariateGaussian 0 Γ).prod (multivariateGaussian 0 C))[fun ω => ω.1 j | ⊥]
      =ᵐ[(multivariateGaussian 0 Γ).prod (multivariateGaussian 0 C)] 0)
    ∧ (∀ j k, ((multivariateGaussian 0 Γ).prod (multivariateGaussian 0 C))[
        fun ω => ω.1 j * ω.1 k | ⊥]
      =ᵐ[(multivariateGaussian 0 Γ).prod (multivariateGaussian 0 C)] fun _ => Γ j k)
    ∧ (∀ j, ((multivariateGaussian 0 Γ).prod (multivariateGaussian 0 C))[
        fun ω => (fun _ => (0 : ℝ)) ω * ω.1 j | ⊥]
      =ᵐ[(multivariateGaussian 0 Γ).prod (multivariateGaussian 0 C)] 0)
    ∧ Indep (MeasurableSpace.comap Prod.snd inferInstance)
      (⊥ ⊔ (⨆ j, MeasurableSpace.comap
        (fun ω : EuclideanSpace ℝ (Fin J) × EuclideanSpace ℝ (Fin J) => ω.1 j) inferInstance)
        ⊔ MeasurableSpace.comap (fun _ => (0 : ℝ)) inferInstance)
      ((multivariateGaussian 0 Γ).prod (multivariateGaussian 0 C)) := by
  have hfst : MeasurePreserving Prod.fst
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin J)) Γ).prod
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin J)) C))
      (multivariateGaussian 0 Γ) := measurePreserving_fst
  have hmo := fun j k => multivariateGaussian_moments hΓ j k
  refine ⟨fun j => (hmo j j).1.comp_measurePreserving hfst, ?_, fun j => ?_, fun j k => ?_,
    fun j => ?_, ?_⟩
  · rw [Measure.map_snd_prod, measure_univ, one_smul]
  · rw [condExp_bot]
    refine Eventually.of_forall fun ω => ?_
    have h := integral_fun_fst (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin J)) Γ)
      (ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin J)) C)
      (fun y : EuclideanSpace ℝ (Fin J) => y j)
    rw [probReal_univ, one_smul] at h
    exact h.trans (hmo j j).2.1
  · rw [condExp_bot]
    refine Eventually.of_forall fun ω => ?_
    have h := integral_fun_fst (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin J)) Γ)
      (ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin J)) C)
      (fun y : EuclideanSpace ℝ (Fin J) => y j * y k)
    rw [probReal_univ, one_smul] at h
    exact h.trans (hmo j k).2.2
  · simp only [zero_mul]
    rw [condExp_const bot_le (0 : ℝ)]
    exact Eventually.of_forall fun _ => rfl
  · have hind : Indep (MeasurableSpace.comap Prod.snd inferInstance)
        (MeasurableSpace.comap Prod.fst inferInstance)
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin J)) Γ).prod
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin J)) C)) :=
      ((IndepFun_iff_Indep _ _ _).1
        (indepFun_prod (X := id) (Y := id) measurable_id measurable_id)).symm
    refine indep_of_indep_of_le_right hind (sup_le (sup_le bot_le (iSup_le fun j => ?_)) ?_)
    · exact measurable_iff_comap_le.1
        ((by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin J) => y j).comp
          (measurable_iff_comap_le.2 le_rfl))
    · rw [MeasurableSpace.comap_const]
      exact bot_le

end Instance

end Dissertation.Aposteriori
