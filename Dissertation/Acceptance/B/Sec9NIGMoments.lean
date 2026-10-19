/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Acceptance.B.Sec8NIG
import Dissertation.PaperSpec.B.Sec9SecondMoments

/-!
# The second moments of the sampled NIG increments of §9.1.6: proofs

The inverse-Gaussian law with parameters `(α, a)` has mean `a/α`: the weight
`v · a (2πv³)^{−1/2}` is a multiple of the half `α/(2√v)` of the substitution weight that
integrates to one. With `ξ` standard Gaussian and independent of `V`, the cell increment `√V ξ`
therefore has mean zero and second moment `a/α`, and a sum `∑ⱼ cⱼ √Vⱼ ξⱼ` over independent cells
has the cross moments `τ ∑ⱼ cⱼ c'ⱼ δ/α` of the compensated profiles.

## Main statements

* `Dissertation.Acceptance.B.nigCell_moments` — the moments of `√V ξ`.
* `Dissertation.Acceptance.B.sec9_nig_second_moments` — the clause of §9.1.6.
* `Dissertation.Acceptance.B.sec9_nig_second_moments_hypotheses` — its hypotheses hold.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace Dissertation.Acceptance.B

open Dissertation.PaperSpec.B

/-- `∫_{v>0} α/(2√v) E(v) dv = √(2π)/2`, with integrability. -/
theorem integrableOn_igExp_left {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    IntegrableOn (fun v => α / (2 * Real.sqrt v) * igExp α a v) (Set.Ioi 0)
      ∧ ∫ v in Set.Ioi (0 : ℝ), α / (2 * Real.sqrt v) * igExp α a v
        = Real.sqrt (2 * Real.pi) / 2 := by
  refine ⟨?_, by rw [← integral_igExp_halves hα ha, integral_igExp_half hα ha]⟩
  have htot := integral_igSubst_deriv_mul_igExp hα ha
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hint : IntegrableOn (fun v => (α / (2 * Real.sqrt v) + a / (2 * v * Real.sqrt v))
      * igExp α a v) (Set.Ioi 0) := integrable_of_integral_pos (by rw [htot]; exact hpos)
  refine hint.mono' (by unfold igExp; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  have := Real.sqrt_pos.mpr hv
  have h1 : 0 ≤ α / (2 * Real.sqrt v) * igExp α a v := by unfold igExp; positivity
  have h2 : 0 ≤ a / (2 * v * Real.sqrt v) * igExp α a v := by unfold igExp; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg h1, add_mul]
  linarith

/-- The inverse-Gaussian law has mean `a/α`. -/
theorem nigMix_mean {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    Integrable (fun v : ℝ => v) (nigMixMeasure α a) ∧ ∫ v, v ∂nigMixMeasure α a = a / α := by
  obtain ⟨hA, hAv⟩ := integrableOn_igExp_left hα ha
  set C := 2 * a / (α * Real.sqrt (2 * Real.pi)) with hC
  have h2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hg : ∀ v ∈ Set.Ioi (0 : ℝ), nigMixDensity α a v * v
      = C * (α / (2 * Real.sqrt v) * igExp α a v) := fun v (hv : 0 < v) => by
    have := Real.sqrt_pos.mpr hv
    have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
    rw [nigMixDensity_eq hv, hC]
    field_simp
  have hgint : Integrable (fun v => nigMixDensity α a v * v) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero
      (IntegrableOn.congr_fun (hA.const_mul C) (fun v hv => (hg v hv).symm) measurableSet_Ioi)
      fun v hv => ?_
    rw [nigMixDensity_of_nonpos (not_lt.mp hv), zero_mul]
  have hval : ∫ v, nigMixDensity α a v * v = a / α := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi 0) fun v hv => by
      rw [nigMixDensity_of_nonpos (not_lt.mp hv), zero_mul],
      setIntegral_congr_fun measurableSet_Ioi hg, integral_const_mul, hAv, hC]
    field_simp
  have hmeas := (measurable_nigMixDensity α a).ennreal_ofReal
  have hlt : ∀ᵐ v ∂(volume : Measure ℝ), ENNReal.ofReal (nigMixDensity α a v) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hconv : ∀ v, (ENNReal.ofReal (nigMixDensity α a v)).toReal • v
      = nigMixDensity α a v * v := fun v => by
    rw [ENNReal.toReal_ofReal (nigMixDensity_nonneg ha), smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [nigMixMeasure, integrable_withDensity_iff_integrable_smul' hmeas hlt]
    simp_rw [hconv]
    exact hgint
  · rw [nigMixMeasure, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    simp_rw [hconv]
    exact hval

/-- The inverse-Gaussian law is carried by `(0, ∞)`. -/
theorem ae_pos_nigMixMeasure (α a : ℝ) : ∀ᵐ v ∂nigMixMeasure α a, 0 < v := by
  rw [nigMixMeasure, ae_withDensity_iff (measurable_nigMixDensity α _).ennreal_ofReal]
  refine Eventually.of_forall fun v hv => ?_
  by_contra hle
  exact hv (by rw [nigMixDensity_of_nonpos (not_lt.mp hle), ENNReal.ofReal_zero])

/-- `E ξ² = 1` for the standard Gaussian. -/
theorem integral_sq_gaussianReal : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1)
    measurable_id.aemeasurable integral_id_gaussianReal
  rw [variance_id_gaussianReal] at h
  simpa using h.symm

/-- The NIG cell increment `√V ξ` is square integrable with mean `0` and second moment `a/α`. -/
theorem nigCell_moments {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    MemLp (fun q : ℝ × ℝ => Real.sqrt q.1 * q.2) 2
        ((nigMixMeasure α a).prod (gaussianReal 0 1))
      ∧ ∫ q, Real.sqrt q.1 * q.2 ∂(nigMixMeasure α a).prod (gaussianReal 0 1) = 0
      ∧ ∫ q, (Real.sqrt q.1 * q.2) ^ 2 ∂(nigMixMeasure α a).prod (gaussianReal 0 1)
        = a / α := by
  haveI := isProbabilityMeasure_nigMixMeasure hα ha
  obtain ⟨hVint, hVmean⟩ := nigMix_mean hα ha
  have hpos := ae_pos_nigMixMeasure α a
  have hξ2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hinner : ∀ v, ∫ ξ, (Real.sqrt v * ξ) ^ 2 ∂gaussianReal 0 1 = Real.sqrt v ^ 2 := fun v => by
    simp_rw [mul_pow]
    rw [integral_const_mul, integral_sq_gaussianReal, mul_one]
  have hf2meas : AEStronglyMeasurable (fun q : ℝ × ℝ => (Real.sqrt q.1 * q.2) ^ 2)
      ((nigMixMeasure α a).prod (gaussianReal 0 1)) := by fun_prop
  have hf2 : Integrable (fun q : ℝ × ℝ => (Real.sqrt q.1 * q.2) ^ 2)
      ((nigMixMeasure α a).prod (gaussianReal 0 1)) := by
    rw [integrable_prod_iff hf2meas]
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · simp_rw [mul_pow]
      exact hξ2.const_mul _
    · have e : (fun v => ∫ ξ, ‖(Real.sqrt v * ξ) ^ 2‖ ∂gaussianReal 0 1)
          = fun v => Real.sqrt v ^ 2 := by
        funext v
        simp only [norm_pow, Real.norm_eq_abs, sq_abs]
        exact hinner v
      rw [e]
      refine hVint.congr ?_
      filter_upwards [hpos] with v hv
      rw [Real.sq_sqrt hv.le]
  have hmem : MemLp (fun q : ℝ × ℝ => Real.sqrt q.1 * q.2) 2
      ((nigMixMeasure α a).prod (gaussianReal 0 1)) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hf2
  refine ⟨hmem, ?_, ?_⟩
  · rw [integral_prod _ (hmem.integrable one_le_two)]
    have h0 : ∀ v : ℝ, ∫ ξ, Real.sqrt v * ξ ∂gaussianReal 0 1 = 0 := fun v => by
      rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
    exact (integral_congr_ae (Eventually.of_forall h0)).trans (integral_zero _ _)
  · rw [integral_prod _ hf2]
    simp_rw [hinner]
    rw [← hVmean]
    refine integral_congr_ae ?_
    filter_upwards [hpos] with v hv
    exact Real.sq_sqrt hv.le

/-- §9.1.6: the sampled NIG increments `∑ⱼ cⱼ √Vⱼ ξⱼ` have mean zero and the cross moment of the
compensated increments of the profiles over a cell of length `τ`. -/
theorem sec9_nig_second_moments : PaperSpec.B.sec9_nig_second_moments := by
  intro α δ τ hα hδ hτ J c c'
  dsimp only
  have ha : 0 < δ * τ := mul_pos hδ hτ
  haveI := isProbabilityMeasure_nigMixMeasure hα ha
  obtain ⟨hmem, hmean, hsq⟩ := nigCell_moments hα ha
  set μ := (nigMixMeasure α (δ * τ)).prod (gaussianReal 0 1) with hμ
  set f : ℝ × ℝ → ℝ := fun q => Real.sqrt q.1 * q.2 with hf
  have hfm : Measurable f := by fun_prop
  set S := Measure.pi fun _ : Fin J => μ with hS
  have hmarg : ∀ g : ℝ × ℝ → ℝ, Measurable g → ∀ j : Fin J,
      ∫ p, g (p j) ∂S = ∫ q, g q ∂μ := fun g hg j => by
    have h1 := integral_map (μ := S) (measurable_pi_apply j).aemeasurable
      (hg.aestronglyMeasurable (μ := S.map (Function.eval j)))
    rw [(measurePreserving_eval (fun _ : Fin J => μ) j).map_eq] at h1
    exact h1.symm
  have hX : ∀ j : Fin J, MemLp (fun p : Fin J → ℝ × ℝ => f (p j)) 2 S := fun j =>
    hmem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin J => μ) j)
  have hind := iIndepFun_pi (μ := fun _ : Fin J => μ) (X := fun _ => f)
    fun _ => hfm.aemeasurable
  have hcross : ∀ j k : Fin J, ∫ p, f (p j) * f (p k) ∂S = if j = k then δ * τ / α else 0 :=
    fun j k => by
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, ← hsq, ← hmarg (fun q => f q ^ 2) (hfm.pow_const 2) j]
        exact integral_congr_ae (Eventually.of_forall fun p => by simp [sq])
      · rw [if_neg hjk, (hind.indepFun hjk).integral_fun_mul_eq_mul_integral
          (hfm.comp (measurable_pi_apply j)).aestronglyMeasurable
          (hfm.comp (measurable_pi_apply k)).aestronglyMeasurable]
        change (∫ p, f (p j) ∂S) * (∫ p, f (p k) ∂S) = 0
        rw [hmarg f hfm j, hmean, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [integral_finsetSum _ fun j _ => ((hX j).integrable one_le_two).const_mul (c j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul]
    change c j * ∫ p, f (p j) ∂S = 0
    rw [hmarg f hfm j, hmean, mul_zero]
  · have hexp : ∀ p : Fin J → ℝ × ℝ,
        (∑ j, c j * (Real.sqrt (p j).1 * (p j).2)) * ∑ j, c' j * (Real.sqrt (p j).1 * (p j).2)
        = ∑ j, ∑ k, c j * c' k * (f (p j) * f (p k)) := fun p => by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        simp only [hf]
        ring
    simp_rw [hexp]
    have hjk : ∀ j k : Fin J,
        Integrable (fun p : Fin J → ℝ × ℝ => c j * c' k * (f (p j) * f (p k))) S :=
      fun j k => ((hX j).integrable_mul (hX k)).const_mul _
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hjk j k]
    simp_rw [integral_finsetSum _ fun k _ => hjk _ k, integral_const_mul, hcross]
    obtain ⟨hσ, -, -, -, -⟩ := sec8_nig_moments α δ hα hδ
    haveI := hσ
    obtain ⟨hi, h1⟩ := integral_sq_nigMeasure hα hδ
    have hmq : Measurable fun q : Fin J × ℝ => c q.1 * q.2 * (c' q.1 * q.2) :=
      (((measurable_of_finite c).comp measurable_fst).mul measurable_snd).mul
        (((measurable_of_finite c').comp measurable_fst).mul measurable_snd)
    rw [integral_count_prod (fun j => (hi.const_mul (c j * c' j)).congr
      (Eventually.of_forall fun e => by ring)) hmq]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun e : ℝ => c j * e * (c' j * e)) = fun e => c j * c' j * e ^ 2 by
      funext e; ring, integral_const_mul, h1]
    ring

/-- The hypotheses `α, δ, τ > 0` of §9.1.6 hold at `α = δ = τ = 1`. -/
theorem sec9_nig_second_moments_hypotheses : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 :=
  ⟨one_pos, one_pos, one_pos⟩

end Dissertation.Acceptance.B
