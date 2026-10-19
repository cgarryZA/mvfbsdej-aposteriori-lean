/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.NIGDensity
import Dissertation.PaperSpec.B.Sec9SecondMoments

/-!
# The moments of the NIG cell increment

The inverse-Gaussian law is carried by `(0, ∞)` and has mean `a/α`, so the NIG cell increment
`√V ξ`, with `V` inverse-Gaussian and `ξ` an independent standard Gaussian, is square integrable
with mean `0` and second moment `a/α`.

## Main statements

* `nigMix_mean`, `ae_pos_nigMixMeasure` — the mean and the support of the inverse-Gaussian law.
* `integral_sq_gaussianReal` — `E ξ² = 1` for the standard Gaussian.
* `nigCell_moments` — the moments of the NIG cell increment.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace Dissertation.Aposteriori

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

end Dissertation.Aposteriori
