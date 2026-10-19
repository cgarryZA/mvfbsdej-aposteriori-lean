/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Acceptance.B.Sec8NIG
import Dissertation.PaperSpec.B.Sec8NIGProcess
import LevyStochCalc.Poisson.CompensatedProfileMoments
import LevyStochCalc.Poisson.CompensatedProfileLinear
import LevyStochCalc.Poisson.ProfileExpVector

/-!
# The NIG Lévy exponent and the NIG jump process of §8.1.6: proofs

The NIG density is a Gaussian variance mixture. The substitution `v = (|e|/α) eᵗ` gives the
Bessel identity `∫_{v>0} v^{−2} e^{−e²/(2v) − α²v/2} dv = (2α/|e|) K₁(α|e|)`, so
`ν(e) = ∫_{v>0} (δ/(2π)) v^{−2} e^{−e²/(2v) − α²v/2} dv`. Tonelli, the Gaussian integral
`∫ e^{−e²/(2v)} (1 − cos ue) de = √(2πv) (1 − e^{−u²v/2})` and
`∫_{v>0} v^{−3/2} (e^{−bv} − e^{−cv}) dv = 2√π (√c − √b)` then give the Lévy exponent
`∫ (cos ue − 1) ν(de) = δ (α − √(α² + u²))`, and the sine part vanishes by symmetry.

The compensated integral of a NIG mark profile over a step therefore has the characteristic
function of the variance mixture `√V ξ`, so the two laws agree. Its moments, and the `L²`
convergence of its symmetric cutoffs, follow from the isometry of the compensated integral. For
disjoint types the joint characteristic function factorises, which is independence.

## Main statements

* `Dissertation.Acceptance.B.lintegral_bessel` — the Bessel identity.
* `Dissertation.Acceptance.B.sec8_nig_exponent` — the NIG Lévy exponent.
* `Dissertation.Acceptance.B.sec8_nig_process`, `sec8_nig_independent_types` — the NIG jump
  integral over a step, and its independent types.
* `Dissertation.Acceptance.B.sec8_nig_process_hypotheses` — Poisson random measures with these
  intensities exist.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace Dissertation.Acceptance.B

open Dissertation.PaperSpec.B

/-- `∫_{v>0} v^{−1/2} e^{−sv} dv = √π / √s` for `s > 0`. -/
theorem lintegral_inv_sqrt_mul_exp {s : ℝ} (hs : 0 < s) :
    ∫⁻ v in Set.Ioi 0, ENNReal.ofReal ((Real.sqrt v)⁻¹ * Real.exp (-(s * v)))
      = ENNReal.ofReal (Real.sqrt Real.pi * (Real.sqrt s)⁻¹) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) one_half_pos hs
  rw [Real.Gamma_one_half_eq] at h
  have e : ∀ v ∈ Set.Ioi (0 : ℝ), v ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(s * v))
      = (Real.sqrt v)⁻¹ * Real.exp (-(s * v)) := fun v hv => by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg (le_of_lt hv),
      ← Real.sqrt_eq_rpow]
  rw [setIntegral_congr_fun measurableSet_Ioi e] at h
  have hval : (1 / s) ^ ((1 : ℝ) / 2) * Real.sqrt Real.pi
      = Real.sqrt Real.pi * (Real.sqrt s)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, mul_comm]
  rw [hval] at h
  have hint : IntegrableOn (fun v => (Real.sqrt v)⁻¹ * Real.exp (-(s * v))) (Set.Ioi 0) :=
    integrable_of_integral_pos (by rw [h]; have := Real.sqrt_pos.mpr hs; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun v => by positivity), h]

/-- `∫_b^c s^{−1/2} ds = 2 (√c − √b)` for `0 < b ≤ c`. -/
theorem integral_inv_sqrt_Ioc {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) :
    ∫ s in Set.Ioc b c, (Real.sqrt s)⁻¹ = 2 * (Real.sqrt c - Real.sqrt b) := by
  rw [← intervalIntegral.integral_of_le hbc]
  have hd : ∀ x ∈ Set.uIcc b c, HasDerivAt (fun s => 2 * Real.sqrt s) ((Real.sqrt x)⁻¹) x :=
    fun x hx => by
      have hx0 : 0 < x := hb.trans_le (by rw [Set.uIcc_of_le hbc] at hx; exact hx.1)
      have hs := (Real.sqrt_pos.mpr hx0).ne'
      exact ((Real.hasDerivAt_sqrt hx0.ne').const_mul 2).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · ring
  · refine ContinuousOn.intervalIntegrable fun x hx => ?_
    have hx0 : 0 < x := hb.trans_le (by rw [Set.uIcc_of_le hbc] at hx; exact hx.1)
    exact (Real.continuous_sqrt.continuousAt.inv₀
      (Real.sqrt_pos.mpr hx0).ne').continuousWithinAt

/-- `∫_{v>0} v^{−3/2} (e^{−bv} − e^{−cv}) dv = 2√π (√c − √b)` for `0 < b ≤ c`. -/
theorem lintegral_frullani {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) :
    ∫⁻ v in Set.Ioi 0, ENNReal.ofReal
        ((v * Real.sqrt v)⁻¹ * (Real.exp (-(b * v)) - Real.exp (-(c * v))))
      = ENNReal.ofReal (2 * Real.sqrt Real.pi * (Real.sqrt c - Real.sqrt b)) := by
  have hpt : ∀ v ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal
      ((v * Real.sqrt v)⁻¹ * (Real.exp (-(b * v)) - Real.exp (-(c * v))))
      = ∫⁻ s in Set.Ioc b c, ENNReal.ofReal ((Real.sqrt v)⁻¹ * Real.exp (-(s * v))) :=
    fun v hv => by
      have hv0 : 0 < v := hv
      have hd : ∀ x ∈ Set.uIcc b c, HasDerivAt (fun s => -Real.exp (-(s * v)) / v)
          (Real.exp (-(x * v))) x := fun x _ => by
        have h1 : HasDerivAt (fun s => -(s * v)) (-v) x := (hasDerivAt_mul_const v).neg
        exact (h1.exp.neg.div_const v).congr_deriv (by field_simp)
      have hI : ∫ s in Set.Ioc b c, (Real.sqrt v)⁻¹ * Real.exp (-(s * v))
          = (v * Real.sqrt v)⁻¹ * (Real.exp (-(b * v)) - Real.exp (-(c * v))) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hbc,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun x => Real.exp (-(x * v))).intervalIntegrable b c)]
        field_simp
        ring
      rw [← hI, ofReal_integral_eq_lintegral_ofReal]
      · exact (by fun_prop : Continuous fun s => (Real.sqrt v)⁻¹ * Real.exp (-(s * v)))
          |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      · exact Eventually.of_forall fun s => by positivity
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_lintegral_swap]
  · have hin : ∀ s ∈ Set.Ioc b c, ∫⁻ v in Set.Ioi 0,
        ENNReal.ofReal ((Real.sqrt v)⁻¹ * Real.exp (-(s * v)))
        = ENNReal.ofReal (Real.sqrt Real.pi * (Real.sqrt s)⁻¹) := fun s hs =>
      lintegral_inv_sqrt_mul_exp (hb.trans hs.1)
    rw [setLIntegral_congr_fun measurableSet_Ioc hin, ← ofReal_integral_eq_lintegral_ofReal,
      integral_const_mul, integral_inv_sqrt_Ioc hb hbc]
    · ring_nf
    · refine (ContinuousOn.integrableOn_Icc (fun x hx => ?_)).mono_set Set.Ioc_subset_Icc_self
      have hx0 : 0 < x := hb.trans_le hx.1
      exact (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.inv₀
        (Real.sqrt_pos.mpr hx0).ne')).continuousWithinAt
    · exact Eventually.of_forall fun s => by positivity
  · exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable

/-- `∫_ℝ e^{−t} e^{−z cosh t} dt = 2 K₁(z)` for `z > 0`. -/
theorem lintegral_exp_neg_mul_exp_cosh {z : ℝ} (hz : 0 < z) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-t) * Real.exp (-z * Real.cosh t))
      = ENNReal.ofReal (2 * nigK1 z) := by
  set A := ∫⁻ t, ENNReal.ofReal (Real.exp (-t) * Real.exp (-z * Real.cosh t))
  have hB : ∫⁻ t, ENNReal.ofReal (Real.exp t * Real.exp (-z * Real.cosh t)) = A := by
    have hm : Measurable fun t : ℝ =>
        ENNReal.ofReal (Real.exp (-t) * Real.exp (-z * Real.cosh t)) :=
      Measurable.ennreal_ofReal (by fun_prop)
    calc ∫⁻ t, ENNReal.ofReal (Real.exp t * Real.exp (-z * Real.cosh t))
        = ∫⁻ t, ENNReal.ofReal (Real.exp (-(-t)) * Real.exp (-z * Real.cosh (-t))) := by
          simp only [neg_neg, Real.cosh_neg]
      _ = ∫⁻ t, ENNReal.ofReal (Real.exp (-t) * Real.exp (-z * Real.cosh t))
            ∂(Measure.map (fun t : ℝ => -t) volume) := by
          rw [lintegral_map hm measurable_neg]
      _ = A := by rw [Measure.map_neg_eq_self]
  have hsum : A + A = 2 * ∫⁻ t, ENNReal.ofReal (Real.cosh t * Real.exp (-z * Real.cosh t)) := by
    nth_rewrite 2 [← hB]
    rw [← lintegral_add_left (Measurable.ennreal_ofReal (by fun_prop)),
      ← lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))]
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two, Real.cosh_eq]
    congr 1
    ring
  have hcosh : ∫⁻ t, ENNReal.ofReal (Real.cosh t * Real.exp (-z * Real.cosh t))
      = 2 * ENNReal.ofReal (nigK1 z) := by
    have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.cosh x * Real.exp (-z * Real.cosh x)) :=
      Measurable.ennreal_ofReal (by fun_prop)
    have h := lintegral_comp_abs hm
    simp only [Real.cosh_abs] at h
    rw [h, nigK1, ofReal_integral_eq_lintegral_ofReal (integrableOn_nigK1 hz)
      (Eventually.of_forall fun t => by positivity)]
    congr 2
    funext t
    rw [mul_comm]
  rw [hcosh, ← two_mul] at hsum
  have h2 := (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp hsum
  rw [h2, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]

/-- The Bessel identity `∫_{v>0} v^{−2} e^{−e²/(2v) − α²v/2} dv = (2α/|e|) K₁(α|e|)` for `e ≠ 0`,
by `v = (|e|/α) eᵗ`. -/
theorem lintegral_bessel {α e : ℝ} (hα : 0 < α) (he : e ≠ 0) :
    ∫⁻ v in Set.Ioi 0, ENNReal.ofReal ((v ^ 2)⁻¹ * Real.exp (-(e ^ 2 / (2 * v)) - α ^ 2 * v / 2))
      = ENNReal.ofReal (2 * α / |e| * nigK1 (α * |e|)) := by
  have hae : 0 < |e| := abs_pos.mpr he
  have hz : 0 < α * |e| := mul_pos hα hae
  set k := |e| / α with hk_def
  have hk : 0 < k := div_pos hae hα
  have himg : (fun t => k * Real.exp t) '' Set.univ = Set.Ioi 0 := by
    ext v
    simp only [Set.image_univ, Set.mem_range, Set.mem_Ioi]
    constructor
    · rintro ⟨t, rfl⟩
      positivity
    · intro hv
      exact ⟨Real.log (v / k), by rw [Real.exp_log (div_pos hv hk)]; field_simp⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun t _ => ((Real.hasDerivAt_exp t).const_mul k).hasDerivWithinAt)
    ((mul_right_injective₀ hk.ne').comp Real.exp_injective).injOn, setLIntegral_univ]
  have hpt : ∀ t, ENNReal.ofReal |k * Real.exp t| * ENNReal.ofReal
        (((k * Real.exp t) ^ 2)⁻¹
          * Real.exp (-(e ^ 2 / (2 * (k * Real.exp t))) - α ^ 2 * (k * Real.exp t) / 2))
      = ENNReal.ofReal (α / |e|)
        * ENNReal.ofReal (Real.exp (-t) * Real.exp (-(α * |e|) * Real.cosh t)) := fun t => by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [abs_of_pos (by positivity)]
    have hE : e ^ 2 = |e| ^ 2 := (sq_abs e).symm
    have ht := Real.exp_pos t
    have hexp : -(e ^ 2 / (2 * (k * Real.exp t))) - α ^ 2 * (k * Real.exp t) / 2
        = -(α * |e|) * Real.cosh t := by
      rw [Real.cosh_eq, hE, Real.exp_neg, hk_def]
      field_simp
      ring
    rw [hexp, Real.exp_neg, hk_def]
    field_simp
  simp_rw [hpt]
  rw [lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop)),
    lintegral_exp_neg_mul_exp_cosh hz, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- `∫ e^{−e²/(2v)} (1 − cos(ue)) de = √(2πv) (1 − e^{−u²v/2})` for `v > 0`. -/
theorem lintegral_gauss_one_sub_cos {v : ℝ} (hv : 0 < v) (u : ℝ) :
    ∫⁻ e, ENNReal.ofReal (Real.exp (-(e ^ 2 / (2 * v))) * (1 - Real.cos (u * e)))
      = ENNReal.ofReal (Real.sqrt (2 * Real.pi * v) * (1 - Real.exp (-(u ^ 2 * v / 2)))) := by
  set w : NNReal := v.toNNReal with hw_def
  have hw : (w : ℝ) = v := Real.coe_toNNReal _ hv.le
  have hw0 : w ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero, hw]
    exact hv.ne'
  have hcos : ∫ e, Real.cos (u * e) ∂gaussianReal 0 w = Real.exp (-(u ^ 2 * v / 2)) := by
    have hc := charFun_gaussianReal (μ := 0) (v := w) u
    rw [charFun_apply_real] at hc
    have hint : Integrable (fun e : ℝ => Complex.exp (u * e * Complex.I)) (gaussianReal 0 w) :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun e => by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    have h := integral_re hint
    rw [hc] at h
    have e1 : ((u : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - ((w : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2)
        = ((-(u ^ 2 * v / 2) : ℝ) : ℂ) := by
      push_cast [hw]
      ring
    rw [e1, RCLike.re_to_complex, Complex.exp_ofReal_re] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun e => ?_)
    simp only [RCLike.re_to_complex]
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hint1 : Integrable (fun e : ℝ => 1 - Real.cos (u * e)) (gaussianReal 0 w) :=
    Integrable.of_bound (by fun_prop) 2 (Eventually.of_forall fun e => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.cos_le_one (u * e), Real.neg_one_le_cos (u * e)])
  have h1 : ∫ e, (1 - Real.cos (u * e)) ∂gaussianReal 0 w = 1 - Real.exp (-(u ^ 2 * v / 2)) := by
    rw [integral_sub (integrable_const 1) ((integrable_const 1).sub hint1 |>.congr
      (Eventually.of_forall fun e => by simp)), hcos]
    simp
  have h2 := ofReal_integral_eq_lintegral_ofReal hint1
    (Eventually.of_forall fun e => by simp only [Pi.zero_apply]; linarith [Real.cos_le_one (u * e)])
  rw [h1, gaussianReal_of_var_ne_zero 0 hw0, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF 0 w) (Measurable.ennreal_ofReal (by fun_prop))] at h2
  have hs : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.mpr (by positivity)
  have hpt : ∀ e : ℝ, ENNReal.ofReal (Real.exp (-(e ^ 2 / (2 * v))) * (1 - Real.cos (u * e)))
      = ENNReal.ofReal (Real.sqrt (2 * Real.pi * v))
        * (gaussianPDF 0 w * fun e => ENNReal.ofReal (1 - Real.cos (u * e))) e := fun e => by
    have hc1 : 0 ≤ 1 - Real.cos (u * e) := by linarith [Real.cos_le_one (u * e)]
    rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 w e),
      ← ENNReal.ofReal_mul hs.le, gaussianPDFReal, hw]
    congr 1
    rw [sub_zero, neg_div]
    field_simp
  simp_rw [hpt]
  rw [lintegral_const_mul _ ((measurable_gaussianPDF 0 w).mul
    (Measurable.ennreal_ofReal (by fun_prop))), ← h2, ← ENNReal.ofReal_mul hs.le]

/-- The NIG density is the Gaussian variance mixture
`ν(e) = ∫_{v>0} (δ/(2π)) v^{−2} e^{−e²/(2v) − α²v/2} dv` off the origin. -/
theorem ofReal_nigDensity {α δ e : ℝ} (hα : 0 < α) (hδ : 0 < δ) (he : e ≠ 0) :
    ENNReal.ofReal (nigDensity α δ e) = ∫⁻ v in Set.Ioi 0, ENNReal.ofReal
      (δ / (2 * Real.pi) * ((v ^ 2)⁻¹ * Real.exp (-(e ^ 2 / (2 * v)) - α ^ 2 * v / 2))) := by
  have hae : 0 < |e| := abs_pos.mpr he
  simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ δ / (2 * Real.pi))]
  rw [lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop)), lintegral_bessel hα he,
    ← ENNReal.ofReal_mul (by positivity), nigDensity, if_neg he]
  congr 1
  field_simp

/-- The `v`-slice of the NIG exponent integrand:
`∫ (δ/(2π)) v^{−2} e^{−e²/(2v) − α²v/2} (1 − cos ue) de
  = (δ/√(2π)) v^{−3/2} (e^{−α²v/2} − e^{−(α²+u²)v/2})`. -/
theorem lintegral_nig_slice {α δ v : ℝ} (hδ : 0 < δ) (hv : 0 < v) (u : ℝ) :
    ∫⁻ e, ENNReal.ofReal (δ / (2 * Real.pi)
        * ((v ^ 2)⁻¹ * Real.exp (-(e ^ 2 / (2 * v)) - α ^ 2 * v / 2)) * (1 - Real.cos (u * e)))
      = ENNReal.ofReal (δ / Real.sqrt (2 * Real.pi) * ((v * Real.sqrt v)⁻¹
          * (Real.exp (-(α ^ 2 / 2 * v)) - Real.exp (-((α ^ 2 + u ^ 2) / 2 * v))))) := by
  have hpt : ∀ e : ℝ, ENNReal.ofReal (δ / (2 * Real.pi)
        * ((v ^ 2)⁻¹ * Real.exp (-(e ^ 2 / (2 * v)) - α ^ 2 * v / 2)) * (1 - Real.cos (u * e)))
      = ENNReal.ofReal (δ / (2 * Real.pi) * (v ^ 2)⁻¹ * Real.exp (-(α ^ 2 * v / 2)))
        * ENNReal.ofReal (Real.exp (-(e ^ 2 / (2 * v))) * (1 - Real.cos (u * e))) := fun e => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop)),
    lintegral_gauss_one_sub_cos hv u, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hE : Real.exp (-((α ^ 2 + u ^ 2) / 2 * v))
      = Real.exp (-(α ^ 2 * v / 2)) * Real.exp (-(u ^ 2 * v / 2)) := by
    rw [← Real.exp_add]
    ring_nf
  have hE' : Real.exp (-(α ^ 2 / 2 * v)) = Real.exp (-(α ^ 2 * v / 2)) := by ring_nf
  rw [hE, hE', Real.sqrt_mul (by positivity) v]
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have hr := Real.sq_sqrt hv.le
  have hs0 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hr0 : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  set s := Real.sqrt (2 * Real.pi)
  set r := Real.sqrt v
  rw [← hs, ← hr]
  field_simp

/-- §8.1.6: the NIG Lévy exponent `∫ (cos(ue) − 1) ν(de) = δ (α − √(α² + u²))`. -/
theorem sec8_nig_exponent : PaperSpec.B.sec8_nig_exponent := by
  intro α δ u hα hδ
  set c := Real.sqrt (α ^ 2 + u ^ 2) with hc_def
  have hαc : α ≤ c :=
    calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα.le).symm
      _ ≤ c := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
  have hcos : ∀ e : ℝ, 0 ≤ 1 - Real.cos (u * e) := fun e => by
    linarith [Real.cos_le_one (u * e)]
  have hL : ∫⁻ e, ENNReal.ofReal (1 - Real.cos (u * e)) ∂nigMeasure α δ
      = ENNReal.ofReal (δ * (c - α)) := by
    rw [nigMeasure, lintegral_withDensity_eq_lintegral_mul _
      (measurable_nigDensity α δ).ennreal_ofReal (Measurable.ennreal_ofReal (by fun_prop))]
    have hD : ∀ᵐ e : ℝ, ((fun e => ENNReal.ofReal (nigDensity α δ e))
          * fun e => ENNReal.ofReal (1 - Real.cos (u * e))) e
        = ∫⁻ v in Set.Ioi 0, ENNReal.ofReal (δ / (2 * Real.pi)
          * ((v ^ 2)⁻¹ * Real.exp (-(e ^ 2 / (2 * v)) - α ^ 2 * v / 2))
            * (1 - Real.cos (u * e))) := by
      filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with e he
      rw [Pi.mul_apply, ofReal_nigDensity hα hδ he, ← lintegral_mul_const _
        (Measurable.ennreal_ofReal (by fun_prop))]
      exact lintegral_congr fun v => by rw [← ENNReal.ofReal_mul (by positivity)]
    rw [lintegral_congr_ae hD, lintegral_lintegral_swap
      (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable]
    have hb : (0 : ℝ) < α ^ 2 / 2 := by positivity
    have hbc : α ^ 2 / 2 ≤ (α ^ 2 + u ^ 2) / 2 := by nlinarith [sq_nonneg u]
    rw [setLIntegral_congr_fun measurableSet_Ioi fun v hv => lintegral_nig_slice hδ hv u]
    simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ δ / Real.sqrt (2 * Real.pi))]
    rw [lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop)),
      lintegral_frullani hb hbc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq hα.le, ← hc_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hm : AEStronglyMeasurable (fun e : ℝ => Real.cos (u * e) - 1) (nigMeasure α δ) :=
    (by fun_prop : Continuous fun e : ℝ => Real.cos (u * e) - 1).aestronglyMeasurable
  have hnorm : ∀ e : ℝ, ‖Real.cos (u * e) - 1‖ₑ = ENNReal.ofReal (1 - Real.cos (u * e)) :=
    fun e => by rw [Real.enorm_eq_ofReal_abs, abs_of_nonpos (by linarith [hcos e]), neg_sub]
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_enorm]
    simp_rw [hnorm]
    rw [hL]
    exact ENNReal.ofReal_lt_top
  · have e1 : (fun e : ℝ => Real.cos (u * e) - 1) = fun e => -(1 - Real.cos (u * e)) := by
      funext e
      ring
    rw [e1, integral_neg, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hcos)
      (by fun_prop : Continuous fun e : ℝ => 1 - Real.cos (u * e)).aestronglyMeasurable, hL,
      ENNReal.toReal_ofReal (mul_nonneg hδ.le (by linarith))]
    ring

/-- The imaginary part of the Lévy characteristic integrand is `sin (u x) − u x`. -/
theorem im_levyCharIntegrand (u x : ℝ) :
    (LevyStochCalc.Poisson.levyCharIntegrand u x).im = Real.sin (u * x) - u * x := by
  rw [LevyStochCalc.Poisson.levyCharIntegrand, Complex.sub_im, Complex.sub_im, Complex.one_im,
    mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  simp

/-- The identity profile is square integrable against the NIG measure. -/
theorem memLp_id_nigMeasure {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    MemLp (fun e : ℝ => e) 2 (nigMeasure α δ) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integral_sq_nigMeasure hα hδ).1

/-- The NIG Lévy exponent in complex form: `∫ (e^{iue} − 1 − iue) ν(de) = δ (α − √(α² + u²))`. -/
theorem integral_levyCharIntegrand_nigMeasure {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (u : ℝ) :
    ∫ e, LevyStochCalc.Poisson.levyCharIntegrand u e ∂nigMeasure α δ
      = ((δ * (α - Real.sqrt (α ^ 2 + u ^ 2)) : ℝ) : ℂ) := by
  have hmem := memLp_id_nigMeasure hα hδ
  have hint := LevyStochCalc.Poisson.integrable_levyCharIntegrand u hmem
  apply Complex.ext
  · rw [LevyStochCalc.Poisson.re_integral_levyCharIntegrand u hmem, Complex.ofReal_re]
    exact (sec8_nig_exponent α δ u hα hδ).2
  · have h := integral_im hint
    simp only [RCLike.im_to_complex, im_levyCharIntegrand] at h
    rw [Complex.ofReal_im, ← h, nigMeasure, integral_withDensity_eq_integral_toReal_smul
      (measurable_nigDensity α δ).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_odd_eq_zero fun e => ?_
    simp only [ENNReal.toReal_ofReal (nigDensity_nonneg hα hδ _), smul_eq_mul, nigDensity_neg,
      mul_neg, Real.sin_neg]
    ring

/-- The characteristic function of the law of a compensated profile integral over `(a, b]` is
`exp ((b − a) ∫ (e^{iuf} − 1 − iuf) dν)`. -/
theorem charFun_map_compensatedProfile {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν) {f : E → ℝ} (hf : MemLp f 2 ν)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u : ℝ) :
    charFun (P.map (LevyStochCalc.Poisson.compensatedProfile N f a b)) u
      = Complex.exp (((b - a : ℝ) : ℂ)
        * ∫ e, LevyStochCalc.Poisson.levyCharIntegrand u (f e) ∂ν) := by
  rw [charFun_apply_real, integral_map
    (LevyStochCalc.Poisson.measurable_compensatedProfile N f a b).aemeasurable (by fun_prop),
    ← LevyStochCalc.Poisson.integral_exp_I_mul_compensatedProfile_of_memLp N hf ha hab u]
  exact integral_congr_ae (Eventually.of_forall fun ω => by push_cast; ring_nf)

/-- A compensated profile integral over `(a, b]` whose Lévy exponent is the NIG exponent has the
law of `√V ξ`, `V` inverse Gaussian with parameters `(α, δ(b − a))` and `ξ` standard Gaussian. -/
theorem map_compensatedProfile_eq_nigCell {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν) {f : E → ℝ} (hf : MemLp f 2 ν)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hchar : ∀ u, ∫ e, LevyStochCalc.Poisson.levyCharIntegrand u (f e) ∂ν
      = ((δ * (α - Real.sqrt (α ^ 2 + u ^ 2)) : ℝ) : ℂ)) :
    P.map (LevyStochCalc.Poisson.compensatedProfile N f a b)
      = ((nigMixMeasure α (δ * (b - a))).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ => Real.sqrt p.1 * p.2) := by
  have hJm := LevyStochCalc.Poisson.measurable_compensatedProfile N f a b
  haveI := Measure.isProbabilityMeasure_map (μ := P) hJm.aemeasurable
  have hmix := sec8_nig_mixture α δ (b - a) hα hδ (by linarith)
  haveI := hmix.1
  haveI : IsProbabilityMeasure (((nigMixMeasure α (δ * (b - a))).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => Real.sqrt p.1 * p.2)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_compensatedProfile N hf ha hab.le t, hchar t, charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop)]
  have hR : ∫ p, Complex.exp (↑t * ↑(Real.sqrt p.1 * p.2) * Complex.I)
        ∂((nigMixMeasure α (δ * (b - a))).prod (gaussianReal 0 1))
      = ∫ p, Complex.exp (Complex.I * ((t * Real.sqrt p.1 * p.2 : ℝ) : ℂ))
        ∂((nigMixMeasure α (δ * (b - a))).prod (gaussianReal 0 1)) :=
    integral_congr_ae (Eventually.of_forall fun p => by push_cast; ring_nf)
  rw [hR, hmix.2.2 t]
  push_cast
  ring_nf

/-- An integral over `Fin J × ℝ` against counting measure on the first factor is the sum of the
integrals of the slices. -/
theorem integral_count_prod' {J : ℕ} {μ : Measure ℝ} [SigmaFinite μ] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : Fin J × ℝ → F}
    (hf : ∀ j, Integrable (fun e => f (j, e)) μ)
    (hm : AEStronglyMeasurable f ((Measure.count : Measure (Fin J)).prod μ)) :
    ∫ p, f p ∂((Measure.count : Measure (Fin J)).prod μ) = ∑ j, ∫ e, f (j, e) ∂μ := by
  have hi : Integrable f ((Measure.count : Measure (Fin J)).prod μ) := by
    rw [integrable_prod_iff hm]
    exact ⟨Eventually.of_forall hf, Integrable.of_finite⟩
  rw [integral_prod f hi, integral_count]

/-- A profile `p ↦ c_{p.1} p.2` on `Fin J × ℝ` is square integrable against counting measure
times the NIG measure. -/
theorem memLp_typeProfile {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {J : ℕ} (c : Fin J → ℝ) :
    haveI := (sec8_nig_moments α δ hα hδ).1
    MemLp (fun p : Fin J × ℝ => c p.1 * p.2) 2
      ((Measure.count : Measure (Fin J)).prod (nigMeasure α δ)) := by
  haveI := (sec8_nig_moments α δ hα hδ).1
  have hm : Measurable fun p : Fin J × ℝ => c p.1 * p.2 :=
    ((measurable_of_finite c).comp measurable_fst).mul measurable_snd
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  rw [integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun j => ?_, Integrable.of_finite⟩
  simp_rw [mul_pow]
  exact (integral_sq_nigMeasure hα hδ).1.const_mul _

/-- The Lévy exponent of the type profile `p ↦ c_{p.1} p.2` is the sum of the NIG exponents. -/
theorem integral_levyCharIntegrand_typeProfile {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {J : ℕ}
    (c : Fin J → ℝ) (u : ℝ) :
    haveI := (sec8_nig_moments α δ hα hδ).1
    ∫ p, LevyStochCalc.Poisson.levyCharIntegrand u (c p.1 * p.2)
        ∂((Measure.count : Measure (Fin J)).prod (nigMeasure α δ))
      = ∑ k, ((δ * (α - Real.sqrt (α ^ 2 + (u * c k) ^ 2)) : ℝ) : ℂ) := by
  haveI := (sec8_nig_moments α δ hα hδ).1
  have hsl : ∀ k (e : ℝ), LevyStochCalc.Poisson.levyCharIntegrand u (c k * e)
      = LevyStochCalc.Poisson.levyCharIntegrand (u * c k) e := fun k e => by
    simp only [LevyStochCalc.Poisson.levyCharIntegrand, mul_assoc]
  have hm : Measurable fun p : Fin J × ℝ => c p.1 * p.2 :=
    ((measurable_of_finite c).comp measurable_fst).mul measurable_snd
  rw [integral_count_prod' (fun k => ?_)
    ((LevyStochCalc.Poisson.continuous_levyCharIntegrand u).comp_aestronglyMeasurable
      hm.aestronglyMeasurable)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [hsl]
    exact integral_levyCharIntegrand_nigMeasure hα hδ _
  · simp_rw [hsl]
    exact LevyStochCalc.Poisson.integrable_levyCharIntegrand _ (memLp_id_nigMeasure hα hδ)

universe u w

/-- §8.1.6: the compensated integral of the identity profile of a NIG Poisson random measure
over `(a, b]` is square integrable with mean zero and variance `(b − a) δ/α`, is the `L²` limit of
its symmetric cutoffs, and has the law of `√V ξ` with `V` inverse Gaussian and `ξ` standard
Gaussian independent of `V`. -/
theorem sec8_nig_process : PaperSpec.B.sec8_nig_process.{u, w} := by
  intro α δ hα hδ
  obtain ⟨hσ, -, -, -, -⟩ := sec8_nig_moments α δ hα hδ
  refine ⟨hσ, ?_⟩
  intro Ω _ P _ N a b ha hab
  dsimp only
  have hmem := memLp_id_nigMeasure hα hδ
  set J := LevyStochCalc.Poisson.compensatedProfile N (fun e : ℝ => e) a b with hJ
  refine ⟨LevyStochCalc.Poisson.memLp_compensatedProfile N _ a b,
    LevyStochCalc.Poisson.integral_compensatedProfile N hmem ha hab.le, ?_, ?_, ?_⟩
  · rw [LevyStochCalc.Poisson.integral_compensatedProfile_sq N hmem ha hab.le,
      (integral_sq_nigMeasure hα hδ).2]
    ring
  · obtain ⟨-, hcut⟩ := sec8_nig_cutoff α δ hα hδ
    have hfη : ∀ η : ℝ, MemLp (fun e : ℝ => if η < |e| then e else 0) 2 (nigMeasure α δ) :=
      fun η => hmem.of_le (Measurable.ite (measurableSet_lt measurable_const measurable_abs)
        measurable_id measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun e => by split_ifs <;> simp)
    have heq : ∀ η : ℝ, ∫⁻ ω, ‖LevyStochCalc.Poisson.compensatedProfile N
          (fun e : ℝ => if η < |e| then e else 0) a b ω - J ω‖ₑ ^ 2 ∂P
        = ENNReal.ofReal (b - a)
          * ∫⁻ e in {e : ℝ | |e| ≤ η}, ENNReal.ofReal (e ^ 2) ∂nigMeasure α δ := fun η => by
      set g : ℝ → ℝ := (fun e : ℝ => if η < |e| then e else 0) - fun e => e with hg_def
      have hg : MemLp g 2 (nigMeasure α δ) := (hfη η).sub hmem
      have hsub := LevyStochCalc.Poisson.compensatedProfile_sub N (hfη η) hmem ha hab.le
      have h1 : ∫⁻ ω, ‖LevyStochCalc.Poisson.compensatedProfile N
            (fun e : ℝ => if η < |e| then e else 0) a b ω - J ω‖ₑ ^ 2 ∂P
          = ∫⁻ ω, ENNReal.ofReal (LevyStochCalc.Poisson.compensatedProfile N g a b ω ^ 2) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hsub] with ω hω
        rw [hω, Pi.sub_apply, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
          sq_abs]
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal
        (LevyStochCalc.Poisson.memLp_compensatedProfile N g a b).integrable_sq
        (Eventually.of_forall fun ω => sq_nonneg _),
        LevyStochCalc.Poisson.integral_compensatedProfile_sq N hg ha hab.le,
        ENNReal.ofReal_mul (by linarith), ofReal_integral_eq_lintegral_ofReal hg.integrable_sq
          (Eventually.of_forall fun e => sq_nonneg _),
        ← lintegral_indicator (measurableSet_le measurable_abs measurable_const)]
      congr 1
      refine lintegral_congr fun e => ?_
      simp only [hg_def, Pi.sub_apply, Set.indicator, Set.mem_setOf_eq]
      split_ifs with h2 h3 h3
      · exact absurd h3 (not_le.mpr h2)
      · simp
      · simp
      · exact absurd (not_lt.mp h2) h3
    have hT := ENNReal.Tendsto.const_mul hcut (Or.inr (ENNReal.ofReal_ne_top (r := b - a)))
    rw [mul_zero] at hT
    exact Tendsto.congr (fun η => (heq η).symm) hT
  · exact map_compensatedProfile_eq_nigCell N hmem ha hab hα hδ
      (integral_levyCharIntegrand_nigMeasure hα hδ)

/-- §8.1.6: the compensated integrals over `(a, b]` of disjoint NIG mark types are independent,
each with the law of `√V ξ`. -/
theorem sec8_nig_independent_types : PaperSpec.B.sec8_nig_independent_types.{u, w} := by
  intro α δ hα hδ J
  dsimp only
  haveI := (sec8_nig_moments α δ hα hδ).1
  refine ⟨inferInstance, ?_⟩
  intro Ω _ P _ N a b ha hab
  set ν := (Measure.count : Measure (Fin J)).prod (nigMeasure α δ) with hν
  have hf : ∀ j : Fin J, (fun p : Fin J × ℝ => if p.1 = j then p.2 else 0)
      = fun p => (fun k => if k = j then (1 : ℝ) else 0) p.1 * p.2 := fun j => by
    funext p
    by_cases h : p.1 = j <;> simp [h]
  have hchar : ∀ j : Fin J, ∀ u, ∫ p, LevyStochCalc.Poisson.levyCharIntegrand u
      ((fun p : Fin J × ℝ => if p.1 = j then p.2 else 0) p) ∂ν
        = ((δ * (α - Real.sqrt (α ^ 2 + u ^ 2)) : ℝ) : ℂ) := fun j u => by
    rw [hf j, hν]
    refine (integral_levyCharIntegrand_typeProfile hα hδ
      (fun k => if k = j then (1 : ℝ) else 0) u).trans ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk, Real.sqrt_sq hα.le]
    · simp
  have hmem : ∀ j : Fin J, MemLp (fun p : Fin J × ℝ => if p.1 = j then p.2 else 0) 2 ν :=
    fun j => by rw [hf j, hν]; exact memLp_typeProfile hα hδ (fun k => if k = j then (1 : ℝ) else 0)
  have hLm : ∀ j : Fin J, Measurable (LevyStochCalc.Poisson.compensatedProfile N
      (fun p : Fin J × ℝ => if p.1 = j then p.2 else 0) a b) := fun j =>
    LevyStochCalc.Poisson.measurable_compensatedProfile N _ a b
  refine ⟨?_, fun j => map_compensatedProfile_eq_nigCell N (hmem j) ha hab hα hδ (hchar j)⟩
  rw [iIndepFun_iff_charFun_pi fun j => (hLm j).aemeasurable]
  intro t
  have hR : ∏ i, charFun (P.map (LevyStochCalc.Poisson.compensatedProfile N
        (fun p : Fin J × ℝ => if p.1 = i then p.2 else 0) a b)) (t i)
      = ∏ i, Complex.exp (((b - a : ℝ) : ℂ)
        * ((δ * (α - Real.sqrt (α ^ 2 + t i ^ 2)) : ℝ) : ℂ)) :=
    Finset.prod_congr rfl fun i _ => by
      rw [charFun_map_compensatedProfile N (hmem i) ha hab.le, hchar i]
  rw [hR, ← Complex.exp_sum, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hG : MemLp (fun p : Fin J × ℝ => (fun k => t k) p.1 * p.2) 2 ν := by
    rw [hν]
    exact memLp_typeProfile hα hδ (fun k => t k)
  have hsum := LevyStochCalc.Poisson.compensatedProfile_finsetSum_smul N Finset.univ
    (fun j => t j) (f := fun j (p : Fin J × ℝ) => if p.1 = j then p.2 else 0)
    (fun j _ => hmem j) ha hab.le
  have hfun : (∑ j, (fun j => t j) j • fun (p : Fin J × ℝ) => if p.1 = j then p.2 else 0)
      = fun p : Fin J × ℝ => (fun k => t k) p.1 * p.2 := by
    funext p
    simp [Finset.sum_apply, mul_comm]
  rw [hfun] at hsum
  have hL : ∫ ω, Complex.exp (↑(inner ℝ (WithLp.toLp 2 fun j =>
        LevyStochCalc.Poisson.compensatedProfile N
          (fun p : Fin J × ℝ => if p.1 = j then p.2 else 0) a b ω) t) * Complex.I) ∂P
      = ∫ ω, Complex.exp (Complex.I * ((1 * LevyStochCalc.Poisson.compensatedProfile N
        (fun p : Fin J × ℝ => (fun k => t k) p.1 * p.2) a b ω : ℝ) : ℂ)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hsum] with ω hω
    rw [hω]
    simp [PiLp.inner_apply, Finset.sum_apply, mul_comm]
  rw [hL, LevyStochCalc.Poisson.integral_exp_I_mul_compensatedProfile_of_memLp N hG ha hab.le,
    integral_levyCharIntegrand_typeProfile hα hδ, Finset.mul_sum]
  simp

/-- The hypotheses of the NIG process clauses can be met: at `α = δ = 1` and `(a, b] = (0, 1]`,
some probability space carries a Poisson random measure with the NIG intensity, and one with
intensity counting measure on `J` types times the NIG measure. -/
theorem sec8_nig_process_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧
    (∃ hν : SigmaFinite (nigMeasure 1 1),
      letI := hν
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P),
        Nonempty (LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, w} P (nigMeasure 1 1))) ∧
    ∀ J : ℕ, ∃ hν : SigmaFinite ((Measure.count : Measure (Fin J)).prod (nigMeasure 1 1)),
      letI := hν
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P),
        Nonempty (LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, w} P
          ((Measure.count : Measure (Fin J)).prod (nigMeasure 1 1))) := by
  haveI := (sec8_nig_moments 1 1 one_pos one_pos).1
  exact ⟨one_pos, le_rfl, one_pos,
    ⟨inferInstance, LevyStochCalc.Poisson.PoissonRandomMeasure.exists_of_sigmaFinite.{0, w} _ _⟩,
    fun J => ⟨inferInstance,
      LevyStochCalc.Poisson.PoissonRandomMeasure.exists_of_sigmaFinite.{0, w} _ _⟩⟩

end Dissertation.Acceptance.B
