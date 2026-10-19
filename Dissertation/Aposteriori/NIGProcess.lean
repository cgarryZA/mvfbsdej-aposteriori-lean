/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.NIGDensity
import Dissertation.PaperSpec.B.Sec8NIGProcess
import LevyStochCalc.Poisson.CompensatedProfileMoments
import LevyStochCalc.Poisson.CompensatedProfileLinear
import LevyStochCalc.Poisson.ProfileExpVector

/-!
# Integrals behind the NIG Lévy process

The NIG density is the Gaussian variance mixture
`ν(e) = ∫_{v>0} (δ/(2π)) v^{−2} e^{−e²/(2v) − α²v/2} dv` off the origin, by the Bessel identity
`∫_{v>0} v^{−2} e^{−e²/(2v) − α²v/2} dv = (2α/|e|) K₁(α|e|)`. Integrating out the mark slice by
slice reduces the Lévy exponent to the Frullani integral
`∫_{v>0} v^{−3/2} (e^{−bv} − e^{−cv}) dv = 2√π (√c − √b)`. The law of a compensated profile
integral over `(a, b]` has characteristic function `exp ((b − a) ∫ (e^{iuf} − 1 − iuf) dν)`.

## Main statements

* `lintegral_bessel`, `ofReal_nigDensity` — the variance-mixture form of the NIG density.
* `lintegral_frullani`, `lintegral_nig_slice` — the integrals of the Lévy exponent.
* `im_levyCharIntegrand` — the imaginary part of the Lévy characteristic integrand.
* `charFun_map_compensatedProfile` — the characteristic function of a compensated profile
  integral.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace Dissertation.Aposteriori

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

/-- The imaginary part of the Lévy characteristic integrand is `sin (u x) − u x`. -/
theorem im_levyCharIntegrand (u x : ℝ) :
    (LevyStochCalc.Poisson.levyCharIntegrand u x).im = Real.sin (u * x) - u * x := by
  rw [LevyStochCalc.Poisson.levyCharIntegrand, Complex.sub_im, Complex.sub_im, Complex.one_im,
    mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  simp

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

end Dissertation.Aposteriori
