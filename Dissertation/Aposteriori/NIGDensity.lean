/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8NIG
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# The NIG mark density and the inverse-Gaussian mixture

The modified Bessel function `K₁(z) = ∫_{t>0} e^{−z cosh t} cosh t dt` is squeezed between
`e^{−z}/z` and `1/z`, from `sinh t ≤ cosh t ≤ 1 + sinh t` and
`∫_{t>0} e^{−c sinh t} cosh t = 1/c`. The NIG density `ν(e) = (δα/π) K₁(α|e|)/|e|` is measurable,
nonnegative and even. The inverse-Gaussian density `a (2πv³)^{−1/2} E(v)`,
`E(v) = exp(aα − a²/(2v) − α²v/2)`, integrates to one: the substitution `w = α√v − a/√v` carries
`∫ (α/(2√v) + a/(2v√v)) E(v) dv` to the Gaussian integral `√(2π)`, and the involution
`v ↦ (a/α)²/v` exchanges the two halves. Shifting `α` to `√(α² + u²)` gives the Laplace
transform `e^{a(α − √(α²+u²))}`.

## Main definitions

* `igExp` — the exponent `E(v)` of the inverse-Gaussian density.
* `igSubst` — the substitution `w = α√v − a/√v`.

## Main statements

* `nigK1_le`, `le_nigK1`, `nigK1_pos` — the bounds on `K₁`.
* `lintegral_mul_nigK1` — `∫_{x>0} x K₁(αx) dx = π / (2α²)`.
* `measurable_nigDensity`, `nigDensity_nonneg`, `nigDensity_neg` — the NIG density.
* `integral_odd_eq_zero`, `integral_count_prod` — odd integrands and integrals against counting
  measure.
* `integral_nigMixDensity`, `isProbabilityMeasure_nigMixMeasure` — the inverse-Gaussian law is a
  probability measure.
* `integral_exp_nigMixMeasure` — its Laplace transform.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace Dissertation.Aposteriori

open Dissertation.PaperSpec.B

/-- `sinh t → ∞` as `t → ∞`. -/
theorem tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun _ ht => Real.self_le_sinh_iff.mpr ht)
    tendsto_id

/-- The derivative of `t ↦ −e^{−c sinh t}/c` is `e^{−c sinh t} cosh t`. -/
theorem hasDerivAt_exp_neg_mul_sinh {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => -Real.exp (-c * Real.sinh t) / c)
      (Real.exp (-c * Real.sinh t) * Real.cosh t) t := by
  have h := (((Real.hasDerivAt_sinh t).const_mul (-c)).exp.neg).div_const c
  have e : -(Real.exp (-c * Real.sinh t) * (-c * Real.cosh t)) / c
      = Real.exp (-c * Real.sinh t) * Real.cosh t := by
    rw [div_eq_iff hc]
    ring
  rw [e] at h
  exact h

/-- `−e^{−c sinh t}/c → 0` as `t → ∞`, for `c > 0`. -/
theorem tendsto_exp_neg_mul_sinh {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => -Real.exp (-c * Real.sinh t) / c) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => -c * Real.sinh t) atTop atBot :=
    tendsto_sinh_atTop.const_mul_atTop_of_neg (by linarith)
  simpa using (Real.tendsto_exp_atBot.comp h1).neg.div_const c

/-- `∫_{t > 0} e^{-c sinh t} cosh t dt = 1/c` for `c > 0`. -/
theorem integral_exp_neg_mul_sinh_mul_cosh {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * Real.sinh t) * Real.cosh t = 1 / c := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (by fun_prop)
    (fun t _ => hasDerivAt_exp_neg_mul_sinh hc.ne' t) (fun t _ => by positivity)
    (tendsto_exp_neg_mul_sinh hc), Real.sinh_zero, mul_zero, Real.exp_zero]
  ring

/-- The integrand `t ↦ e^{-c sinh t} cosh t` is integrable on `(0, ∞)` for `c > 0`. -/
theorem integrableOn_exp_neg_mul_sinh_mul_cosh {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t => Real.exp (-c * Real.sinh t) * Real.cosh t) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (by fun_prop) (fun t _ => hasDerivAt_exp_neg_mul_sinh hc.ne' t)
    (fun t _ => by positivity) (tendsto_exp_neg_mul_sinh hc)

/-- `sinh t ≤ cosh t`. -/
theorem sinh_le_cosh (t : ℝ) : Real.sinh t ≤ Real.cosh t := by
  have := Real.cosh_sub_sinh t
  have := Real.exp_pos (-t)
  linarith

/-- `cosh t ≤ 1 + sinh t` for `t ≥ 0`. -/
theorem cosh_le_one_add_sinh {t : ℝ} (ht : 0 ≤ t) : Real.cosh t ≤ 1 + Real.sinh t := by
  have h1 := Real.cosh_sub_sinh t
  have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

/-- The integrand of `K₁` is integrable on `(0, ∞)` for `z > 0`. -/
theorem integrableOn_nigK1 {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => Real.exp (-z * Real.cosh t) * Real.cosh t) (Set.Ioi 0) := by
  refine (integrableOn_exp_neg_mul_sinh_mul_cosh hz).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [sinh_le_cosh t]))
    (Real.cosh_pos t).le

/-- `K₁(z) ≤ 1/z` for `z > 0`. -/
theorem nigK1_le {z : ℝ} (hz : 0 < z) : nigK1 z ≤ 1 / z := by
  rw [← integral_exp_neg_mul_sinh_mul_cosh hz]
  refine setIntegral_mono_on (integrableOn_nigK1 hz) (integrableOn_exp_neg_mul_sinh_mul_cosh hz)
    measurableSet_Ioi fun t _ => ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [sinh_le_cosh t]))
    (Real.cosh_pos t).le

/-- `e^{-z}/z ≤ K₁(z)` for `z > 0`. -/
theorem le_nigK1 {z : ℝ} (hz : 0 < z) : Real.exp (-z) / z ≤ nigK1 z := by
  have e : Real.exp (-z) / z
      = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z) * (Real.exp (-z * Real.sinh t) * Real.cosh t) := by
    rw [integral_const_mul, integral_exp_neg_mul_sinh_mul_cosh hz, mul_one_div]
  rw [e]
  refine setIntegral_mono_on ((integrableOn_exp_neg_mul_sinh_mul_cosh hz).const_mul _)
    (integrableOn_nigK1 hz) measurableSet_Ioi fun t ht => ?_
  rw [← mul_assoc, ← Real.exp_add]
  gcongr
  have := cosh_le_one_add_sinh (le_of_lt ht)
  nlinarith

/-- `K₁(z) > 0` for `z > 0`. -/
theorem nigK1_pos {z : ℝ} (hz : 0 < z) : 0 < nigK1 z :=
  (div_pos (Real.exp_pos _) hz).trans_le (le_nigK1 hz)

/-- `∫_{t > 0} 1/cosh t dt = π/2`. -/
theorem integral_inv_cosh : ∫ t in Set.Ioi (0 : ℝ), (Real.cosh t)⁻¹ = Real.pi / 2 := by
  have hd : ∀ t, HasDerivAt (fun t => Real.arctan (Real.sinh t)) (Real.cosh t)⁻¹ t := fun t => by
    have h := (Real.hasDerivAt_sinh t).arctan
    have e : 1 / (1 + Real.sinh t ^ 2) * Real.cosh t = (Real.cosh t)⁻¹ := by
      rw [← Real.cosh_sq', sq]
      have := (Real.cosh_pos t).ne'
      field_simp
    rwa [e] at h
  have hlim : Tendsto (fun t => Real.arctan (Real.sinh t)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_sinh_atTop
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (by fun_prop) (fun t _ => hd t)
    (fun t _ => (inv_pos.mpr (Real.cosh_pos t)).le) hlim, Real.sinh_zero, Real.arctan_zero,
    sub_zero]

/-- `t ↦ 1/cosh t` is integrable on `(0, ∞)`. -/
theorem integrableOn_inv_cosh : IntegrableOn (fun t => (Real.cosh t)⁻¹) (Set.Ioi 0) := by
  have hd : ∀ t, HasDerivAt (fun t => Real.arctan (Real.sinh t)) (Real.cosh t)⁻¹ t := fun t => by
    have h := (Real.hasDerivAt_sinh t).arctan
    have e : 1 / (1 + Real.sinh t ^ 2) * Real.cosh t = (Real.cosh t)⁻¹ := by
      rw [← Real.cosh_sq', sq]
      have := (Real.cosh_pos t).ne'
      field_simp
    rwa [e] at h
  exact integrableOn_Ioi_deriv_of_nonneg (by fun_prop) (fun t _ => hd t)
    (fun t _ => (inv_pos.mpr (Real.cosh_pos t)).le)
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_sinh_atTop)

/-- `∫_{x > 0} x e^{-cx} dx = 1/c²` for `c > 0`. -/
theorem integral_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-c * x) = 1 / c ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := c) two_pos hc
  have e : (fun t : ℝ => t ^ ((2 : ℝ) - 1) * Real.exp (-(c * t)))
      = fun t => t * Real.exp (-c * t) := by
    funext t
    norm_num [neg_mul]
  rw [e, Real.Gamma_two, mul_one] at h
  rw [h, Real.rpow_two, div_pow, one_pow]

/-- A lower integral of a function of `|x|` over `ℝ` is twice the lower integral over
`(0, ∞)`. -/
theorem lintegral_comp_abs {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f |x| = 2 * ∫⁻ x in Set.Ioi 0, f x := by
  have h1 : ∫⁻ x in Set.Ioi 0, f |x| = ∫⁻ x in Set.Ioi 0, f x :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos hx]
  have h2 : ∫⁻ x in Set.Iic 0, f |x| = ∫⁻ x in Set.Ioi 0, f x := by
    have hm : Measurable fun x : ℝ => f |x| := hf.comp measurable_abs
    calc ∫⁻ x in Set.Iic 0, f |x|
        = ∫⁻ x in Set.Iic 0, f |x| ∂(Measure.map (fun x : ℝ => -x) volume) := by
          rw [Measure.map_neg_eq_self]
      _ = ∫⁻ x in (fun x : ℝ => -x) ⁻¹' Set.Iic 0, f |-x| := by
          rw [setLIntegral_map measurableSet_Iic hm measurable_neg]
      _ = ∫⁻ x in Set.Ici 0, f x := by
          simp only [Set.neg_preimage, Set.neg_Iic, neg_zero, abs_neg]
          exact setLIntegral_congr_fun measurableSet_Ici fun x hx => by rw [abs_of_nonneg hx]
      _ = ∫⁻ x in Set.Ioi 0, f x := setLIntegral_congr Ioi_ae_eq_Ici.symm
  rw [← lintegral_add_compl _ measurableSet_Ioi, Set.compl_Ioi, h1, h2, two_mul]

/-- A nonnegative function with a positive integral is integrable. -/
theorem integrable_of_integral_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (h : 0 < ∫ x, f x ∂μ) : Integrable f μ := by
  by_contra hni
  rw [integral_undef hni] at h
  exact lt_irrefl 0 h

/-- `K₁` is strongly measurable. -/
theorem stronglyMeasurable_nigK1 : StronglyMeasurable nigK1 := by
  have h : StronglyMeasurable fun p : ℝ × ℝ => Real.exp (-p.1 * Real.cosh p.2) * Real.cosh p.2 :=
    (by fun_prop : Continuous fun p : ℝ × ℝ =>
      Real.exp (-p.1 * Real.cosh p.2) * Real.cosh p.2).stronglyMeasurable
  exact h.integral_prod_right' (ν := volume.restrict (Set.Ioi (0 : ℝ)))

/-- The NIG density is measurable. -/
theorem measurable_nigDensity (α δ : ℝ) : Measurable (nigDensity α δ) := by
  unfold nigDensity
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact ((measurable_const.mul (stronglyMeasurable_nigK1.measurable.comp
    (measurable_const.mul measurable_abs))).div measurable_abs)

/-- `∫_{x > 0} x K₁(αx) dx = π/(2α²)` for `α > 0`, as a lower integral. -/
theorem lintegral_mul_nigK1 {α : ℝ} (hα : 0 < α) :
    ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * nigK1 (α * x))
      = ENNReal.ofReal (Real.pi / (2 * α ^ 2)) := by
  have step1 : ∀ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (x * nigK1 (α * x))
      = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal
        (x * (Real.exp (-(α * x) * Real.cosh t) * Real.cosh t)) := fun x hx => by
    have hx' : (0 : ℝ) < α * x := mul_pos hα hx
    rw [nigK1, ← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal ((integrableOn_nigK1 hx').const_mul x)
      (Eventually.of_forall fun t => mul_nonneg (le_of_lt hx) (by positivity))
  rw [setLIntegral_congr_fun measurableSet_Ioi step1]
  rw [lintegral_lintegral_swap (by
    exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
      p.1 * (Real.exp (-(α * p.1) * Real.cosh p.2) * Real.cosh p.2)).measurable.ennreal_ofReal
      |>.aemeasurable)]
  have step2 : ∀ t ∈ Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ioi 0, ENNReal.ofReal
      (x * (Real.exp (-(α * x) * Real.cosh t) * Real.cosh t))
      = ENNReal.ofReal (α⁻¹ ^ 2 * (Real.cosh t)⁻¹) := fun t _ => by
    have hc : 0 < α * Real.cosh t := mul_pos hα (Real.cosh_pos t)
    have hI := integral_mul_exp_neg_mul hc
    have hint : IntegrableOn (fun x => x * Real.exp (-(α * Real.cosh t) * x)) (Set.Ioi 0) :=
      integrable_of_integral_pos (by rw [hI]; positivity)
    have e : ∀ x, x * (Real.exp (-(α * x) * Real.cosh t) * Real.cosh t)
        = Real.cosh t * (x * Real.exp (-(α * Real.cosh t) * x)) := fun x => by ring_nf
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _), integral_const_mul, hI]
    · congr 1
      have := (Real.cosh_pos t).ne'
      field_simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      positivity
  rw [setLIntegral_congr_fun measurableSet_Ioi step2,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_inv_cosh.const_mul _)
      (Eventually.of_forall fun t => by positivity), integral_const_mul, integral_inv_cosh]
  congr 1
  field_simp

/-- `∫_{(0, 1]} 1/x dx = ∞` as a lower integral. -/
theorem lintegral_inv_Ioc_eq_top : ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal x⁻¹ = ⊤ := by
  by_contra h
  have hi : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc 0 1) := by
    refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    have e : ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖x⁻¹‖ₑ = ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal x⁻¹ :=
      setLIntegral_congr_fun measurableSet_Ioc fun x hx =>
        Real.enorm_eq_ofReal (inv_nonneg.mpr hx.1.le)
    rw [HasFiniteIntegral, e]
    exact lt_top_iff_ne_top.mpr h
  have := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  rw [intervalIntegrable_inv_iff] at this
  simp at this

/-- The NIG density is nonnegative. -/
theorem nigDensity_nonneg {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (e : ℝ) : 0 ≤ nigDensity α δ e := by
  unfold nigDensity
  split_ifs with he
  · exact le_rfl
  · have := nigK1_pos (mul_pos hα (abs_pos.mpr he))
    have := abs_pos.mpr he
    positivity

/-- The NIG density is even. -/
theorem nigDensity_neg (α δ e : ℝ) : nigDensity α δ (-e) = nigDensity α δ e := by
  simp [nigDensity, abs_neg, neg_eq_zero]

/-- An odd function integrates to zero against Lebesgue measure on `ℝ`. -/
theorem integral_odd_eq_zero {g : ℝ → ℝ} (hg : ∀ x, g (-x) = -g x) : ∫ x, g x = 0 := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding g
  simp only [hg, integral_neg] at h
  linarith

/-- An integral over `Fin J × ℝ` against counting measure on the first factor is the sum of the
integrals of the slices. -/
theorem integral_count_prod {J : ℕ} {μ : Measure ℝ} [SigmaFinite μ] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : Fin J × ℝ → F}
    (hf : ∀ j, Integrable (fun e => f (j, e)) μ)
    (hm : AEStronglyMeasurable f ((Measure.count : Measure (Fin J)).prod μ)) :
    ∫ p, f p ∂((Measure.count : Measure (Fin J)).prod μ) = ∑ j, ∫ e, f (j, e) ∂μ := by
  have hi : Integrable f ((Measure.count : Measure (Fin J)).prod μ) := by
    rw [integrable_prod_iff hm]
    exact ⟨Eventually.of_forall hf, Integrable.of_finite⟩
  rw [integral_prod f hi, integral_count]

/-- The exponent of the inverse-Gaussian density, `E(v) = exp(aα − a²/(2v) − α²v/2)`. -/
noncomputable def igExp (α a v : ℝ) : ℝ := Real.exp (a * α - a ^ 2 / (2 * v) - α ^ 2 * v / 2)

/-- The substitution `φ(v) = α√v − a/√v`. -/
noncomputable def igSubst (α a v : ℝ) : ℝ := α * Real.sqrt v - a / Real.sqrt v

theorem hasDerivAt_igSubst {α a v : ℝ} (hv : 0 < v) :
    HasDerivAt (igSubst α a)
      (α / (2 * Real.sqrt v) + a / (2 * v * Real.sqrt v)) v := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have h1 := (Real.hasDerivAt_sqrt hv.ne').const_mul α
  have h2 := ((Real.hasDerivAt_sqrt hv.ne').inv hs.ne').const_mul a
  have h := h1.sub h2
  have hf : ((fun y => α * Real.sqrt y) - fun y => a * (fun x => Real.sqrt x)⁻¹ y)
      = igSubst α a := by
    funext y
    simp [igSubst, div_eq_mul_inv]
  have hd : α * (1 / (2 * Real.sqrt v)) - a * (-(1 / (2 * Real.sqrt v)) / Real.sqrt v ^ 2)
      = α / (2 * Real.sqrt v) + a / (2 * v * Real.sqrt v) := by
    obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ v = t ^ 2 := ⟨_, hs, (Real.sq_sqrt hv.le).symm⟩
    rw [Real.sqrt_sq ht.le]
    field_simp
    ring
  rw [hf, hd] at h
  exact h

theorem igSubst_sq {α a v : ℝ} (hv : 0 < v) :
    -(1 / 2) * igSubst α a v ^ 2 = a * α - a ^ 2 / (2 * v) - α ^ 2 * v / 2 := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ v = t ^ 2 := ⟨_, hs, (Real.sq_sqrt hv.le).symm⟩
  unfold igSubst
  rw [Real.sqrt_sq ht.le]
  field_simp
  ring

theorem strictMonoOn_igSubst {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    StrictMonoOn (igSubst α a) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hy' : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hlt : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt (le_of_lt hx) hxy
  unfold igSubst
  have h1 : α * Real.sqrt x < α * Real.sqrt y := by gcongr
  have h2 : a / Real.sqrt y < a / Real.sqrt x := div_lt_div_of_pos_left ha hx' hlt
  linarith

theorem igSubst_image {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    igSubst α a '' Set.Ioi 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ?_
  set s := (w + Real.sqrt (w ^ 2 + 4 * a * α)) / (2 * α) with hs
  have hd : 0 ≤ w ^ 2 + 4 * a * α := by positivity
  have hroot : Real.sqrt (w ^ 2 + 4 * a * α) ^ 2 = w ^ 2 + 4 * a * α := Real.sq_sqrt hd
  have hgt : |w| < Real.sqrt (w ^ 2 + 4 * a * α) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hspos : 0 < s := by
    rw [hs]
    have := neg_abs_le w
    apply div_pos _ (by positivity)
    linarith
  refine ⟨s ^ 2, pow_pos hspos 2, ?_⟩
  unfold igSubst
  rw [Real.sqrt_sq hspos.le]
  have hq : α * s ^ 2 - w * s - a = 0 := by
    have e : α * s ^ 2 - w * s - a
        = (Real.sqrt (w ^ 2 + 4 * a * α) ^ 2 - (w ^ 2 + 4 * a * α)) / (4 * α) := by
      rw [hs]
      field_simp
      ring
    rw [e, hroot, sub_self, zero_div]
  field_simp
  nlinarith [hq]

/-- `∫_{v>0} (α/(2√v) + a/(2v√v)) E(v) dv = √(2π)`. -/
theorem integral_igSubst_deriv_mul_igExp {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ∫ v in Set.Ioi (0 : ℝ), (α / (2 * Real.sqrt v) + a / (2 * v * Real.sqrt v)) * igExp α a v
      = Real.sqrt (2 * Real.pi) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun v (hv : 0 < v) => (hasDerivAt_igSubst (α := α) (a := a) hv).hasDerivWithinAt)
    (strictMonoOn_igSubst hα ha).injOn (fun w => Real.exp (-(1 / 2) * w ^ 2))
  rw [igSubst_image hα ha, Measure.restrict_univ, integral_gaussian] at h
  rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  simp only [smul_eq_mul]
  rw [abs_of_pos (by positivity), igExp, ← igSubst_sq hv]

/-- The symmetry `v ↦ (a/α)²/v` exchanges the two halves of the inverse-Gaussian integrand. -/
theorem integral_igExp_halves {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ∫ v in Set.Ioi (0 : ℝ), a / (2 * v * Real.sqrt v) * igExp α a v
      = ∫ v in Set.Ioi (0 : ℝ), α / (2 * Real.sqrt v) * igExp α a v := by
  set c := (a / α) ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hder : ∀ v ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun v => c / v) (-c / v ^ 2)
      (Set.Ioi 0) v := fun v hv => by
    have h := (hasDerivAt_inv (Set.mem_Ioi.mp hv).ne').const_mul c
    have e1 : (fun y => c * y⁻¹) = fun v => c / v := by
      funext y
      rw [div_eq_mul_inv]
    have e2 : c * -(v ^ 2)⁻¹ = -c / v ^ 2 := by ring
    rw [e1, e2] at h
    exact h.hasDerivWithinAt
  have hinj : Set.InjOn (fun v => c / v) (Set.Ioi 0) := fun x hx y hy hxy => by
    have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    have hy0 : y ≠ 0 := (Set.mem_Ioi.mp hy).ne'
    calc x = c / (c / x) := by field_simp
      _ = c / (c / y) := by rw [show c / x = c / y from hxy]
      _ = y := by field_simp
  have himg : (fun v => c / v) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext w
    refine ⟨fun ⟨v, hv, hw⟩ => hw ▸ div_pos hc0 hv, fun hw => ⟨c / w, div_pos hc0 hw, ?_⟩⟩
    have := (Set.mem_Ioi.mp hw).ne'
    simp only
    field_simp
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj
    (fun v => a / (2 * v * Real.sqrt v) * igExp α a v)
  rw [himg] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
  simp only [smul_eq_mul]
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ v = t ^ 2 :=
    ⟨_, Real.sqrt_pos.mpr hv, (Real.sq_sqrt hv.le).symm⟩
  have hr : 0 < a / (α * t) := by positivity
  have hct : c / t ^ 2 = (a / (α * t)) ^ 2 := by
    rw [hc]
    field_simp
  rw [hct, Real.sqrt_sq hr.le, Real.sqrt_sq ht.le, neg_div, abs_neg,
    abs_of_pos (by positivity)]
  have hE : igExp α a ((a / (α * t)) ^ 2) = igExp α a (t ^ 2) := by
    unfold igExp
    congr 1
    field_simp
    ring
  rw [hE, hc]
  field_simp

/-- `∫_{v>0} a/(2v√v) E(v) dv = √(2π)/2`. -/
theorem integral_igExp_half {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ∫ v in Set.Ioi (0 : ℝ), a / (2 * v * Real.sqrt v) * igExp α a v
      = Real.sqrt (2 * Real.pi) / 2 := by
  have htot := integral_igSubst_deriv_mul_igExp hα ha
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hint : IntegrableOn (fun v => (α / (2 * Real.sqrt v) + a / (2 * v * Real.sqrt v))
      * igExp α a v) (Set.Ioi 0) := integrable_of_integral_pos (by rw [htot]; exact hpos)
  have hmeasA : AEStronglyMeasurable (fun v => α / (2 * Real.sqrt v) * igExp α a v)
      (volume.restrict (Set.Ioi 0)) := by
    unfold igExp
    fun_prop
  have hmeasB : AEStronglyMeasurable (fun v => a / (2 * v * Real.sqrt v) * igExp α a v)
      (volume.restrict (Set.Ioi 0)) := by
    unfold igExp
    fun_prop
  have hdom : ∀ v ∈ Set.Ioi (0 : ℝ), 0 ≤ α / (2 * Real.sqrt v) * igExp α a v
      ∧ 0 ≤ a / (2 * v * Real.sqrt v) * igExp α a v := fun v (hv : 0 < v) => by
    have := Real.sqrt_pos.mpr hv
    exact ⟨by unfold igExp; positivity, by unfold igExp; positivity⟩
  have hA : IntegrableOn (fun v => α / (2 * Real.sqrt v) * igExp α a v) (Set.Ioi 0) := by
    refine hint.mono' hmeasA ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (hdom v hv).1, add_mul]
    linarith [(hdom v hv).2]
  have hB : IntegrableOn (fun v => a / (2 * v * Real.sqrt v) * igExp α a v) (Set.Ioi 0) := by
    refine hint.mono' hmeasB ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (hdom v hv).2, add_mul]
    linarith [(hdom v hv).1]
  have hsplit := integral_add hA hB
  simp only [← add_mul] at hsplit
  rw [htot, ← integral_igExp_halves hα ha] at hsplit
  linarith

/-- The inverse-Gaussian density through the two halves of the substitution. -/
theorem nigMixDensity_eq {α a v : ℝ} (hv : 0 < v) :
    nigMixDensity α a v
      = 2 / Real.sqrt (2 * Real.pi) * (a / (2 * v * Real.sqrt v) * igExp α a v) := by
  have hs : Real.sqrt (2 * Real.pi * v ^ 3) = Real.sqrt (2 * Real.pi) * (v * Real.sqrt v) := by
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 * Real.pi by positivity) (v ^ 3),
      show v ^ 3 = v ^ 2 * v by ring, Real.sqrt_mul (sq_nonneg v) v, Real.sqrt_sq hv.le]
  have h2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h3 : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  rw [nigMixDensity, if_pos hv, igExp, hs]
  field_simp

/-- The inverse-Gaussian density vanishes off `(0, ∞)`. -/
theorem nigMixDensity_of_nonpos {α a v : ℝ} (hv : v ≤ 0) : nigMixDensity α a v = 0 := by
  rw [nigMixDensity, if_neg (not_lt.mpr hv)]

theorem nigMixDensity_nonneg {α a v : ℝ} (ha : 0 < a) : 0 ≤ nigMixDensity α a v := by
  unfold nigMixDensity
  split_ifs
  · positivity
  · exact le_rfl

theorem measurable_nigMixDensity (α a : ℝ) : Measurable (nigMixDensity α a) := by
  unfold nigMixDensity
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

/-- The inverse-Gaussian density integrates to one. -/
theorem integral_nigMixDensity {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ∫ v, nigMixDensity α a v = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi 0)
    fun v hv => nigMixDensity_of_nonpos (not_lt.mp hv),
    setIntegral_congr_fun measurableSet_Ioi fun v hv => nigMixDensity_eq hv,
    integral_const_mul, integral_igExp_half hα ha]
  have h2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  field_simp

theorem integrable_nigMixDensity {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    Integrable (nigMixDensity α a) :=
  integrable_of_integral_pos (by rw [integral_nigMixDensity hα ha]; exact one_pos)

theorem isProbabilityMeasure_nigMixMeasure {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    IsProbabilityMeasure (nigMixMeasure α a) := by
  constructor
  rw [nigMixMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_nigMixDensity hα ha)
      (Eventually.of_forall fun _ => nigMixDensity_nonneg ha), integral_nigMixDensity hα ha,
    ENNReal.ofReal_one]

/-- The Laplace transform of the inverse-Gaussian law: `∫ e^{−u²v/2} dIG = e^{a(α − √(α²+u²))}`. -/
theorem integral_exp_nigMixMeasure {α a : ℝ} (hα : 0 < α) (ha : 0 < a) (u : ℝ) :
    ∫ v, Real.exp (-(u ^ 2) * v / 2) ∂nigMixMeasure α a
      = Real.exp (a * (α - Real.sqrt (α ^ 2 + u ^ 2))) := by
  set α' := Real.sqrt (α ^ 2 + u ^ 2) with hα'
  have hα'pos : 0 < α' := Real.sqrt_pos.mpr (by positivity)
  have hα'sq : α' ^ 2 = α ^ 2 + u ^ 2 := Real.sq_sqrt (by positivity)
  rw [nigMixMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_nigMixDensity α a).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hpt : ∀ v, (ENNReal.ofReal (nigMixDensity α a v)).toReal • Real.exp (-(u ^ 2) * v / 2)
      = Real.exp (a * (α - α')) * nigMixDensity α' a v := fun v => by
    rw [ENNReal.toReal_ofReal (nigMixDensity_nonneg ha), smul_eq_mul]
    by_cases hv : 0 < v
    · rw [nigMixDensity, nigMixDensity, if_pos hv, if_pos hv]
      have : Real.exp (a * α - a ^ 2 / (2 * v) - α ^ 2 * v / 2) * Real.exp (-(u ^ 2) * v / 2)
          = Real.exp (a * (α - α')) * Real.exp (a * α' - a ^ 2 / (2 * v) - α' ^ 2 * v / 2) := by
        rw [← Real.exp_add, ← Real.exp_add, hα'sq]
        congr 1
        ring
      rw [mul_assoc, this]
      ring
    · rw [nigMixDensity_of_nonpos (not_lt.mp hv), nigMixDensity_of_nonpos (not_lt.mp hv)]
      ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_nigMixDensity hα'pos ha, mul_one]

end Dissertation.Aposteriori
