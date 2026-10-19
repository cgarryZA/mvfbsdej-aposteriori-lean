/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8NIG

/-!
# The NIG mark distribution of §8.1.6: proofs

The modified Bessel function `K₁(z) = ∫_{t>0} e^{−z cosh t} cosh t dt` is squeezed between
`e^{−z}/z` and `1/z`, from `sinh t ≤ cosh t ≤ 1 + sinh t` and `∫_{t>0} e^{−c sinh t} cosh t = 1/c`;
it also satisfies `K₁(z) ≤ (2/z) e^{−z/2}`. So `z K₁(z) → 1` at `0⁺`, the NIG density
`ν(e) = (δα/π) K₁(α|e|)/|e|` has infinite mass and first absolute moment, and, by Tonelli in
`(x, t)` with `∫_{x>0} x e^{−cx} = 1/c²` and `∫_{t>0} sech t = π/2`, second moment `δ/α`. The
density is even, so every symmetric cutoff has a zero compensator, and the small-jump quadratic
energy is at most `2δη/π`. Disjoint normalised types are orthonormal in `L²(count ⊗ ν)`.

The inverse-Gaussian density `a (2πv³)^{−1/2} E(v)`, `E(v) = exp(aα − a²/(2v) − α²v/2)`,
integrates to one: the substitution `w = α√v − a/√v` carries
`∫ (α/(2√v) + a/(2v√v)) E(v) dv` to the Gaussian integral `√(2π)`, and the involution
`v ↦ (a/α)²/v` exchanges the two halves. Shifting `α` to `√(α² + u²)` gives the Laplace transform
`e^{a(α − √(α²+u²))}`, and Fubini with the Gaussian characteristic function gives that of
`√V ξ`.

## Main statements

* `Dissertation.Acceptance.B.le_nigK1`, `Dissertation.Acceptance.B.nigK1_le` — the bounds on `K₁`.
* `Dissertation.Acceptance.B.sec8_nig_asymptotic`, `sec8_nig_moments`, `sec8_nig_cutoff`,
  `sec8_nig_types`, `sec8_nig_mixture` — the clauses of §8.1.6.
* `Dissertation.Acceptance.B.sec8_nig_hypotheses`, `sec8_nig_types_hypotheses` — their hypotheses
  hold.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace Dissertation.Acceptance.B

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

/-- `K₁(z) ≤ (2/z) e^{-z/2}` for `z > 0`. -/
theorem nigK1_le_exp {z : ℝ} (hz : 0 < z) : nigK1 z ≤ 2 / z * Real.exp (-z / 2) := by
  have hz2 : 0 < z / 2 := by linarith
  have e : 2 / z * Real.exp (-z / 2) = ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-z / 2) * (Real.exp (-(z / 2) * Real.sinh t) * Real.cosh t) := by
    rw [integral_const_mul, integral_exp_neg_mul_sinh_mul_cosh hz2]
    field_simp
  rw [e]
  refine setIntegral_mono_on (integrableOn_nigK1 hz)
    ((integrableOn_exp_neg_mul_sinh_mul_cosh hz2).const_mul _) measurableSet_Ioi fun t ht => ?_
  rw [← mul_assoc, ← Real.exp_add]
  gcongr
  have h1 := sinh_le_cosh t
  have h2 := Real.one_le_cosh t
  nlinarith

/-- `K₁(z) > 0` for `z > 0`. -/
theorem nigK1_pos {z : ℝ} (hz : 0 < z) : 0 < nigK1 z :=
  (div_pos (Real.exp_pos _) hz).trans_le (le_nigK1 hz)

/-- §8.1.6: `z K₁(z) → 1` as `z → 0⁺`, and `e² ν(e) → δ/π` as `e → 0`. -/
theorem sec8_nig_asymptotic : PaperSpec.B.sec8_nig_asymptotic := by
  have hK : Tendsto (fun z => z * nigK1 z) (𝓝[>] 0) (𝓝 1) := by
    have hlow : Tendsto (fun z => Real.exp (-z)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have := (Real.continuous_exp.comp continuous_neg).tendsto 0
      simp only [Function.comp_def, neg_zero, Real.exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      have := le_nigK1 hz
      rw [div_le_iff₀ hz] at this
      linarith
    · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      have := nigK1_le hz
      rw [le_div_iff₀ hz] at this
      linarith
  refine ⟨hK, fun α δ hα hδ => ?_⟩
  have hmap : Tendsto (fun e : ℝ => α * |e|) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun e : ℝ => α * |e| := continuous_const.mul continuous_abs
      have := hc.tendsto 0
      simp only [abs_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e (he : e ≠ 0)
      exact mul_pos hα (abs_pos.mpr he)
  have := (hK.comp hmap).const_mul (δ / Real.pi)
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e (he : e ≠ 0)
  simp only [Function.comp, nigDensity, if_neg he]
  have hea : 0 < |e| := abs_pos.mpr he
  have hsq : e ^ 2 = |e| * |e| := by rw [← sq_abs]; ring
  rw [hsq]
  field_simp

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

/-- §8.1.6: the NIG Lévy measure is σ-finite with no atom at the origin, infinite total mass
and first absolute moment, and second moment `δ/α`. -/
theorem sec8_nig_moments : PaperSpec.B.sec8_nig_moments := by
  intro α δ hα hδ
  have hmeas := measurable_nigDensity α δ
  have hd0 := nigDensity_nonneg hα hδ
  have hlow : ∀ e ∈ Set.Ioc (0 : ℝ) 1, δ * Real.exp (-α) / Real.pi * e⁻¹
      ≤ nigDensity α δ e * |e| ∧ nigDensity α δ e * |e| ≤ nigDensity α δ e := fun e he => by
    have he0 : 0 < e := he.1
    have hae : 0 < α * e := mul_pos hα he0
    have hK := le_nigK1 hae
    have hd : nigDensity α δ e * |e| = δ * α / Real.pi * nigK1 (α * e) := by
      simp only [nigDensity, if_neg he0.ne', abs_of_pos he0]
      field_simp
    refine ⟨?_, ?_⟩
    · rw [hd]
      have hexp : Real.exp (-α) ≤ Real.exp (-(α * e)) :=
        Real.exp_le_exp.mpr (by nlinarith [he.2])
      have hpi := Real.pi_pos
      calc δ * Real.exp (-α) / Real.pi * e⁻¹
          ≤ δ * Real.exp (-(α * e)) / Real.pi * e⁻¹ := by gcongr
        _ = δ * α / Real.pi * (Real.exp (-(α * e)) / (α * e)) := by field_simp
        _ ≤ δ * α / Real.pi * nigK1 (α * e) := by gcongr
    · calc nigDensity α δ e * |e| ≤ nigDensity α δ e * 1 := by
            gcongr
            · exact hd0 e
            · rw [abs_of_pos he0]; exact he.2
        _ = nigDensity α δ e := mul_one _
  have hc : 0 < δ * Real.exp (-α) / Real.pi := by have := Real.pi_pos; positivity
  have htop : ∫⁻ e in Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (δ * Real.exp (-α) / Real.pi * e⁻¹) = ⊤ := by
    simp_rw [ENNReal.ofReal_mul hc.le]
    rw [lintegral_const_mul _ measurable_inv.ennreal_ofReal, lintegral_inv_Ioc_eq_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  refine ⟨SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top, ?_, ?_, ?_, ?_⟩
  · exact withDensity_absolutelyContinuous _ _ (Real.volume_singleton)
  · rw [nigMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine eq_top_iff.mpr (htop.symm.le.trans ((setLIntegral_mono hmeas.ennreal_ofReal
      fun e he => ENNReal.ofReal_le_ofReal ((hlow e he).1.trans (hlow e he).2)).trans
      (setLIntegral_le_lintegral _ _)))
  · rw [nigMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas.ennreal_ofReal
      measurable_abs.ennreal_ofReal]
    refine eq_top_iff.mpr (htop.symm.le.trans ((setLIntegral_mono
      (hmeas.ennreal_ofReal.mul measurable_abs.ennreal_ofReal) fun e he => ?_).trans
      (setLIntegral_le_lintegral _ _)))
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hd0 e)]
    exact ENNReal.ofReal_le_ofReal (hlow e he).1
  · rw [nigMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas.ennreal_ofReal
      (continuous_pow 2).measurable.ennreal_ofReal]
    have hpt : ∀ e : ℝ, ((fun e => ENNReal.ofReal (nigDensity α δ e))
        * fun e => ENNReal.ofReal (e ^ 2)) e
        = ENNReal.ofReal (δ * α / Real.pi * (|e| * nigK1 (α * |e|))) := fun e => by
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hd0 e)]
      congr 1
      by_cases he : e = 0
      · simp [nigDensity, he]
      · simp only [nigDensity, if_neg he]
        have := abs_pos.mpr he
        rw [← sq_abs]
        field_simp
    simp_rw [hpt]
    have hm : Measurable fun x : ℝ => ENNReal.ofReal (δ * α / Real.pi * (x * nigK1 (α * x))) :=
      (measurable_const.mul (measurable_id.mul (stronglyMeasurable_nigK1.measurable.comp
        (measurable_const.mul measurable_id)))).ennreal_ofReal
    rw [lintegral_comp_abs hm]
    have hcoef : 0 ≤ δ * α / Real.pi := by have := Real.pi_pos; positivity
    simp_rw [ENNReal.ofReal_mul hcoef]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_nigK1 hα,
      ← ENNReal.ofReal_mul hcoef]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    have := Real.pi_pos.ne'
    field_simp

/-- The NIG density is even. -/
theorem nigDensity_neg (α δ e : ℝ) : nigDensity α δ (-e) = nigDensity α δ e := by
  simp [nigDensity, abs_neg, neg_eq_zero]

/-- An odd function integrates to zero against Lebesgue measure on `ℝ`. -/
theorem integral_odd_eq_zero {g : ℝ → ℝ} (hg : ∀ x, g (-x) = -g x) : ∫ x, g x = 0 := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding g
  simp only [hg, integral_neg] at h
  linarith

/-- §8.1.6: every symmetric cutoff of the NIG measure has an integrable, zero compensator,
and the small-jump quadratic energy vanishes with the cutoff. -/
theorem sec8_nig_cutoff : PaperSpec.B.sec8_nig_cutoff := by
  intro α δ hα hδ
  obtain ⟨-, -, -, -, h2⟩ := sec8_nig_moments α δ hα hδ
  have hmeas := measurable_nigDensity α δ
  have hd0 := nigDensity_nonneg hα hδ
  refine ⟨fun η hη => ⟨?_, ?_⟩, ?_⟩
  · have hS : MeasurableSet {e : ℝ | η < |e|} := measurableSet_lt measurable_const measurable_abs
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ e in {e : ℝ | η < |e|}, ‖e‖ₑ ∂nigMeasure α δ
        ≤ ∫⁻ e in {e : ℝ | η < |e|}, ENNReal.ofReal η⁻¹ * ENNReal.ofReal (e ^ 2)
            ∂nigMeasure α δ := setLIntegral_mono' hS fun e (he : η < |e|) => by
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (inv_nonneg.mpr hη.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs, inv_mul_eq_div, le_div_iff₀ hη]
          nlinarith [abs_nonneg e]
      _ ≤ ∫⁻ e, ENNReal.ofReal η⁻¹ * ENNReal.ofReal (e ^ 2) ∂nigMeasure α δ :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal η⁻¹ * ENNReal.ofReal (δ / α) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · have hS : MeasurableSet {e : ℝ | η < |e|} := measurableSet_lt measurable_const measurable_abs
    rw [← integral_indicator hS, nigMeasure, integral_withDensity_eq_integral_toReal_smul
      hmeas.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_odd_eq_zero fun e => ?_
    simp only [ENNReal.toReal_ofReal (hd0 _), smul_eq_mul, nigDensity_neg, Set.indicator,
      Set.mem_setOf_eq, abs_neg]
    split_ifs <;> ring
  · have hb : ∀ η : ℝ, 0 < η → ∫⁻ e in {e : ℝ | |e| ≤ η}, ENNReal.ofReal (e ^ 2) ∂nigMeasure α δ
        ≤ ENNReal.ofReal (δ / Real.pi) * ENNReal.ofReal (2 * η) := fun η hη => by
      have hS : MeasurableSet {e : ℝ | |e| ≤ η} := measurableSet_le measurable_abs measurable_const
      rw [nigMeasure, setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas.ennreal_ofReal
        (continuous_pow 2).measurable.ennreal_ofReal hS]
      calc ∫⁻ e in {e : ℝ | |e| ≤ η},
            ((fun e => ENNReal.ofReal (nigDensity α δ e)) * fun e => ENNReal.ofReal (e ^ 2)) e
          ≤ ∫⁻ e in {e : ℝ | |e| ≤ η}, ENNReal.ofReal (δ / Real.pi) :=
            setLIntegral_mono' hS fun e _ => by
              simp only [Pi.mul_apply]
              rw [← ENNReal.ofReal_mul (hd0 e)]
              refine ENNReal.ofReal_le_ofReal ?_
              by_cases he : e = 0
              · simp [nigDensity, he]
                have := Real.pi_pos
                positivity
              · have hae : 0 < α * |e| := mul_pos hα (abs_pos.mpr he)
                have hK := nigK1_le hae
                have h1 : nigDensity α δ e * e ^ 2
                    = δ / Real.pi * (α * |e| * nigK1 (α * |e|)) := by
                  simp only [nigDensity, if_neg he]
                  have := abs_pos.mpr he
                  rw [← sq_abs]
                  field_simp
                rw [h1]
                have h3 : α * |e| * nigK1 (α * |e|) ≤ 1 := by
                  rw [le_div_iff₀ hae] at hK
                  linarith
                have := Real.pi_pos
                calc δ / Real.pi * (α * |e| * nigK1 (α * |e|)) ≤ δ / Real.pi * 1 := by gcongr
                  _ = δ / Real.pi := mul_one _
        _ = ENNReal.ofReal (δ / Real.pi) * ENNReal.ofReal (2 * η) := by
            rw [setLIntegral_const]
            congr 1
            have e : {e : ℝ | |e| ≤ η} = Set.Icc (-η) η := by
              ext e
              simp [abs_le]
            rw [e, Real.volume_Icc]
            ring_nf
    have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal (δ / Real.pi) * ENNReal.ofReal (2 * η))
        (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun η : ℝ => ENNReal.ofReal (2 * η)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun η : ℝ => ENNReal.ofReal (2 * η) :=
          ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
        have := hc.tendsto 0
        simp only [mul_zero, ENNReal.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact hb η hη

/-- `e²` is integrable against the NIG measure, with integral `δ/α`. -/
theorem integral_sq_nigMeasure {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    Integrable (fun e : ℝ => e ^ 2) (nigMeasure α δ) ∧ ∫ e, e ^ 2 ∂nigMeasure α δ = δ / α := by
  obtain ⟨-, -, -, -, h2⟩ := sec8_nig_moments α δ hα hδ
  have hi : Integrable (fun e : ℝ => e ^ 2) (nigMeasure α δ) := by
    refine ⟨(continuous_pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have e : ∫⁻ x, ‖x ^ 2‖ₑ ∂nigMeasure α δ = ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂nigMeasure α δ :=
      lintegral_congr fun x => Real.enorm_eq_ofReal (sq_nonneg x)
    rw [e, h2]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg x)
    hi.aestronglyMeasurable, h2, ENNReal.toReal_ofReal (by positivity)]

/-- An integral over `Fin J × ℝ` against counting measure on the first factor is the sum of the
integrals of the slices. -/
theorem integral_count_prod {J : ℕ} {μ : Measure ℝ} [SigmaFinite μ] {f : Fin J × ℝ → ℝ}
    (hf : ∀ j, Integrable (fun e => f (j, e)) μ) (hm : Measurable f) :
    ∫ p, f p ∂((Measure.count : Measure (Fin J)).prod μ) = ∑ j, ∫ e, f (j, e) ∂μ := by
  have hi : Integrable f ((Measure.count : Measure (Fin J)).prod μ) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    exact ⟨Eventually.of_forall hf, Integrable.of_finite⟩
  rw [integral_prod f hi, integral_count]

/-- §8.1.6: disjoint normalised NIG types are orthonormal with total quadratic energy `J`, and
the fourth reported type is orthogonal to the driving profile. -/
theorem sec8_nig_types : PaperSpec.B.sec8_nig_types := by
  intro α hα
  refine ⟨fun J hJ => ?_, ?_⟩
  swap
  · dsimp only
    have h0 : (fun p : Fin 4 × ℝ => (if p.1 = 3 then p.2 else 0)
        * ((![1, 0.7, 0.4, 0] : Fin 4 → ℝ) p.1 / Real.sqrt 1.65 * p.2)) = fun _ => 0 := by
      funext p
      by_cases hp : p.1 = 3
      · rw [hp]
        simp
      · simp [hp]
    rw [h0, integral_zero]
  obtain ⟨hσ, -, huniv, -, h2⟩ := sec8_nig_moments α α hα hα
  haveI := hσ
  obtain ⟨hi, h1⟩ := integral_sq_nigMeasure hα hα
  rw [div_self hα.ne'] at h1 h2
  dsimp only
  refine ⟨?_, ?_, fun j k => ?_, fun a => ?_⟩
  · rw [← Set.univ_prod_univ, Measure.prod_prod, huniv, ENNReal.mul_top]
    simp only [Measure.count_univ, ne_eq, ENat.toENNReal_eq_zero]
    simp [hJ.ne']
  · have hm2 : AEMeasurable (fun p : Fin J × ℝ => ENNReal.ofReal (p.2 ^ 2))
        ((Measure.count : Measure (Fin J)).prod (nigMeasure α α)) :=
      ((continuous_pow 2).measurable.comp measurable_snd).ennreal_ofReal.aemeasurable
    rw [lintegral_prod _ hm2]
    simp only [lintegral_count, h2, ENNReal.ofReal_one, tsum_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · have hm : ∀ j : Fin J, Measurable fun p : Fin J × ℝ => if p.1 = j then p.2 else 0 :=
      fun j => Measurable.ite (measurable_fst (measurableSet_singleton j)) measurable_snd
        measurable_const
    have hmjk : Measurable fun p : Fin J × ℝ =>
        (if p.1 = j then p.2 else 0) * (if p.1 = k then p.2 else 0) := (hm j).mul (hm k)
    rw [integral_count_prod (fun i => ?_) hmjk]
    · by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, Finset.sum_eq_single j]
        · rw [← h1]
          exact integral_congr_ae (Eventually.of_forall fun e => by simp [sq])
        · intro i _ hi
          simp [hi]
        · simp
      · rw [if_neg hjk]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hij : i = j
        · subst hij
          simp [hjk]
        · simp [hij]
    · by_cases hij : i = j
      · by_cases hik : i = k
        · simp only [if_pos hij, if_pos hik]
          exact hi.congr (Eventually.of_forall fun e => by ring)
        · simp [hik]
      · simp [hij]
  · have hma : Measurable fun p : Fin J × ℝ => (a p.1 * p.2) ^ 2 :=
      (((measurable_of_finite a).comp measurable_fst).mul measurable_snd).pow_const 2
    rw [integral_count_prod (fun j => (hi.const_mul (a j ^ 2)).congr
      (Eventually.of_forall fun e => by ring)) hma]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (fun e : ℝ => (a j * e) ^ 2) = fun e => a j ^ 2 * e ^ 2 by funext e; ring,
        integral_const_mul, h1, mul_one]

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

/-- §8.1.6: the inverse-Gaussian variance mixture is a probability law, with Laplace transform
`e^{δτ(α − √(α²+u²))}`, and `√V ξ` with `ξ` standard Gaussian independent of `V` has the NIG cell
characteristic function. -/
theorem sec8_nig_mixture : PaperSpec.B.sec8_nig_mixture := by
  intro α δ τ hα hδ hτ
  have ha : 0 < δ * τ := mul_pos hδ hτ
  haveI := isProbabilityMeasure_nigMixMeasure hα ha
  refine ⟨inferInstance, fun u => integral_exp_nigMixMeasure hα ha u, fun u => ?_⟩
  have hpos : ∀ᵐ v ∂nigMixMeasure α (δ * τ), 0 < v := by
    rw [nigMixMeasure, ae_withDensity_iff (measurable_nigMixDensity α _).ennreal_ofReal]
    refine Eventually.of_forall fun v hv => ?_
    by_contra hle
    exact hv (by rw [nigMixDensity_of_nonpos (not_lt.mp hle), ENNReal.ofReal_zero])
  have hint : Integrable (fun p : ℝ × ℝ => Complex.exp (Complex.I * (u * Real.sqrt p.1 * p.2 : ℝ)))
      ((nigMixMeasure α (δ * τ)).prod (gaussianReal 0 1)) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => ?_)
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [integral_prod _ hint]
  have hinner : ∀ᵐ v ∂nigMixMeasure α (δ * τ),
      ∫ ξ, Complex.exp (Complex.I * (u * Real.sqrt v * ξ : ℝ)) ∂gaussianReal 0 1
        = (Real.exp (-(u ^ 2) * v / 2) : ℂ) := by
    filter_upwards [hpos] with v hv
    have hc := charFun_gaussianReal (μ := 0) (v := 1) (u * Real.sqrt v)
    rw [charFun_apply_real] at hc
    have e : (fun ξ : ℝ => Complex.exp (Complex.I * (u * Real.sqrt v * ξ : ℝ)))
        = fun ξ : ℝ => Complex.exp (((u * Real.sqrt v : ℝ) : ℂ) * ξ * Complex.I) := by
      funext ξ
      push_cast
      ring_nf
    have hsv : ((Real.sqrt v : ℝ) : ℂ) ^ 2 = (v : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hv.le]
    rw [e, hc]
    push_cast
    rw [mul_pow, hsv]
    ring_nf
  rw [integral_congr_ae hinner, integral_complex_ofReal, integral_exp_nigMixMeasure hα ha]
  push_cast
  ring_nf

/-- The hypotheses `α, δ > 0` of §8.1.6 hold at `α = δ = 1`. -/
theorem sec8_nig_hypotheses : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := ⟨one_pos, one_pos⟩

/-- The hypotheses `α > 0` and `J ≥ 1` of the mark-type statement hold at `α = 1` and the
reported `J = 4`. -/
theorem sec8_nig_types_hypotheses : (0 : ℝ) < 1 ∧ (0 : ℕ) < 4 := ⟨one_pos, by norm_num⟩

end Dissertation.Acceptance.B
