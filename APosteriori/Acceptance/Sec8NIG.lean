/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8NIG
import APosteriori.NIGDensity

/-!
# The NIG mark distribution of §6.1.6: proofs

The modified Bessel function `K₁(z) = ∫_{t>0} e^{−z cosh t} cosh t dt` is squeezed between
`e^{−z}/z` and `1/z`, from `sinh t ≤ cosh t ≤ 1 + sinh t` and `∫_{t>0} e^{−c sinh t} cosh t = 1/c`.
So `z K₁(z) → 1` at `0⁺`, the NIG density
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

* `APosteriori.Acceptance.sec8_nig_asymptotic`, `sec8_nig_moments`, `sec8_nig_cutoff`,
  `sec8_nig_types`, `sec8_nig_mixture` — the clauses of §6.1.6.
* `APosteriori.Acceptance.sec8_nig_hypotheses`, `sec8_nig_types_hypotheses` — their hypotheses
  hold.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.PaperSpec
open APosteriori (integral_count_prod integral_exp_nigMixMeasure integral_odd_eq_zero
  isProbabilityMeasure_nigMixMeasure le_nigK1 lintegral_comp_abs lintegral_inv_Ioc_eq_top
  lintegral_mul_nigK1 measurable_nigDensity measurable_nigMixDensity nigDensity_neg
  nigDensity_nonneg nigK1_le nigMixDensity_of_nonpos stronglyMeasurable_nigK1)

/-- §6.1.6: `z K₁(z) → 1` as `z → 0⁺`, and `e² ν(e) → δ/π` as `e → 0`. -/
theorem sec8_nig_asymptotic : APosteriori.PaperSpec.sec8_nig_asymptotic := by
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

/-- §6.1.6: the NIG Lévy measure is σ-finite with no atom at the origin, infinite total mass
and first absolute moment, and second moment `δ/α`. -/
theorem sec8_nig_moments : APosteriori.PaperSpec.sec8_nig_moments := by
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

/-- §6.1.6: every symmetric cutoff of the NIG measure has an integrable, zero compensator,
and the small-jump quadratic energy vanishes with the cutoff. -/
theorem sec8_nig_cutoff : APosteriori.PaperSpec.sec8_nig_cutoff := by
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
              · simp only [nigDensity, he, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
                  not_false_eq_true, zero_pow, mul_zero]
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

/-- §6.1.6: disjoint normalised NIG types are orthonormal with total quadratic energy `J`, and
the fourth reported type is orthogonal to the driving profile. -/
theorem sec8_nig_types : APosteriori.PaperSpec.sec8_nig_types := by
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
    rw [integral_count_prod (fun i => ?_) hmjk.aestronglyMeasurable]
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
      (Eventually.of_forall fun e => by ring)) hma.aestronglyMeasurable]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (fun e : ℝ => (a j * e) ^ 2) = fun e => a j ^ 2 * e ^ 2 by funext e; ring,
        integral_const_mul, h1, mul_one]

/-- §6.1.6: the inverse-Gaussian variance mixture is a probability law, with Laplace transform
`e^{δτ(α − √(α²+u²))}`, and `√V ξ` with `ξ` standard Gaussian independent of `V` has the NIG cell
characteristic function. -/
theorem sec8_nig_mixture : APosteriori.PaperSpec.sec8_nig_mixture := by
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

/-- The hypotheses `α, δ > 0` of §6.1.6 hold at `α = δ = 1`. -/
theorem sec8_nig_hypotheses : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := ⟨one_pos, one_pos⟩

/-- The hypotheses `α > 0` and `J ≥ 1` of the mark-type statement hold at `α = 1` and the
reported `J = 4`. -/
theorem sec8_nig_types_hypotheses : (0 : ℝ) < 1 ∧ (0 : ℕ) < 4 := ⟨one_pos, by norm_num⟩

end APosteriori.Acceptance
