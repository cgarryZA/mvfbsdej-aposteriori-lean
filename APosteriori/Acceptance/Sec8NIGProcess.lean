/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Acceptance.Sec8NIG
import APosteriori.NIGProcess
import APosteriori.PaperSpec.Sec8NIGProcess

/-!
# The NIG Lévy exponent and the NIG jump process of §6.1.6: proofs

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

* `APosteriori.Acceptance.sec8_nig_exponent` — the NIG Lévy exponent.
* `APosteriori.Acceptance.sec8_nig_process`, `sec8_nig_independent_types` — the NIG jump
  integral over a step, and its independent types.
* `APosteriori.Acceptance.sec8_nig_process_hypotheses` — Poisson random measures with these
  intensities exist.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.PaperSpec
open APosteriori (charFun_map_compensatedProfile im_levyCharIntegrand
  integral_count_prod integral_odd_eq_zero lintegral_frullani lintegral_nig_slice
  measurable_nigDensity nigDensity_neg nigDensity_nonneg ofReal_nigDensity)

/-- §6.1.6: the NIG Lévy exponent `∫ (cos(ue) − 1) ν(de) = δ (α − √(α² + u²))`. -/
theorem sec8_nig_exponent : APosteriori.PaperSpec.sec8_nig_exponent := by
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
  rw [integral_count_prod (fun k => ?_)
    ((LevyStochCalc.Poisson.continuous_levyCharIntegrand u).comp_aestronglyMeasurable
      hm.aestronglyMeasurable)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [hsl]
    exact integral_levyCharIntegrand_nigMeasure hα hδ _
  · simp_rw [hsl]
    exact LevyStochCalc.Poisson.integrable_levyCharIntegrand _ (memLp_id_nigMeasure hα hδ)

universe u w

/-- §6.1.6: the compensated integral of the identity profile of a NIG Poisson random measure
over `(a, b]` is square integrable with mean zero and variance `(b − a) δ/α`, is the `L²` limit of
its symmetric cutoffs, and has the law of `√V ξ` with `V` inverse Gaussian and `ξ` standard
Gaussian independent of `V`. -/
theorem sec8_nig_process : APosteriori.PaperSpec.sec8_nig_process.{u, w} := by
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

/-- §6.1.6: the compensated integrals over `(a, b]` of disjoint NIG mark types are independent,
each with the law of `√V ξ`. -/
theorem sec8_nig_independent_types : APosteriori.PaperSpec.sec8_nig_independent_types.{u, w} := by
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

end APosteriori.Acceptance
