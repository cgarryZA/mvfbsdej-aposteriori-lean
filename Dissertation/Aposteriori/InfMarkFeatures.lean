/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.CutoffCompletion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The weighted features of the infinite-activity Lévy measure

For the Lévy measure `ν_∞(de) = Λ e⁻² de` on `(0, 1]` (`nuInf`) of §8.1.5 of the a-posteriori
paper, `Λ > 0`: `ν_∞` has infinite first moment, `∫ e² dν_∞ = Λ` and `e² ν_∞ = Λ de` on `(0, 1]`,
so multiplication by `e` preserves the `L²` norm from `L²(e² ν_∞)` to `L²(ν_∞)`. The cosine basis
`φⱼ` (`cosBasis`) is orthonormal in `L²([0, 1], de)`, so the weighted features `qⱼ(e) = e φⱼ(e)`
have the Gram matrix `Λ I` in `L²(ν_∞)`. The small-jump Gram `Σ(η)ⱼₖ = ∫_{(0,η]} qⱼ qₖ dν_∞` has
entries at most `2 Λ η` in absolute value, and the large-jump diagonal `Λ − Σ(η)ⱼⱼ` is positive
for `η < 1`.

## Main statements

* `lintegral_ofReal_nuInf` — `∫ e dν_∞ = ∞`.
* `lintegral_ofReal_sq_nuInf` — `∫ e² dν_∞ = Λ`.
* `withDensity_sq_nuInf` — `e² ν_∞ = Λ de` on `(0, 1]`.
* `lintegral_enorm_mul_sq_nuInf` — `∫ |e f(e)|² dν_∞ = ∫ |f|² d(e² ν_∞)`.
* `integral_cosBasis_mul` — `∫₀¹ φⱼ φₖ de = δⱼₖ`.
* `integral_weightedFeature_mul` — `∫ qⱼ qₖ dν_∞ = Λ δⱼₖ`.
* `abs_setIntegral_Ioc_weightedFeature_mul_le` — `|Σ(η)ⱼₖ| ≤ 2 Λ η` for `0 ≤ η ≤ 1`.
* `setIntegral_Ioi_weightedFeature_sq_pos` — `Λ − Σ(η)ⱼⱼ = ∫_{(η,∞)} qⱼ² dν_∞ > 0` for
  `0 ≤ η < 1`.
* `sum_integral_setIntegral_mul_weightedFeature_sq` — the energy `∑ᵢ τ E ∫_s (aᵢ qⱼ)² dν_∞` of
  the integrands `aᵢ qⱼ` is `(∫_s qⱼ² dν_∞) ∑ᵢ τ E aᵢ²`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Dissertation.Aposteriori

variable {Λ : ℝ}

/-! ### The moments of `ν_∞` -/

theorem lintegral_nuInf {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ e, f e ∂nuInf Λ = ∫⁻ e in Ioc 0 1, ENNReal.ofReal (Λ / e ^ 2) * f e := by
  rw [nuInf, lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hf.aemeasurable]
  rfl

/-- **`∫ e dν_∞ = ∞`** for `Λ > 0`. -/
theorem lintegral_ofReal_nuInf (hΛ : 0 < Λ) : ∫⁻ e, ENNReal.ofReal e ∂nuInf Λ = ∞ := by
  rw [lintegral_nuInf ENNReal.measurable_ofReal]
  have h : EqOn (fun e : ℝ => ENNReal.ofReal (Λ / e ^ 2) * ENNReal.ofReal e)
      (fun e => ENNReal.ofReal (Λ * e ^ (-1 : ℝ))) (Ioc 0 1) := fun e he => by
    have he0 : 0 < e := he.1
    dsimp only
    rw [← ENNReal.ofReal_mul (div_nonneg hΛ.le (sq_nonneg e)), Real.rpow_neg_one]
    congr 1
    field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioc h]
  by_contra hfin
  have hint : IntegrableOn (fun e : ℝ => Λ * e ^ (-1 : ℝ)) (Ioc 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact lt_top_iff_ne_top.2 hfin
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with e he
      exact mul_nonneg hΛ.le (Real.rpow_nonneg he.1.le _)
  have h2 : IntegrableOn (fun e : ℝ => Λ⁻¹ * (Λ * e ^ (-1 : ℝ))) (Ioo 0 1) :=
    (hint.mono_set Ioo_subset_Ioc_self).const_mul Λ⁻¹
  have h1 : IntegrableOn (fun e : ℝ => e ^ (-1 : ℝ)) (Ioo 0 1) :=
    h2.congr_fun (fun e _ => inv_mul_cancel_left₀ hΛ.ne' _) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at h1
  exact lt_irrefl _ h1

/-- **`∫ e² dν_∞ = Λ`** for `Λ ≥ 0`. -/
theorem lintegral_ofReal_sq_nuInf (hΛ : 0 ≤ Λ) :
    ∫⁻ e, ENNReal.ofReal (e ^ 2) ∂nuInf Λ = ENNReal.ofReal Λ := by
  rw [lintegral_nuInf (by fun_prop),
    setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => ENNReal.ofReal Λ) fun e he => ?_]
  · rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  · rw [← ENNReal.ofReal_mul (div_nonneg hΛ (sq_nonneg e)),
      div_mul_cancel₀ _ (pow_ne_zero 2 he.1.ne')]

/-- **`e² ν_∞ = Λ de` on `(0, 1]`** for `Λ ≥ 0`. -/
theorem withDensity_sq_nuInf (hΛ : 0 ≤ Λ) :
    (nuInf Λ).withDensity (fun e => ENNReal.ofReal (e ^ 2))
      = ENNReal.ofReal Λ • volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [nuInf, ← withDensity_mul _ (by fun_prop) (by fun_prop), ← withDensity_const]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with e he
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (div_nonneg hΛ (sq_nonneg e)),
    div_mul_cancel₀ _ (pow_ne_zero 2 he.1.ne')]

/-- **Multiplication by `e` preserves the `L²` norm** from `L²(e² ν_∞)` to `L²(ν_∞)`. -/
theorem lintegral_enorm_mul_sq_nuInf {f : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ e, ‖e * f e‖ₑ ^ 2 ∂nuInf Λ
      = ∫⁻ e, ‖f e‖ₑ ^ 2 ∂(nuInf Λ).withDensity (fun e => ENNReal.ofReal (e ^ 2)) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (hf.enorm.pow_const 2)]
  refine lintegral_congr fun e => ?_
  rw [Pi.mul_apply, enorm_mul, mul_pow, Real.enorm_eq_ofReal_abs,
    ← ENNReal.ofReal_pow (abs_nonneg e), sq_abs]

/-! ### The cosine basis is orthonormal -/

theorem integral_cos_int_mul_pi (m : ℤ) :
    ∫ e in (0 : ℝ)..1, Real.cos (m * Real.pi * e) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · simp [hm]
  · have hc : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
    rw [intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos, mul_one, mul_zero,
      Real.sin_zero, Real.sin_int_mul_pi, sub_zero, smul_zero]

theorem integral_cos_nat_mul_pi (m : ℕ) :
    ∫ e in (0 : ℝ)..1, Real.cos (m * Real.pi * e) = if m = 0 then 1 else 0 := by
  have h := integral_cos_int_mul_pi m
  rw [Int.cast_natCast] at h
  rw [h]
  simp only [Nat.cast_eq_zero]

/-- **`∫₀¹ φⱼ φₖ de = δⱼₖ`**. -/
theorem integral_cosBasis_mul (j k : ℕ) :
    ∫ e in (0 : ℝ)..1, cosBasis j e * cosBasis k e = if j = k then 1 else 0 := by
  unfold cosBasis
  by_cases hj : j = 0 <;> by_cases hk : k = 0
  · subst hj hk
    simp
  · subst hj
    simp only [↓reduceIte, hk, one_mul]
    rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul_pi, if_neg hk, mul_zero,
      if_neg (Ne.symm hk)]
  · subst hk
    simp only [↓reduceIte, hj, mul_one]
    rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul_pi, if_neg hj, mul_zero]
  · simp only [hj, hk, ↓reduceIte]
    have hpt : ∀ e : ℝ, Real.sqrt 2 * Real.cos (j * Real.pi * e)
        * (Real.sqrt 2 * Real.cos (k * Real.pi * e))
        = Real.cos (((j : ℤ) - k : ℤ) * Real.pi * e)
          + Real.cos (((j : ℤ) + k : ℤ) * Real.pi * e) := fun e => by
      push_cast
      rw [show ((j : ℝ) - k) * Real.pi * e = j * Real.pi * e - k * Real.pi * e by ring,
        show ((j : ℝ) + k) * Real.pi * e = j * Real.pi * e + k * Real.pi * e by ring,
        Real.cos_sub, Real.cos_add]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination (Real.cos (j * Real.pi * e) * Real.cos (k * Real.pi * e)) * h2
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos_int_mul_pi,
      integral_cos_int_mul_pi, if_neg (by omega : ((j : ℤ) + k) ≠ 0), add_zero]
    by_cases h : j = k
    · subst h
      simp
    · rw [if_neg (by omega), if_neg h]

/-! ### The Gram matrices of the weighted features -/

/-- `∫_s qⱼ qₖ dν_∞ = Λ ∫_{s ∩ (0,1]} φⱼ φₖ de` for `Λ ≥ 0`. -/
theorem setIntegral_weightedFeature_mul (hΛ : 0 ≤ Λ) {s : Set ℝ} (hs : MeasurableSet s)
    (j k : ℕ) :
    ∫ e in s, weightedFeature j e * weightedFeature k e ∂nuInf Λ
      = Λ * ∫ e in s ∩ Ioc 0 1, cosBasis j e * cosBasis k e := by
  have hd : (fun e : ℝ => ENNReal.ofReal (Λ / e ^ 2))
      = fun e => ((Real.toNNReal (Λ / e ^ 2) : ℝ≥0) : ℝ≥0∞) := rfl
  rw [nuInf, hd, setIntegral_withDensity_eq_setIntegral_smul₀ (by fun_prop) _ hs,
    Measure.restrict_restrict hs, ← integral_const_mul]
  refine setIntegral_congr_fun (hs.inter measurableSet_Ioc) fun e he => ?_
  have he0 : 0 < e := he.2.1
  simp only [weightedFeature, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (div_nonneg hΛ (sq_nonneg e))]
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 he0.ne')]
  ring

/-- **`∫ qⱼ qₖ dν_∞ = Λ δⱼₖ`** for `Λ ≥ 0`. -/
theorem integral_weightedFeature_mul (hΛ : 0 ≤ Λ) (j k : ℕ) :
    ∫ e, weightedFeature j e * weightedFeature k e ∂nuInf Λ = if j = k then Λ else 0 := by
  rw [← setIntegral_univ, setIntegral_weightedFeature_mul hΛ MeasurableSet.univ, univ_inter,
    ← intervalIntegral.integral_of_le zero_le_one, integral_cosBasis_mul]
  split_ifs <;> simp

theorem abs_cosBasis_le_sqrt_two (j : ℕ) (e : ℝ) : |cosBasis j e| ≤ Real.sqrt 2 := by
  unfold cosBasis
  split_ifs
  · rw [abs_one]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)

/-- **`|Σ(η)ⱼₖ| ≤ 2 Λ η`** for `Λ ≥ 0` and `0 ≤ η ≤ 1`. -/
theorem abs_setIntegral_Ioc_weightedFeature_mul_le (hΛ : 0 ≤ Λ) {η : ℝ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (j k : ℕ) :
    |∫ e in Ioc 0 η, weightedFeature j e * weightedFeature k e ∂nuInf Λ| ≤ 2 * Λ * η := by
  rw [setIntegral_weightedFeature_mul hΛ measurableSet_Ioc, Ioc_inter_Ioc, max_self,
    min_eq_left hη1, abs_mul, abs_of_nonneg hΛ]
  have hb : ∀ e ∈ Ioc (0 : ℝ) η, ‖cosBasis j e * cosBasis k e‖ ≤ 2 := fun e _ => by
    rw [Real.norm_eq_abs, abs_mul]
    calc |cosBasis j e| * |cosBasis k e| ≤ Real.sqrt 2 * Real.sqrt 2 :=
          mul_le_mul (abs_cosBasis_le_sqrt_two j e) (abs_cosBasis_le_sqrt_two k e)
            (abs_nonneg _) (Real.sqrt_nonneg 2)
      _ = 2 := Real.mul_self_sqrt (by norm_num)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hb
  rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hη] at h
  calc Λ * |∫ e in Ioc 0 η, cosBasis j e * cosBasis k e| ≤ Λ * (2 * η) :=
        mul_le_mul_of_nonneg_left h hΛ
    _ = 2 * Λ * η := by ring

/-- `∫_η^1 φⱼ² de > 0` for `η < 1`. -/
theorem integral_cosBasis_sq_pos (j : ℕ) {η : ℝ} (hη1 : η < 1) :
    0 < ∫ e in η..1, cosBasis j e ^ 2 := by
  by_cases hj : j = 0
  · simp only [cosBasis, hj, ↓reduceIte, one_pow, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
    linarith
  · set c : ℝ := j * (2 * Real.pi) with hc
    have hc0 : 0 < c := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)) Real.two_pi_pos
    have hpt : ∀ e : ℝ, cosBasis j e ^ 2 = 1 + Real.cos (c * e) := fun e => by
      simp only [cosBasis, hj, ↓reduceIte]
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.cos_sq, hc]
      ring_nf
    simp_rw [hpt]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      smul_eq_mul, mul_one, intervalIntegral.integral_comp_mul_left Real.cos hc0.ne',
      integral_cos, smul_eq_mul, mul_one]
    set y := c * (1 - η) with hy
    have hy0 : 0 < y := mul_pos hc0 (by linarith)
    have hsinc : Real.sin c = 0 := by
      rw [hc, show (j : ℝ) * (2 * Real.pi) = ((2 * j : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
    have hcosc : Real.cos c = 1 := by rw [hc, Real.cos_nat_mul_two_pi]
    have hsin : Real.sin (c * η) = -Real.sin y := by
      rw [show c * η = c - y by rw [hy]; ring, Real.sin_sub, hsinc, hcosc]
      ring
    rw [hsin, hsinc]
    have hpos : 0 < y + Real.sin y := by
      by_cases hyπ : y < Real.pi
      · linarith [Real.sin_pos_of_pos_of_lt_pi hy0 hyπ]
      · linarith [Real.neg_one_le_sin y, Real.pi_gt_three, not_lt.mp hyπ]
    have : 1 - η + c⁻¹ * (0 - -Real.sin y) = (y + Real.sin y) / c := by
      rw [hy]
      field_simp
      ring
    rw [this]
    exact div_pos hpos hc0

/-- **`Λ − Σ(η)ⱼⱼ = ∫_{(η,∞)} qⱼ² dν_∞`** for `Λ ≥ 0` and `η ≥ 0`. -/
theorem setIntegral_Ioi_weightedFeature_sq (hΛ : 0 ≤ Λ) {η : ℝ} (hη : 0 ≤ η) (j : ℕ) :
    ∫ e in Ioi η, weightedFeature j e ^ 2 ∂nuInf Λ
      = Λ - ∫ e in Ioc 0 η, weightedFeature j e ^ 2 ∂nuInf Λ := by
  have h := congrFun (congrFun (markGram_univ_eq_add hη Λ (j + 1)) ⟨j, j.lt_succ_self⟩)
    ⟨j, j.lt_succ_self⟩
  simp only [markGram, Matrix.add_apply, Matrix.of_apply, Measure.restrict_univ] at h
  rw [integral_weightedFeature_mul hΛ, if_pos rfl] at h
  simp only [sq]
  linarith

/-- **`Λ − Σ(η)ⱼⱼ > 0`** for `Λ > 0` and `0 ≤ η < 1`. -/
theorem setIntegral_Ioi_weightedFeature_sq_pos (hΛ : 0 < Λ) {η : ℝ} (hη : 0 ≤ η)
    (hη1 : η < 1) (j : ℕ) : 0 < ∫ e in Ioi η, weightedFeature j e ^ 2 ∂nuInf Λ := by
  have hset : Ioi η ∩ Ioc 0 1 = Ioc η 1 := by
    ext e
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨h1, -, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, lt_of_le_of_lt hη h1, h3⟩
  simp only [sq]
  rw [setIntegral_weightedFeature_mul hΛ.le measurableSet_Ioi, hset,
    ← intervalIntegral.integral_of_le hη1.le]
  simp only [← sq]
  exact mul_pos hΛ (integral_cosBasis_sq_pos j hη1)

/-! ### The energy of a feature-direction integrand -/

/-- The energy `∑ᵢ τ E ∫_s (aᵢ qⱼ)² dν_∞` of the integrands `aᵢ qⱼ` is
`(∫_s qⱼ² dν_∞) ∑ᵢ τ E aᵢ²`. -/
theorem sum_integral_setIntegral_mul_weightedFeature_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Set ℝ) (j : ℕ) {N : ℕ} (τ : ℝ) (a : Fin N → Ω → ℝ) :
    ∑ i, τ * ∫ ω, ∫ e in s, (a i ω * weightedFeature j e) ^ 2 ∂nuInf Λ ∂P
      = (∫ e in s, weightedFeature j e ^ 2 ∂nuInf Λ) * ∑ i, τ * ∫ ω, a i ω ^ 2 ∂P := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ ω, ∫ e in s, (a i ω * weightedFeature j e) ^ 2 ∂nuInf Λ
      = a i ω ^ 2 * ∫ e in s, weightedFeature j e ^ 2 ∂nuInf Λ := fun ω => by
    simp_rw [mul_pow]
    exact integral_const_mul _ _
  simp_rw [h]
  rw [integral_mul_const]
  ring

end Dissertation.Aposteriori
