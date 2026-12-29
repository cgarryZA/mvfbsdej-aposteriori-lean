/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkInfActivity
import APosteriori.BenchmarkMonotone
import APosteriori.CellPythagoras
import APosteriori.Matching.Freeze
import APosteriori.NonlinearTerminal

/-!
# A scalar system with matching noise feedback, infinite activity and nonaffine data

For `n = m = 1`, `G = 1` and `H₀ ∈ L²(ν; ℝ)` with `‖H₀‖ ≤ 1`, the coefficients are
`b = -y + 𝔼⟨U, H₀⟩`, `σ = σ₀ - z`, `h = H₀ - u`, `f = x + ½ sin x` and `g = max(x, 0)`. They satisfy
Assumption 2.5 with `α = 0` and `β₁ = β₂ = ½`. The mark profile `H₀(e) = e` has norm `1` over the
infinite measure `e⁻² de` on `(0, 1]`.

## Main definitions

* `matchingExampleCoeffs` — the coefficients.
* `idMark` — the profile `e ↦ e` in `L²(ν_∞; ℝ)`.

## Main statements

* `norm_idMark` — `‖H₀‖ = 1`.
* `matchingExample_assumptions` — the joint Borel measurability and Assumptions 2.2, 2.3 and 2.5.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law APosteriori.Law
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open APosteriori.WellPosedness APosteriori.WellPosedness.System APosteriori.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Existence

section Mark

theorem lintegral_enorm_sq_nuInf_one : ∫⁻ e, ‖e‖ₑ ^ 2 ∂nuInf 1 = 1 := by
  rw [nuInf, lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
  calc _ = ∫⁻ _e in Set.Ioc (0 : ℝ) 1, 1 := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun e he => ?_
        have h0 : e ≠ 0 := he.1.ne'
        simp only [Pi.mul_apply]
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
          ← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ (pow_ne_zero 2 h0),
          ENNReal.ofReal_one]
    _ = 1 := by simp

theorem enorm_toLp_const (e : ℝ) :
    ‖(WithLp.toLp 2 fun _ => e : EuclideanSpace ℝ (Fin 1))‖ₑ = ‖e‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem memLp_idMark :
    MemLp (fun e : ℝ => (WithLp.toLp 2 fun _ => e : EuclideanSpace ℝ (Fin 1))) 2 (nuInf 1) := by
  refine memLp_two_of_lintegral_enorm_sq_lt_top (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  simp only [enorm_toLp_const, lintegral_enorm_sq_nuInf_one]
  exact ENNReal.one_lt_top

/-- The mark profile `H₀(e) = e` in `L²(ν_∞; ℝ)`, `ν_∞(de) = e⁻² de` on `(0, 1]`. -/
noncomputable def idMark : Lp (EuclideanSpace ℝ (Fin 1)) 2 (nuInf 1) :=
  memLp_idMark.toLp _

/-- The profile `H₀(e) = e` has norm `1`. -/
theorem norm_idMark : ‖idMark‖ = 1 := by
  rw [idMark, Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [enorm_toLp_const, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat,
    lintegral_enorm_sq_nuInf_one, ENNReal.one_rpow, ENNReal.toReal_one]

end Mark

section Coefficients

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) {d : ℕ}
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)) (H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)

/-- The driver `x + ½ sin x`. -/
noncomputable def sineDrift (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun i => x i + 2⁻¹ * Real.sin (x i)

/-- The coefficients `b = -y + 𝔼⟨U, H₀⟩`, `σ = σ₀ - z`, `h = H₀ - u`, `f = x + ½ sin x`,
`g = max(x, 0)` with `G = 1`. -/
noncomputable def matchingExampleCoeffs : Coeffs ν 1 1 d :=
  matchingLawCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (fun _ _ y => -y)
    (fun _ μ => WithLp.toLp 2 fun _ => inner ℝ (tupleMean μ).2.2.2 H₀)
    (fun _ x _ => sineDrift x) (fun _ _ => 0)
    (fun x => WithLp.toLp 2 fun i => max (x i) 0) (fun _ => 0) σ₀ H₀

variable {ν σ₀ H₀}

theorem norm_sineDrift_sub_le (x x' : EuclideanSpace ℝ (Fin 1)) :
    ‖sineDrift x - sineDrift x'‖ ≤ 3 / 2 * ‖x - x'‖ := by
  have h := Real.abs_sin_sub_sin_le (x 0) (x' 0)
  simp only [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, sineDrift,
    PiLp.sub_apply]
  rw [show x 0 + 2⁻¹ * Real.sin (x 0) - (x' 0 + 2⁻¹ * Real.sin (x' 0))
    = (x 0 - x' 0) + 2⁻¹ * (Real.sin (x 0) - Real.sin (x' 0)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  linarith

theorem half_sq_le_inner_sineDrift (x x' : EuclideanSpace ℝ (Fin 1)) :
    2⁻¹ * ‖x - x'‖ ^ 2 ≤ inner ℝ (sineDrift x - sineDrift x') (x - x') := by
  have h := Real.abs_sin_sub_sin_le (x 0) (x' 0)
  have h1 : |(Real.sin (x 0) - Real.sin (x' 0)) * (x 0 - x' 0)| ≤ (x 0 - x' 0) ^ 2 := by
    rw [abs_mul, ← sq_abs (x 0 - x' 0), sq]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have h2 := neg_le_of_abs_le h1
  simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Finset.univ_unique,
    Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Real.norm_eq_abs, sq_abs, sineDrift,
    PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  nlinarith

theorem continuous_sineDrift : Continuous sineDrift := by
  unfold sineDrift
  fun_prop

theorem monotone_max_zero : Monotone fun x : ℝ => max x 0 := fun _ _ h => max_le_max h le_rfl

theorem lipschitzWith_max_zero : LipschitzWith 1 fun x : ℝ => max x 0 :=
  LipschitzWith.id.max_const 0

/-- The terminal map is that of the scalar feedback system with `g = max(x, 0)`. -/
theorem matchingExampleCoeffs_g : (matchingExampleCoeffs ν σ₀ H₀).g
    = (nlTermCoeffs ν 1 (fun x => max x 0) σ₀ H₀).g := by
  funext x ρ
  simp [matchingExampleCoeffs, matchingLawCoeffs, nlTermCoeffs]

theorem norm_const_inner_le (hH : ‖H₀‖ ≤ 1) (u : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) :
    ‖(WithLp.toLp 2 fun _ => inner ℝ u H₀ : EuclideanSpace ℝ (Fin 1))‖ ≤ ‖u‖ := by
  have h : ‖(WithLp.toLp 2 fun _ => inner ℝ u H₀ : EuclideanSpace ℝ (Fin 1))‖
      = |inner ℝ u H₀| := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  rw [h]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hH)

theorem matchingExample_b_sub (t : ℝ) (θ θ' : TupleH ν 1 1 d) (μ μ' : P2 (TupleH ν 1 1 d)) :
    (matchingExampleCoeffs ν σ₀ H₀).b t θ μ - (matchingExampleCoeffs ν σ₀ H₀).b t θ' μ'
      = (WithLp.toLp 2 fun _ => inner ℝ ((tupleMean μ).2.2.2 - (tupleMean μ').2.2.2) H₀)
        - (θ.2.1 - θ'.2.1) := by
  ext i
  simp only [matchingExampleCoeffs, matchingLawCoeffs, PiLp.sub_apply, PiLp.add_apply,
    PiLp.neg_apply, inner_sub_left]
  ring

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **Assumption 2.3, interior, pointwise**, with the constant `2`. -/
theorem lipschitzCoefficients_matchingExample (hH : ‖H₀‖ ≤ 1) :
    LipschitzCoefficients 2
      (w2H (HX := EuclideanSpace ℝ (Fin 1)) (HY := EuclideanSpace ℝ (Fin 1))
        (HZY := EuclideanSpace ℝ (Fin 1 × Fin d)) (HUY := Lp (EuclideanSpace ℝ (Fin 1)) 2 ν))
      (matchingExampleCoeffs ν σ₀ H₀).b (matchingExampleCoeffs ν σ₀ H₀).σ
      (matchingExampleCoeffs ν σ₀ H₀).h (matchingExampleCoeffs ν σ₀ H₀).f := by
  intro t θ θ' μ μ'
  have hb : ‖(matchingExampleCoeffs ν σ₀ H₀).b t θ μ - (matchingExampleCoeffs ν σ₀ H₀).b t θ' μ'‖
      ≤ 2 * w2H μ μ' + ‖θ.2.1 - θ'.2.1‖ := by
    rw [matchingExample_b_sub]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_const_inner_le hH _).trans ?_) le_rfl)
    have h1 := tupleNorm_tupleMean_sub_le μ μ'
    unfold tupleNorm at h1
    have h2 := norm_nonneg (tupleMean μ - tupleMean μ').1
    have h3 := norm_nonneg (tupleMean μ - tupleMean μ').2.1
    have h4 := norm_nonneg (tupleMean μ - tupleMean μ').2.2.1
    have h5 : ‖(tupleMean μ).2.2.2 - (tupleMean μ').2.2.2‖
      = ‖(tupleMean μ - tupleMean μ').2.2.2‖ := rfl
    linarith
  have hf : ‖(matchingExampleCoeffs ν σ₀ H₀).f t θ μ - (matchingExampleCoeffs ν σ₀ H₀).f t θ' μ'‖
      ≤ 3 / 2 * ‖θ.1 - θ'.1‖ := by
    simpa [matchingExampleCoeffs, matchingLawCoeffs] using norm_sineDrift_sub_le θ.1 θ'.1
  have hσ : ‖(matchingExampleCoeffs ν σ₀ H₀).σ t θ μ - (matchingExampleCoeffs ν σ₀ H₀).σ t θ' μ'‖
      = ‖θ.2.2.1 - θ'.2.2.1‖ := by
    simp [matchingExampleCoeffs, matchingLawCoeffs, GZ_one, norm_sub_rev]
  have hh : ‖(matchingExampleCoeffs ν σ₀ H₀).h t θ μ - (matchingExampleCoeffs ν σ₀ H₀).h t θ' μ'‖
      = ‖θ.2.2.2 - θ'.2.2.2‖ := by
    simp [matchingExampleCoeffs, matchingLawCoeffs, GU_one, norm_sub_rev]
  have h1 := norm_nonneg (θ.1 - θ'.1)
  have h2 := norm_nonneg (θ.2.1 - θ'.2.1)
  have h3 := norm_nonneg (θ.2.2.1 - θ'.2.2.1)
  have h4 := norm_nonneg (θ.2.2.2 - θ'.2.2.2)
  rw [hσ, hh]
  unfold tupleNorm
  simp only [Prod.fst_sub, Prod.snd_sub]
  linarith

/-- The interior coefficients are jointly Borel measurable. -/
theorem coeffBorelW2_matchingExample (T : ℝ) :
    CoeffBorelW2 T (matchingExampleCoeffs ν σ₀ H₀) := by
  set S := Set.Icc (0 : ℝ) T × TupleH ν 1 1 d × TupleP2WH ν 1 1 d
  have hθ : Continuous fun p : S => p.2.1 := continuous_fst.comp continuous_snd
  have hμ : Continuous fun p : S => tupleMean p.2.2.toP2 :=
    lipschitzWith_tupleMean.continuous.comp (continuous_snd.comp continuous_snd)
  have hb : Continuous fun p : S => (WithLp.toLp 2 fun _ => inner ℝ
      (tupleMean p.2.2.toP2).2.2.2 H₀ : EuclideanSpace ℝ (Fin 1)) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ => hμ.snd.snd.snd.inner continuous_const)
  exact
    { b_meas := (hθ.snd.fst.neg.add hb).borel_measurable
      σ_meas := (continuous_const.sub
        (((GZ _).continuous.comp hθ.snd.snd.fst).const_smul (1 : ℝ))).borel_measurable
      h_meas := (continuous_const.sub
        (((GU _ ν).continuous.comp hθ.snd.snd.snd).const_smul (1 : ℝ))).borel_measurable
      f_meas := ((continuous_sineDrift.comp hθ.fst).add continuous_const).borel_measurable }

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- **Assumption 2.5, interior, with `G = 1` and `β₁ = β₂ = ½`.** -/
theorem diagonalMonotone_matchingExample (hH : ‖H₀‖ ≤ 1) :
    DiagonalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 2⁻¹ 2⁻¹
      (matchingExampleCoeffs ν σ₀ H₀) := by
  refine Eventually.of_forall fun t Θ Θ' _ _ hΘ hΘ' => ?_
  have hd : MemLp (fun ω => Θ ω - Θ' ω) 2 P := hΘ.sub hΘ'
  have hdi : Integrable (fun ω => Θ ω - Θ' ω) P := hd.integrable one_le_two
  set v := (tupleMean (lawP2 P Θ)).2.2.2 - (tupleMean (lawP2 P Θ')).2.2.2 with hv
  have hvi : v = ∫ ω, (Θ ω - Θ' ω).2.2.2 ∂P := by
    have h1 : tupleMean (lawP2 P Θ) - tupleMean (lawP2 P Θ') = ∫ ω, (Θ ω - Θ' ω) ∂P := by
      rw [tupleMean_lawP2 hΘ, tupleMean_lawP2 hΘ',
        ← integral_sub (hΘ.integrable one_le_two) (hΘ'.integrable one_le_two)]
    rw [← snd_integral hdi.snd.snd, ← snd_integral hdi.snd, ← snd_integral hdi, ← h1]
    rfl
  have hvle : ‖v‖ ^ 2 ≤ ∫ ω, ‖(Θ ω - Θ' ω).2.2.2‖ ^ 2 ∂P := by
    rw [hvi]
    exact sq_norm_integral_le hd.snd.snd.snd
  set c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => inner ℝ v H₀ with hc
  have hcv : ‖c‖ ≤ ‖v‖ := norm_const_inner_le hH v
  have iX := hd.fst.integrable_norm_pow two_ne_zero
  have iY := hd.snd.fst.integrable_norm_pow two_ne_zero
  have iZ := hd.snd.snd.fst.integrable_norm_pow two_ne_zero
  have iU := hd.snd.snd.snd.integrable_norm_pow two_ne_zero
  have hf : MemLp (fun ω => sineDrift (Θ ω).1 - sineDrift (Θ' ω).1) 2 P :=
    hd.fst.of_le_mul (c := 3 / 2)
      ((continuous_sineDrift.comp_aestronglyMeasurable hΘ.fst.aestronglyMeasurable).sub
        (continuous_sineDrift.comp_aestronglyMeasurable hΘ'.fst.aestronglyMeasurable))
      (Eventually.of_forall fun ω => norm_sineDrift_sub_le _ _)
  have iF : Integrable (fun ω => inner ℝ (sineDrift (Θ ω).1 - sineDrift (Θ' ω).1)
      (Θ ω - Θ' ω).1) P := integrable_inner_of_memLp hf hd.fst
  have iC : Integrable (fun ω => inner ℝ c (Θ ω - Θ' ω).2.1) P :=
    (hd.snd.fst.integrable one_le_two).const_inner c
  have hpt : ∀ ω, interiorPairing (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν)
        (diagDiff (matchingExampleCoeffs ν σ₀ H₀) t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ'))
      = inner ℝ c (Θ ω - Θ' ω).2.1 - ‖(Θ ω - Θ' ω).2.1‖ ^ 2 - ‖(Θ ω - Θ' ω).2.2.1‖ ^ 2
        - inner ℝ (sineDrift (Θ ω).1 - sineDrift (Θ' ω).1) (Θ ω - Θ' ω).1
        - ‖(Θ ω - Θ' ω).2.2.2‖ ^ 2 := fun ω => by
    simp only [interiorPairing, diagDiff, matchingExample_b_sub, GX_one, GZ_one, GU_one,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id]
    simp only [matchingExampleCoeffs, matchingLawCoeffs, transpose_one, GZ_one, GU_one,
      ContinuousLinearMap.id_apply, one_smul, add_zero, sub_sub_sub_cancel_left]
    rw [← neg_sub (Θ ω).2.2.1, ← neg_sub (Θ ω).2.2.2]
    rw [inner_sub_left]
    simp only [inner_neg_left, real_inner_self_eq_norm_sq, Prod.fst_sub, Prod.snd_sub]
    ring
  have hle : ∀ ω, interiorPairing (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν)
        (diagDiff (matchingExampleCoeffs ν σ₀ H₀) t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ'))
      ≤ dissipation (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν) 2⁻¹ 2⁻¹
          (diagDiff (matchingExampleCoeffs ν σ₀ H₀) t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ'))
        + (2⁻¹ * ‖v‖ ^ 2 - 2⁻¹ * ‖(Θ ω - Θ' ω).2.2.2‖ ^ 2) := fun ω => by
    rw [hpt]
    simp only [dissipation, diagDiff, GX_one, GZ_one, GU_one, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, ← Prod.fst_sub, ← Prod.snd_sub]
    have h1 := half_sq_le_inner_sineDrift (Θ ω).1 (Θ' ω).1
    rw [← Prod.fst_sub] at h1
    have h2 := real_inner_le_norm c (Θ ω - Θ' ω).2.1
    have h3 : ‖c‖ * ‖(Θ ω - Θ' ω).2.1‖ ≤ ‖v‖ * ‖(Θ ω - Θ' ω).2.1‖ :=
      mul_le_mul_of_nonneg_right hcv (norm_nonneg _)
    have h4 := sq_nonneg (‖v‖ - ‖(Θ ω - Θ' ω).2.1‖)
    have h5 := sq_nonneg ‖(Θ ω - Θ' ω).2.2.1‖
    nlinarith
  have iP : Integrable (fun ω => interiorPairing (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1)
      (GU 1 ν) (diagDiff (matchingExampleCoeffs ν σ₀ H₀) t (Θ ω) (Θ' ω) (lawP2 P Θ)
        (lawP2 P Θ'))) P := by
    simp_rw [hpt]
    exact (((iC.sub iY).sub iZ).sub iF).sub iU
  have iD : Integrable (fun ω => dissipation (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1)
      (GU 1 ν) 2⁻¹ 2⁻¹ (diagDiff (matchingExampleCoeffs ν σ₀ H₀) t (Θ ω) (Θ' ω) (lawP2 P Θ)
        (lawP2 P Θ'))) P := by
    simp only [dissipation, diagDiff, GX_one, GZ_one, GU_one, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply]
    exact (((iY.add iZ).add iU).const_mul _).sub (iX.const_mul _)
  have iR : Integrable (fun ω => 2⁻¹ * ‖v‖ ^ 2 - 2⁻¹ * ‖(Θ ω - Θ' ω).2.2.2‖ ^ 2) P :=
    (integrable_const _).sub (iU.const_mul _)
  refine (integral_mono iP (iD.add iR) hle).trans ?_
  simp only [Pi.add_apply]
  have e : ∫ _ω, 2⁻¹ * ‖v‖ ^ 2 ∂P = 2⁻¹ * ‖v‖ ^ 2 := by simp
  rw [integral_add iD iR, integral_sub (integrable_const _) (iU.const_mul _), e,
    integral_const_mul]
  linarith

/-- **The example satisfies the joint Borel measurability and Assumptions 2.2, 2.3 and 2.5**, the
last with `G = 1`, `α = 0` and `β₁ = β₂ = ½`. -/
theorem matchingExample_assumptions (hH : ‖H₀‖ ≤ 1) {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)}
    (hξm : StronglyMeasurable[ℱ 0] ξ₀) (hξ : MemLp ξ₀ 2 P) :
    JointBorel T (matchingExampleCoeffs ν σ₀ H₀)
      ∧ Assumption22 ℱ P T (matchingExampleCoeffs ν σ₀ H₀) ξ₀
      ∧ Assumption23 ℱ P T 2 (matchingExampleCoeffs ν σ₀ H₀)
      ∧ Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 2⁻¹ 2⁻¹
          (matchingExampleCoeffs ν σ₀ H₀) := by
  have hJ : JointBorel T (matchingExampleCoeffs ν σ₀ H₀) := jointBorel_iff.mpr
    ⟨coeffBorelW2_matchingExample T, by
      rw [matchingExampleCoeffs_g]
      exact (continuous_nlTerm_g lipschitzWith_max_zero.continuous).borel_measurable⟩
  have h23 : Assumption23 ℱ P T 2 (matchingExampleCoeffs ν σ₀ H₀) :=
    assumption23_iff.mpr ⟨zero_le_two,
      Eventually.of_forall fun t Θ Θ' _ _ _ _ => Eventually.of_forall fun ω =>
        lipschitzCoefficients_matchingExample hH t (Θ ω) (Θ' ω) _ _, by
      rw [matchingExampleCoeffs_g]
      exact terminalLipschitz_nlTerm lipschitzWith_max_zero (by norm_num)⟩
  refine ⟨hJ, ⟨hξm, hξ, originValues_iff_coeffOrigin.mpr (originIntegrable_const T _ _ _ _)⟩, h23,
    Assumption25.of_monotone hJ h23
      (Constants.square le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (diagonalMonotone_matchingExample hH) ?_⟩
  rw [matchingExampleCoeffs_g]
  exact terminalMonotone_nlTerm monotone_max_zero

end Coefficients

end APosteriori
