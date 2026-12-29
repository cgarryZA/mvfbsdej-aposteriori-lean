/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NonlinearMean
import APosteriori.NonlinearTerminal
import APosteriori.WellPosedness.ZeroDiffusion

/-!
# A system with zero diffusion and nonlinear jump feedback

For `H₀ ∈ L²(ν; ℝ)` the scalar system `n = m = 1` with, at `θ = (x, y, z, u)`,

`b = −y`, `σ = 0`, `h = H₀ − u − tanh(⟨u, H₀⟩) H₀`, `f = x`, `g(x) = x + (sin x)/2`

satisfies the hypotheses of the well-posedness theorem with `G = 1`, `α = 1/2`, `β₁ = 0` and
`β₂ = 1`. For `H₀ ≠ 0` its jump coefficient is not affine in `u`.

## Main definitions

* `zeroDiffCoeffs` — the coefficients of the system.
* `sineTerminal` — the terminal map `x ↦ x + (sin x)/2`.

## Main statements

* `zeroDiff_h_not_affine` — the jump coefficient is not affine in `u` when `H₀ ≠ 0`.
* `Spec.zeroDiff_assumptions` — the joint Borel measurability and Assumptions 2.2, 2.3 and 2.5.
* `exists_zeroDiff_instance` — an instance with a finite mark measure, `H₀ ≠ 0` and `d = 1` has a
  solution in the class `𝒮`.
-/

open MeasureTheory Filter ProbabilityTheory MVFBSDEJ.Law MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
open scoped NNReal

namespace APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {d : ℕ}

/-- The terminal map `x ↦ x + (sin x)/2`. -/
noncomputable def sineTerminal (x : ℝ) : ℝ := x + Real.sin x / 2

/-- The jump feedback `u ↦ H₀ − u − tanh(⟨u, H₀⟩) H₀`. -/
noncomputable def tanhFeedback (H₀ u : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) :
    Lp (EuclideanSpace ℝ (Fin 1)) 2 ν :=
  H₀ - u - Real.tanh (inner ℝ u H₀) • H₀

/-- **The scalar system with zero diffusion and nonlinear jump feedback**: at `θ = (x, y, z, u)`,
`b = −y`, `σ = 0`, `h = H₀ − u − tanh(⟨u, H₀⟩) H₀`, `f = x` and `g(x) = x + (sin x)/2`. -/
noncomputable def zeroDiffCoeffs (d : ℕ) (H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) :
    Coeffs ν 1 1 d where
  b _ θ _ := -θ.2.1
  σ _ _ _ := 0
  h _ θ _ := tanhFeedback H₀ θ.2.2.2
  f _ θ _ := θ.1
  g x _ := WithLp.toLp 2 fun i => sineTerminal (x i)

variable {H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}

/-! ### The jump feedback -/

theorem tanhFeedback_sub (u u' : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) :
    tanhFeedback H₀ u - tanhFeedback H₀ u'
      = -(u - u') - (Real.tanh (inner ℝ u H₀) - Real.tanh (inner ℝ u' H₀)) • H₀ := by
  unfold tanhFeedback
  module

/-- The jump feedback is Lipschitz with constant `1 + ‖H₀‖²`. -/
theorem norm_tanhFeedback_sub_le (u u' : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) :
    ‖tanhFeedback H₀ u - tanhFeedback H₀ u'‖ ≤ (1 + ‖H₀‖ ^ 2) * ‖u - u'‖ := by
  have h1 : |Real.tanh (inner ℝ u H₀) - Real.tanh (inner ℝ u' H₀)| ≤ ‖u - u'‖ * ‖H₀‖ := by
    have h := lipschitzWith_tanh.dist_le_mul (inner ℝ u H₀) (inner ℝ u' H₀)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← inner_sub_left] at h
    exact h.trans (abs_real_inner_le_norm _ _)
  rw [tanhFeedback_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_smul, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg H₀)]

/-- **The jump pairing**: `⟨δh, δu⟩ ≤ −‖δu‖²`, as `tanh` is nondecreasing. -/
theorem inner_tanhFeedback_sub_le (u u' : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) :
    inner ℝ (tanhFeedback H₀ u - tanhFeedback H₀ u') (u - u') ≤ -‖u - u'‖ ^ 2 := by
  have h : 0 ≤ (Real.tanh (inner ℝ u H₀) - Real.tanh (inner ℝ u' H₀))
      * inner ℝ H₀ (u - u') := by
    rw [real_inner_comm (u - u') H₀, inner_sub_left]
    rcases le_total (inner ℝ u H₀) (inner ℝ u' H₀) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.2 (strictMono_tanh.monotone h)) (sub_nonpos.2 h)
    · exact mul_nonneg (sub_nonneg.2 (strictMono_tanh.monotone h)) (sub_nonneg.2 h)
  rw [tanhFeedback_sub, inner_sub_left, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  linarith

/-- **The jump feedback is not affine** when `H₀ ≠ 0`: `tanh 2a ≠ 2 tanh a` at `a = ‖H₀‖²`. -/
theorem tanhFeedback_not_affine (hH : H₀ ≠ 0) :
    ¬ ∃ (A : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
      (B : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν), ∀ u, tanhFeedback H₀ u = A u + B := by
  rintro ⟨A, B, h⟩
  have h0 := h 0
  have h1 := h H₀
  have h2 := h ((2 : ℝ) • H₀)
  have ha : 0 < ‖H₀‖ ^ 2 := by have := norm_pos_iff.2 hH; positivity
  simp only [tanhFeedback, inner_zero_left, Real.tanh_zero, map_zero, map_smul,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at h0 h1 h2
  have hz : (Real.tanh (2 * ‖H₀‖ ^ 2) - 2 * Real.tanh (‖H₀‖ ^ 2)) • H₀ = 0 := by
    have hA : A H₀ = -H₀ - Real.tanh (‖H₀‖ ^ 2) • H₀ := by
      have hB : B = H₀ := by simpa using h0.symm
      rw [hB] at h1
      rw [← sub_eq_iff_eq_add.2 h1]
      module
    have hB : B = H₀ := by simpa using h0.symm
    rw [hA, hB] at h2
    rw [← sub_eq_zero] at h2
    rw [← neg_eq_zero, ← h2]
    module
  rcases smul_eq_zero.1 hz with h3 | h3
  · have hs := Real.sinh_pos_iff.2 ha
    have hc := Real.cosh_pos (‖H₀‖ ^ 2)
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul,
      Real.cosh_two_mul, sub_eq_zero, mul_div_assoc', div_eq_div_iff (by positivity) hc.ne'] at h3
    nlinarith [pow_pos hs 3]
  · exact hH h3

/-- **The jump coefficient is not affine in `u`** when `H₀ ≠ 0`. -/
theorem zeroDiff_h_not_affine (hH : H₀ ≠ 0) (t : ℝ) (μ : P2 (TupleH ν 1 1 d)) :
    ¬ ∃ (A : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
      (B : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν),
      ∀ u, (zeroDiffCoeffs d H₀).h t (0, 0, 0, u) μ = A u + B :=
  tanhFeedback_not_affine hH

/-! ### The terminal map -/

/-- The terminal map is Lipschitz with constant `2`. -/
theorem lipschitzWith_sineTerminal : LipschitzWith 2 sineTerminal := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := Real.abs_sin_sub_sin_le x y
  have h2 : sineTerminal x - sineTerminal y = (x - y) + (Real.sin x - Real.sin y) / 2 := by
    unfold sineTerminal
    ring
  rw [Real.dist_eq, Real.dist_eq, h2, NNReal.coe_ofNat]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_two]
  linarith [abs_nonneg (x - y)]

/-- **The terminal pairing**: `⟨g(x) − g(x'), x − x'⟩ ≥ |x − x'|²/2`. -/
theorem half_norm_sq_le_inner_zeroDiff_g (x x' : EuclideanSpace ℝ (Fin 1))
    (ρ ρ' : P2 (EuclideanSpace ℝ (Fin 1))) :
    1 / 2 * ‖x - x'‖ ^ 2
      ≤ inner ℝ ((zeroDiffCoeffs d H₀).g x ρ - (zeroDiffCoeffs d H₀).g x' ρ') (x - x') := by
  have h := Real.abs_sin_sub_sin_le (x 0) (x' 0)
  have h1 : -(x 0 - x' 0) ^ 2 ≤ (x 0 - x' 0) * (Real.sin (x 0) - Real.sin (x' 0)) := by
    have h2 := neg_abs_le ((x 0 - x' 0) * (Real.sin (x 0) - Real.sin (x' 0)))
    rw [abs_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h (abs_nonneg (x 0 - x' 0))
    rw [abs_mul_abs_self] at h3
    nlinarith
  have h4 : 1 / 2 * (x 0 - x' 0) ^ 2
      ≤ (x 0 - x' 0) * (sineTerminal (x 0) - sineTerminal (x' 0)) := by
    unfold sineTerminal
    nlinarith
  simpa [zeroDiffCoeffs, PiLp.inner_apply, EuclideanSpace.norm_sq_eq] using h4

/-! ### The assumptions -/

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- **Assumption 2.3, interior, pointwise**, with the constant `1 + ‖H₀‖²`. -/
theorem lipschitzCoefficients_zeroDiff :
    LipschitzCoefficients (1 + ‖H₀‖ ^ 2)
      (w2H (HX := EuclideanSpace ℝ (Fin 1)) (HY := EuclideanSpace ℝ (Fin 1))
        (HZY := EuclideanSpace ℝ (Fin 1 × Fin d)) (HUY := Lp (EuclideanSpace ℝ (Fin 1)) 2 ν))
      (zeroDiffCoeffs d H₀).b (zeroDiffCoeffs d H₀).σ
      (zeroDiffCoeffs d H₀).h (zeroDiffCoeffs d H₀).f := by
  intro t θ θ' μ μ'
  have eb : -θ.2.1 - -θ'.2.1 = -(θ.2.1 - θ'.2.1) := by abel
  have hu := norm_tanhFeedback_sub_le (H₀ := H₀) θ.2.2.2 θ'.2.2.2
  have h1 : (1 : ℝ) ≤ 1 + ‖H₀‖ ^ 2 := by linarith [sq_nonneg ‖H₀‖]
  have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (θ.2.1 - θ'.2.1))
  have h3 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (θ.1 - θ'.1))
  have h4 : 0 ≤ (1 + ‖H₀‖ ^ 2) * ‖θ.2.2.1 - θ'.2.2.1‖ := by positivity
  have h5 := mul_nonneg (zero_le_one.trans h1) (w2H_nonneg μ μ')
  simp only [zeroDiffCoeffs, eb, norm_neg, sub_self, norm_zero, add_zero, tupleNorm,
    Prod.fst_sub, Prod.snd_sub]
  rw [mul_add, mul_add, mul_add, mul_add]
  linarith

/-- **The interior pairing at `G = 1`** is at most `−|δx|²`, the dissipation at `β₁ = 0`,
`β₂ = 1`. -/
theorem interiorPairing_zeroDiff_le (t : ℝ) (θ θ' : TupleH ν 1 1 d)
    (μ μ' : P2 (TupleH ν 1 1 d)) :
    interiorPairing (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν)
        (diagDiff (zeroDiffCoeffs d H₀) t θ θ' μ μ')
      ≤ dissipation (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν) 0 1
        (diagDiff (zeroDiffCoeffs d H₀) t θ θ' μ μ') := by
  have eb : -θ.2.1 - -θ'.2.1 = -(θ.2.1 - θ'.2.1) := by abel
  have hu := inner_tanhFeedback_sub_le (H₀ := H₀) θ.2.2.2 θ'.2.2.2
  simp only [interiorPairing, dissipation, diagDiff, zeroDiffCoeffs, GX_one, GZ_one, GU_one,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id, eb, sub_self, inner_zero_left,
    inner_neg_left, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖θ.2.1 - θ'.2.1‖, sq_nonneg ‖θ.2.2.2 - θ'.2.2.2‖]

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **The joint Borel measurability of §2.2**: the interior coefficients are continuous. -/
theorem coeffBorelW2_zeroDiff (T : ℝ) : CoeffBorelW2 T (zeroDiffCoeffs d H₀) := by
  set S := Set.Icc (0 : ℝ) T × TupleH ν 1 1 d × TupleP2WH ν 1 1 d
  have hθ : Continuous fun p : S => p.2.1 := continuous_fst.comp continuous_snd
  have hu : Continuous (tanhFeedback H₀) :=
    (continuous_const.sub continuous_id).sub
      ((lipschitzWith_tanh.continuous.comp (continuous_id.inner continuous_const)).smul
        continuous_const)
  exact
    { b_meas := hθ.snd.fst.neg.borel_measurable
      σ_meas := continuous_const.borel_measurable
      h_meas := (hu.comp hθ.snd.snd.snd).borel_measurable
      f_meas := hθ.fst.borel_measurable }

namespace Spec
open MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged
  LevyStochCalc.Driver

/-- **The assumptions of the well-posedness theorem hold** for the system with zero diffusion and
nonlinear jump feedback and an initial datum `ξ₀ ∈ L²(ℱ₀)`: the joint Borel measurability of §2.2,
Assumption 2.2, Assumption 2.3 with the constant `2 + ‖H₀‖²`, and Assumption 2.5 with `G = 1`,
`α = 1/2`, `β₁ = 0` and `β₂ = 1`. -/
theorem zeroDiff_assumptions {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)}
    (hξm : StronglyMeasurable[ℱ 0] ξ₀) (hξ : MemLp ξ₀ 2 P) :
    JointBorel T (zeroDiffCoeffs d H₀)
      ∧ Assumption22 ℱ P T (zeroDiffCoeffs d H₀) ξ₀
      ∧ Assumption23 ℱ P T (2 + ‖H₀‖ ^ 2) (zeroDiffCoeffs d H₀)
      ∧ Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) 0 1
          (zeroDiffCoeffs d H₀) := by
  have hJ : JointBorel T (zeroDiffCoeffs d H₀) := jointBorel_iff.mpr
    ⟨coeffBorelW2_zeroDiff T, (continuous_nlTerm_g (ν := ν) (κ := 1) (σ₀ := 0) (d := d) (h₀ := H₀)
      lipschitzWith_sineTerminal.continuous).borel_measurable⟩
  have hLip : DiagonalLipschitzH ℱ P T (2 + ‖H₀‖ ^ 2) (zeroDiffCoeffs d H₀) :=
    Eventually.of_forall fun t Θ Θ' _ _ _ _ => Eventually.of_forall fun ω =>
      (lipschitzCoefficients_zeroDiff t (Θ ω) (Θ' ω) _ _).trans
        (mul_le_mul_of_nonneg_right (by linarith)
          (add_nonneg (by unfold tupleNorm; positivity) (w2H_nonneg _ _)))
  have h23 : Assumption23 ℱ P T (2 + ‖H₀‖ ^ 2) (zeroDiffCoeffs d H₀) :=
    assumption23_iff.mpr ⟨by positivity, hLip,
      terminalLipschitz_nlTerm (ν := ν) (κ := 1) (σ₀ := 0) (d := d) (h₀ := H₀)
        lipschitzWith_sineTerminal (by push_cast; linarith [sq_nonneg ‖H₀‖])⟩
  have hM : DiagonalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 (zeroDiffCoeffs d H₀) := by
    filter_upwards [hLip, ae_restrict_mem measurableSet_Icc] with t ht htT Θ Θ' hΘ hΘ' hΘ2 hΘ2'
    exact integral_mono
      (integrable_interiorPairing_of_diagonalLipschitzHAt (coeffBorelW2_zeroDiff T) htT ht hΘ hΘ'
        hΘ2 hΘ2')
      (integrable_dissipation_diagDiff _ _ _ _ _ _ _ _ _ hΘ2 hΘ2')
      fun ω => interiorPairing_zeroDiff_le _ _ _ _ _
  have hMT : TerminalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2)
      (zeroDiffCoeffs d H₀).g := by
    intro ξ ξ' hξ hξ' hξ2 hξ2'
    have hi := integrable_terminalPairing (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) hJ h23.terminal
      hξ hξ' hξ2 hξ2'
    simp only [GX_one, ContinuousLinearMap.id_apply] at hi ⊢
    rw [← integral_const_mul]
    exact integral_mono (((hξ2.sub hξ2').integrable_norm_pow two_ne_zero).const_mul _) hi
      fun ω => half_norm_sq_le_inner_zeroDiff_g _ _ _ _
  exact ⟨hJ, ⟨hξm, hξ, originValues_iff_coeffOrigin.mpr (originIntegrable_const T _ _ _ _)⟩, h23,
    Assumption25.of_monotone hJ h23
      (Constants.square (by norm_num) le_rfl zero_le_one (by norm_num) (by norm_num)) hM hMT⟩

end Spec

/-! ### An instance with a finite mark measure -/

open MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc.Driver

/-- The constant jump floor `e ↦ 1` over the Dirac mass at `0`. -/
noncomputable def unitFloor : Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac (0 : ℝ)) :=
  Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single 0 1)

/-- The constant jump floor is nonzero. -/
theorem unitFloor_ne_zero : unitFloor ≠ 0 := by
  have h := Lp.norm_const (p := 2) (μ := Measure.dirac (0 : ℝ))
    (c := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) two_ne_zero
  have h1 : ‖unitFloor‖ = 1 := h.trans (by simp)
  exact norm_ne_zero_iff.1 (h1.trans_ne one_ne_zero)

/-- **An instance with a finite mark measure and nonlinear jump feedback.** Some probability space
carries a Lévy driver with `d = 1` and `ν` the Dirac mass at `0`, on which the system with zero
diffusion, `H₀ = 1`, `T = 1` and `X₀ = 0` has a solution in the class `𝒮`. -/
theorem exists_zeroDiff_instance :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
      (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
      (U : Fin 1 → ℝ → Ω → ℝ → ℝ) (γ : Fin 1 → ℝ → Ω → ℝ → ℝ),
      SolutionSEnl D bot_le hind₀ 1 (zeroDiffCoeffs 1 unitFloor) (fun _ _ => 0) X Y Z U γ := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  obtain ⟨hJ, h22, h23, h25⟩ := Spec.zeroDiff_assumptions (d := 1) (H₀ := unitFloor) (T := 1)
    (ℱ := enlJoint ⊥ D bot_le) (P := P) (ξ₀ := fun _ => 0) stronglyMeasurable_const (memLp_const 0)
  obtain ⟨X, Y, Z, U, γ, h⟩ := (Spec.exists_solutionSEnl_unique_of_assumptions D bot_le hind₀
    one_pos one_pos hJ h22 h23 (by rw [Matrix.rank_one, Fintype.card_fin, min_self]) h25).1
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, X, Y, Z, U, γ, h⟩

end APosteriori
