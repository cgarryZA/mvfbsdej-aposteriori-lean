/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.RegRate
import APosteriori.ZeroDiffusionInstance

/-!
# First-order path regularity under saturated noise feedback

For `H₀ ∈ L²(ν; ℝ)` and `g : ℝ → ℝ` the scalar system `n = m = 1` with, at `θ = (x, y, z, u)`,

`b = −y`, `σ = 1 − z − tanh z`, `h = H₀ − u − tanh(⟨u, H₀⟩) H₀`, `f = x`, `g(x)`,

the diffusion coefficient acting entrywise on `z ∈ ℝ^{1×d}`, satisfies the pointwise conditions with
`G = 1`, `α = 0`, `β₁ = β₂ = 1` when `g` is nondecreasing and Lipschitz. The noise coefficients are
not affine in `(z, u)` and `g` need not be differentiable. For a finite mark measure every solution
has `Reg(τ) = O(τ)`. The system without jumps is the case `ν = 0`.

## Main definitions

* `satFeedbackCoeffs` — the coefficients of the system.

## Main statements

* `pointwiseHyps_satFeedback` — the pointwise conditions.
* `satFeedback_σ_not_affine` — the diffusion coefficient is not affine in `z`.
* `exists_reg_le_satFeedback` — `Reg(τ) = O(τ)` for every solution.
* `exists_satFeedback_brownian_instance`, `exists_satFeedback_jump_instance` — instances without
  jumps and with `g(x) = max x 0`, and with a jump mark and nonlinear feedback in both noises.
-/

open MeasureTheory Filter ProbabilityTheory MVFBSDEJ.Law MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Existence APosteriori.FrozenLaw
  MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc.Driver
open scoped NNReal ENNReal

namespace APosteriori

universe u v w

section Coefficients

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {d : ℕ}

/-- The diffusion feedback `z ↦ 1 − z − tanh z`, entrywise. -/
noncomputable def satFeedback (z : EuclideanSpace ℝ (Fin 1 × Fin d)) :
    EuclideanSpace ℝ (Fin 1 × Fin d) :=
  WithLp.toLp 2 fun p => 1 - z p - Real.tanh (z p)

/-- **The scalar system with saturated noise feedback**: at `θ = (x, y, z, u)`, `b = −y`,
`σ = 1 − z − tanh z`, `h = H₀ − u − tanh(⟨u, H₀⟩) H₀`, `f = x` and terminal function `g`. -/
noncomputable def satFeedbackCoeffs (d : ℕ) (g : ℝ → ℝ)
    (H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) : Coeffs ν 1 1 d where
  b _ θ _ := -θ.2.1
  σ _ θ _ := satFeedback θ.2.2.1
  h _ θ _ := tanhFeedback H₀ θ.2.2.2
  f _ θ _ := θ.1
  g x _ := WithLp.toLp 2 fun i => g (x i)

/-- The Lipschitz constant `max (max 2 (1 + ‖H₀‖²)) K` of the system. -/
noncomputable def satFeedbackLip (K : ℝ≥0) (H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) : ℝ :=
  max (max 2 (1 + ‖H₀‖ ^ 2)) K

variable {g : ℝ → ℝ} {H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν} {K : ℝ≥0}

theorem abs_tanh_sub_tanh_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have h := lipschitzWith_tanh.dist_le_mul a b
  rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h

/-- The diffusion feedback is Lipschitz with constant `2`. -/
theorem norm_satFeedback_sub_le (z z' : EuclideanSpace ℝ (Fin 1 × Fin d)) :
    ‖satFeedback z - satFeedback z'‖ ≤ 2 * ‖z - z'‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  simp only [satFeedback, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have h := sq_le_sq' (neg_le_of_abs_le (abs_tanh_sub_tanh_le (z p) (z' p)))
    (le_of_abs_le (abs_tanh_sub_tanh_le (z p) (z' p)))
  rw [sq_abs] at h
  nlinarith [sq_nonneg ((z p - z' p) - (Real.tanh (z p) - Real.tanh (z' p)))]

/-- **The diffusion pairing**: `⟨δσ, δz⟩ ≤ −|δz|²`, as `tanh` is nondecreasing. -/
theorem inner_satFeedback_sub_le (z z' : EuclideanSpace ℝ (Fin 1 × Fin d)) :
    inner ℝ (satFeedback z - satFeedback z') (z - z') ≤ -‖z - z'‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h : 0 ≤ (z p - z' p) * (Real.tanh (z p) - Real.tanh (z' p)) := by
    rcases le_total (z p) (z' p) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
        (sub_nonpos.2 (strictMono_tanh.monotone h))
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (strictMono_tanh.monotone h))
  simp only [satFeedback, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
    conj_trivial]
  nlinarith

/-- **The diffusion coefficient is not affine in `z`** when `d > 0`. -/
theorem satFeedback_σ_not_affine (hd : 0 < d) (t : ℝ) (μ : P2 (TupleH ν 1 1 d)) :
    ¬ ∃ (A : EuclideanSpace ℝ (Fin 1 × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1 × Fin d))
      (B : EuclideanSpace ℝ (Fin 1 × Fin d)),
      ∀ z, (satFeedbackCoeffs d g H₀).σ t (0, 0, z, 0) μ = A z + B := by
  rintro ⟨A, B, h⟩
  set p : Fin 1 × Fin d := (0, ⟨0, hd⟩)
  set e : EuclideanSpace ℝ (Fin 1 × Fin d) := EuclideanSpace.single p 1
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1 × Fin d) => v p) (h 0)
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1 × Fin d) => v p) (h e)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1 × Fin d) => v p) (h ((2 : ℝ) • e))
  simp only [satFeedbackCoeffs, satFeedback, map_zero, map_smul, PiLp.add_apply, PiLp.zero_apply,
    PiLp.smul_apply, smul_eq_mul, Real.tanh_zero, e, PiLp.single_apply, if_true,
    mul_one] at h0 h1 h2
  have h3 : Real.tanh 2 = 2 * Real.tanh 1 := by linarith
  have hs := Real.sinh_pos_iff.2 one_pos
  have hc := Real.cosh_pos 1
  have e2 : (2 : ℝ) = 2 * 1 := by norm_num
  rw [e2, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul,
    Real.cosh_two_mul] at h3
  simp only [mul_one] at h3
  rw [mul_div_assoc', div_eq_div_iff (by positivity) hc.ne'] at h3
  nlinarith [pow_pos hs 3]

/-- **The system satisfies the pointwise conditions** with `G = 1`, `α = 0` and `β₁ = β₂ = 1`, for
a nondecreasing `g` with Lipschitz constant `K`. -/
theorem pointwiseHyps_satFeedback (hgL : LipschitzWith K g) (hgm : Monotone g) :
    PointwiseHyps (1 : Matrix (Fin 1) (Fin 1) ℝ) (satFeedbackLip K H₀) 0 1 1
      (satFeedbackCoeffs d g H₀) where
  lip t θ θ' μ μ' := by
    have eb : -θ.2.1 - -θ'.2.1 = -(θ.2.1 - θ'.2.1) := by abel
    have l1 : 2 ≤ satFeedbackLip K H₀ := (le_max_left _ _).trans (le_max_left _ _)
    have l2 : 1 + ‖H₀‖ ^ 2 ≤ satFeedbackLip K H₀ := (le_max_right _ _).trans (le_max_left _ _)
    have hz := (norm_satFeedback_sub_le θ.2.2.1 θ'.2.2.1).trans
      (mul_le_mul_of_nonneg_right l1 (norm_nonneg _))
    have hu := (norm_tanhFeedback_sub_le (H₀ := H₀) θ.2.2.2 θ'.2.2.2).trans
      (mul_le_mul_of_nonneg_right l2 (norm_nonneg _))
    have hy := mul_le_mul_of_nonneg_right (one_le_two.trans l1) (norm_nonneg (θ.2.1 - θ'.2.1))
    have hx := mul_le_mul_of_nonneg_right (one_le_two.trans l1) (norm_nonneg (θ.1 - θ'.1))
    simp only [satFeedbackCoeffs, eb, norm_neg, tupleNorm, Prod.fst_sub, Prod.snd_sub]
    rw [mul_add, mul_add, mul_add]
    linarith
  mono t θ θ' μ μ' := by
    have eb : -θ.2.1 - -θ'.2.1 = -(θ.2.1 - θ'.2.1) := by abel
    have hz := inner_satFeedback_sub_le θ.2.2.1 θ'.2.2.1
    have hu := inner_tanhFeedback_sub_le (H₀ := H₀) θ.2.2.2 θ'.2.2.2
    simp only [interiorPairing, dissipation, diagDiff, satFeedbackCoeffs, GX_one, GZ_one, GU_one,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id, eb, inner_neg_left,
      real_inner_self_eq_norm_sq]
    linarith
  lip_g x x' ρ ρ' := (norm_nlTerm_g_sub_le (ν := ν) (κ := 1) (σ₀ := 0) (d := d) (h₀ := H₀) hgL
    x x' ρ ρ').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  mono_g x x' ρ ρ' := by
    rw [zero_mul, GX_one, ContinuousLinearMap.id_apply]
    exact inner_nlTerm_g_sub_nonneg (ν := ν) (κ := 1) (σ₀ := 0) (d := d) (h₀ := H₀) hgm x x' ρ ρ'

/-- The constants `(0, 1, 1)` are admissible at `n = m = 1`. -/
theorem constants_satFeedback : Constants 1 1 0 1 1 :=
  Constants.square le_rfl zero_le_one zero_le_one (by norm_num) (by norm_num)

theorem satFeedbackLip_nonneg : 0 ≤ satFeedbackLip K H₀ :=
  K.coe_nonneg.trans (le_max_right _ _)

/-- The system is time-independent. -/
theorem timeIndependent_satFeedback (T : ℝ) : TimeIndependent T (satFeedbackCoeffs d g H₀) :=
  fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

open MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec

/-- **The joint Borel measurability of §2.2**: the coefficients are continuous. -/
theorem jointBorel_satFeedback (hg : Continuous g) (T : ℝ) :
    JointBorel T (satFeedbackCoeffs d g H₀) := by
  set S := Set.Icc (0 : ℝ) T × TupleH ν 1 1 d × TupleP2WH ν 1 1 d
  have hθ : Continuous fun p : S => p.2.1 := continuous_fst.comp continuous_snd
  have hz : Continuous (satFeedback (d := d)) := by
    have := lipschitzWith_tanh.continuous
    unfold satFeedback
    fun_prop
  have hu : Continuous (tanhFeedback H₀) :=
    (continuous_const.sub continuous_id).sub
      ((lipschitzWith_tanh.continuous.comp (continuous_id.inner continuous_const)).smul
        continuous_const)
  exact jointBorel_iff.mpr ⟨
    { b_meas := hθ.snd.fst.neg.borel_measurable
      σ_meas := (hz.comp hθ.snd.snd.fst).borel_measurable
      h_meas := (hu.comp hθ.snd.snd.snd).borel_measurable
      f_meas := hθ.fst.borel_measurable },
    (continuous_nlTerm_g (ν := ν) (κ := 1) (σ₀ := 0) (d := d) (h₀ := H₀) hg).borel_measurable⟩

/-- **Assumption 2.2, origin values**: they are independent of the time. -/
theorem originValues_satFeedback (T : ℝ) : OriginValues T (satFeedbackCoeffs d g H₀) :=
  originValues_iff_coeffOrigin.mpr (originIntegrable_const T _ _ _ _)

end Coefficients

/-! ### Solutions and their path regularity -/

section Solutions

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} {T : ℝ} {g : ℝ → ℝ}
  {H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν} {K : ℝ≥0}

/-- **Existence for the system with saturated noise feedback**, for `d ≥ 1`, `T > 0`, a
nondecreasing Lipschitz `g` and an initial datum `ξ₀ ∈ L²(ℱ₀)`. -/
theorem exists_solutionSEnl_satFeedback [SigmaFinite ν] (D : LevyDriver.{u, v, w} P d ν)
    (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hd : 0 < d) (hT : 0 < T)
    (hgL : LipschitzWith K g) (hgm : Monotone g) {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)}
    (hξm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀) (hξ : MemLp ξ₀ 2 P) :
    ∃ (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin d → ℝ)
      (U : Fin 1 → ℝ → Ω → E → ℝ) (γ : Fin 1 → ℝ → Ω → E → ℝ),
      SolutionSEnl D h𝒢₀ hind₀ T (satFeedbackCoeffs d g H₀) (fun i ω => ξ₀ ω i) X Y Z U γ := by
  have hJ := jointBorel_satFeedback (d := d) (H₀ := H₀) hgL.continuous T
  have hC := pointwiseHyps_satFeedback (d := d) (H₀ := H₀) hgL hgm
  exact (Spec.exists_solutionSEnl_unique_of_assumptions D h𝒢₀ hind₀ hd hT hJ
    ⟨hξm, hξ, originValues_satFeedback T⟩ (hC.assumption23 satFeedbackLip_nonneg)
    (by rw [Matrix.rank_one, Fintype.card_fin, min_self])
    (hC.assumption25 satFeedbackLip_nonneg hJ constants_satFeedback)).1

/-- **`Reg(τ) = O(τ)` under saturated noise feedback**: for a finite mark measure, `d ≥ 1`, every
horizon and every nondecreasing Lipschitz `g`, each solution in the class `𝒮` has a constant
`K' < ∞` with `Reg(τ) ≤ K' τ` on every uniform grid. -/
theorem exists_reg_le_satFeedback [IsFiniteMeasure ν] {D : LevyDriver.{u, v, w} P d ν}
    {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} (hd : 0 < d) (hT : 0 < T)
    (hgL : LipschitzWith K g) (hgm : Monotone g) {ξ₀ : Fin 1 → Ω → ℝ} {X : Fin 1 → ℝ → Ω → ℝ}
    {Y : Fin 1 → ℝ → Ω → ℝ} {Z : Fin 1 → ℝ → Ω → Fin d → ℝ} {U : Fin 1 → ℝ → Ω → E → ℝ}
    {γ : Fin 1 → ℝ → Ω → E → ℝ}
    (h : SolutionSEnl D h𝒢₀ hind₀ T (satFeedbackCoeffs d g H₀) ξ₀ X Y Z U γ) :
    ∃ K' : ℝ≥0∞, K' ≠ ⊤ ∧ ∀ N : ℕ, 0 < N →
      reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U ≤ K' * ENNReal.ofReal (T / N) := by
  obtain ⟨K', hK', hle⟩ := h.exists_reg_le_of_pointwiseHyps one_pos one_pos hd hT
    satFeedbackLip_nonneg (pointwiseHyps_satFeedback hgL hgm)
    (by rw [Matrix.rank_one, Fintype.card_fin, min_self]) constants_satFeedback
    (jointBorel_satFeedback hgL.continuous T) (originValues_satFeedback T)
    (coeffTimeRegular_of_timeIndependent (timeIndependent_satFeedback T))
  refine ⟨K', hK', fun N hN => (hle N hN).trans (le_of_eq ?_)⟩
  rw [timeModulus_eq_zero_of_timeIndependent (timeIndependent_satFeedback T)]
  simp

end Solutions

/-! ### Instances -/

/-- The positive part is `1`-Lipschitz and nondecreasing. -/
theorem lipschitzWith_posPart_real : LipschitzWith 1 fun x : ℝ => max x 0 :=
  LipschitzWith.id.max_const 0

theorem monotone_posPart_real : Monotone fun x : ℝ => max x 0 := fun _ _ h => max_le_max h le_rfl

/-- **An instance without jumps**: some probability space carries a Lévy driver with `d = 1` and
`ν = 0`, on which `dX = −Y dt + (1 − Z − tanh Z) dW`, `dY = −X dt + Z dW`, `X₀ = 0`,
`Y_T = max X_T 0` has a solution in the class `𝒮`, with `Reg(τ) = O(τ)`. -/
theorem exists_satFeedback_brownian_instance {T : ℝ} (hT : 0 < T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (0 : Measure ℝ))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
      (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
      (U : Fin 1 → ℝ → Ω → ℝ → ℝ) (γ : Fin 1 → ℝ → Ω → ℝ → ℝ),
      SolutionSEnl D bot_le hind₀ T (satFeedbackCoeffs 1 (fun x => max x 0) 0) (fun _ _ => 0)
        X Y Z U γ
      ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ N : ℕ, 0 < N →
        reg (enlJoint ⊥ D bot_le) P 0 T N X Y Z U ≤ K * ENNReal.ofReal (T / N) := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 ℝ (0 : Measure ℝ)
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  obtain ⟨X, Y, Z, U, γ, h⟩ := exists_solutionSEnl_satFeedback (H₀ := 0) D bot_le hind₀ one_pos hT
    lipschitzWith_posPart_real monotone_posPart_real (ξ₀ := fun _ => 0) stronglyMeasurable_const
    (memLp_const 0)
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, X, Y, Z, U, γ, h,
    exists_reg_le_satFeedback one_pos hT lipschitzWith_posPart_real monotone_posPart_real h⟩

/-- **An instance with jumps**: some probability space carries a Lévy driver with `d = 1` and `ν`
the Dirac mass at `0`, on which the system with `g(x) = max x 0` and the jump floor `H₀ = 1 ≠ 0`,
for which `h` is not affine in `u`, has a solution in the class `𝒮`, with `Reg(τ) = O(τ)`. -/
theorem exists_satFeedback_jump_instance {T : ℝ} (hT : 0 < T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
      (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
      (U : Fin 1 → ℝ → Ω → ℝ → ℝ) (γ : Fin 1 → ℝ → Ω → ℝ → ℝ),
      SolutionSEnl D bot_le hind₀ T (satFeedbackCoeffs 1 (fun x => max x 0) unitFloor)
        (fun _ _ => 0) X Y Z U γ
      ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ N : ℕ, 0 < N →
        reg (enlJoint ⊥ D bot_le) P (Measure.dirac (0 : ℝ)) T N X Y Z U
          ≤ K * ENNReal.ofReal (T / N) := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  obtain ⟨X, Y, Z, U, γ, h⟩ := exists_solutionSEnl_satFeedback (H₀ := unitFloor) D bot_le hind₀
    one_pos hT lipschitzWith_posPart_real monotone_posPart_real (ξ₀ := fun _ => 0)
    stronglyMeasurable_const (memLp_const 0)
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, X, Y, Z, U, γ, h,
    exists_reg_le_satFeedback one_pos hT lipschitzWith_posPart_real monotone_posPart_real h⟩

end APosteriori
