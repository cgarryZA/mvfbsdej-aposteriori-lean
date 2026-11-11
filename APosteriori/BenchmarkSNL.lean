/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NonlinearMean
import APosteriori.Spec.SineExamples

/-!
# The state-nonlinear benchmark

The state-nonlinear benchmark of §6.2.5 of the a-posteriori paper is the scalar system
`n = m = d = 1` on `H = ℝ × ℝ × ℝ^{1×1} × L²(ν; ℝ)`, for a finite mark measure `ν`,

`b(y) = −tanh y`,   `σ = σ₀`,   `h = h₀`,   `f(x) = g(x) = x + ½ tanh x`,

with scalars `σ₀, h₀`, the jump coefficient being the constant `h₀` on the marks. No coefficient
depends on the time or on its law argument. Since `tanh` is increasing and `1`-Lipschitz,

`δb δY − δf δX ≤ −|δX|²`,   `δg δX ≥ |δX|²`,

and `b`, `f`, `g` are Lipschitz with constants `1`, `3/2`, `3/2`. The benchmark therefore satisfies
the joint Borel measurability of §2.2, (A1), (A2) with `L = 3/2`, (A4) with `G = 1`, `α = 1`,
`β₁ = 0`, `β₂ = 1`, Convention 3.1 on every grid and (A6) with `L_μ = 0`.

## Main definitions

* `snlF` — the scalar driver and terminal map `x ↦ x + ½ tanh x`.
* `snlCoeffs` — the coefficients of the state-nonlinear benchmark.

## Main statements

* `snlCoeffs_law_eq` — no coefficient of the benchmark depends on its law argument.
* `snl_pairing_le`, `snl_terminal_ge` — the two printed pointwise inequalities.
* `snl_assumptions` — the hypotheses of the paper for the benchmark, with one set of data.
-/

open MeasureTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law Matrix APosteriori.Spec

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
        APosteriori.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec

/-! ### The scalar maps -/

/-- `Real.tanh` is continuous. -/
@[fun_prop]
theorem continuous_tanh : Continuous Real.tanh :=
  lipschitzWith_tanh.continuous

/-- `|tanh x| < 1`. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  have hc := Real.cosh_pos x
  have h1 := Real.cosh_sq_sub_sinh_sq x
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hc, div_lt_one hc, abs_lt]
  constructor <;> nlinarith [sq_nonneg (Real.cosh x + Real.sinh x),
    sq_nonneg (Real.cosh x - Real.sinh x)]

/-- `|tanh x − tanh y| ≤ |x − y|`. -/
theorem abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have h := lipschitzWith_tanh.dist_le_mul x y
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h

/-- `(tanh x − tanh y)(x − y) ≥ 0`. -/
theorem tanh_sub_mul_sub_nonneg (x y : ℝ) : 0 ≤ (Real.tanh x - Real.tanh y) * (x - y) := by
  rcases le_total y x with h | h
  · exact mul_nonneg (sub_nonneg.mpr (strictMono_tanh.monotone h)) (sub_nonneg.mpr h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (strictMono_tanh.monotone h))
      (sub_nonpos.mpr h)

/-- The scalar driver and terminal map `x ↦ x + ½ tanh x` of the state-nonlinear benchmark. -/
noncomputable def snlF (x : ℝ) : ℝ :=
  x + 1 / 2 * Real.tanh x

/-- `x ↦ x + ½ tanh x` is continuous. -/
@[fun_prop]
theorem continuous_snlF : Continuous snlF := by
  unfold snlF
  fun_prop

/-- `x ↦ x + ½ tanh x` is strictly increasing. -/
theorem strictMono_snlF : StrictMono snlF := fun x y h => by
  have := strictMono_tanh h
  unfold snlF
  linarith

/-- `|snlF x − snlF y| ≤ (3/2) |x − y|`. -/
theorem abs_snlF_sub_le (x y : ℝ) : |snlF x - snlF y| ≤ 3 / 2 * |x - y| := by
  have h := abs_tanh_sub_le x y
  have e : snlF x - snlF y = (x - y) + 1 / 2 * (Real.tanh x - Real.tanh y) := by
    unfold snlF
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- `(snlF x − snlF y)(x − y) ≥ |x − y|²`. -/
theorem snlF_sub_mul_sub_ge (x y : ℝ) : (x - y) ^ 2 ≤ (snlF x - snlF y) * (x - y) := by
  have h := tanh_sub_mul_sub_nonneg x y
  have e : (snlF x - snlF y) * (x - y)
      = (x - y) ^ 2 + 1 / 2 * ((Real.tanh x - Real.tanh y) * (x - y)) := by
    unfold snlF
    ring
  rw [e]
  linarith

/-- `|snlF x| ≤ |x| + 1/2`. -/
theorem abs_snlF_le (x : ℝ) : |snlF x| ≤ |x| + 1 / 2 := by
  unfold snlF
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := (abs_tanh_lt_one x).le
  linarith

/-- **The printed interior inequality**: `δb δY − δf δX ≤ −|δX|²` for `b(y) = −tanh y` and
`f(x) = x + ½ tanh x`. -/
theorem snl_pairing_le (x x' y y' : ℝ) :
    (-Real.tanh y - -Real.tanh y') * (y - y') - (snlF x - snlF x') * (x - x') ≤ -|x - x'| ^ 2 := by
  have h1 := tanh_sub_mul_sub_nonneg y y'
  have h2 := snlF_sub_mul_sub_ge x x'
  rw [sq_abs]
  nlinarith

/-- **The printed terminal inequality**: `δg δX ≥ |δX|²` for `g(x) = x + ½ tanh x`. -/
theorem snl_terminal_ge (x x' : ℝ) : |x - x'| ^ 2 ≤ (snlF x - snlF x') * (x - x') := by
  rw [sq_abs]
  exact snlF_sub_mul_sub_ge x x'

/-! ### The coefficients -/

variable {E : Type*} [MeasurableSpace E]

/-- **The state-nonlinear benchmark of §6.2.5** on `H = ℝ × ℝ × ℝ^{1×1} × L²(ν; ℝ)`: for
`θ = (x, y, z, u)` and any law, `b = −tanh y`, `σ = σ₀`, `h = h₀` (the constant map on the marks),
`f = x + ½ tanh x` and `g(x, ρ) = x + ½ tanh x`. -/
noncomputable def snlCoeffs (ν : Measure E) [IsFiniteMeasure ν] (σ₀ h₀ : ℝ) : Coeffs ν 1 1 1 where
  b _ θ _ := toLp 2 fun i => -Real.tanh (θ.2.1 i)
  σ _ _ _ := EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) σ₀
  h _ _ _ := Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) h₀)
  f _ θ _ := toLp 2 fun i => snlF (θ.1 i)
  g x _ := toLp 2 fun i => snlF (x i)

variable {ν : Measure E} [IsFiniteMeasure ν] {σ₀ h₀ : ℝ}

/-- **No coefficient of the state-nonlinear benchmark depends on its law argument.** -/
theorem snlCoeffs_law_eq :
    (∀ t θ (μ ϱ : P2 (TupleH ν 1 1 1)),
      (snlCoeffs ν σ₀ h₀).b t θ μ = (snlCoeffs ν σ₀ h₀).b t θ ϱ
        ∧ (snlCoeffs ν σ₀ h₀).σ t θ μ = (snlCoeffs ν σ₀ h₀).σ t θ ϱ
        ∧ (snlCoeffs ν σ₀ h₀).h t θ μ = (snlCoeffs ν σ₀ h₀).h t θ ϱ
        ∧ (snlCoeffs ν σ₀ h₀).f t θ μ = (snlCoeffs ν σ₀ h₀).f t θ ϱ)
      ∧ ∀ x (ρ ρ' : P2 (EuclideanSpace ℝ (Fin 1))),
        (snlCoeffs ν σ₀ h₀).g x ρ = (snlCoeffs ν σ₀ h₀).g x ρ' :=
  ⟨fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩

/-- **The state-nonlinear benchmark is time-independent.** -/
theorem timeIndependent_snl (T : ℝ) : TimeIndependent T (snlCoeffs ν σ₀ h₀) :=
  fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

@[simp]
theorem snlCoeffs_b_apply (t : ℝ) (θ : TupleH ν 1 1 1) (μ : P2 (TupleH ν 1 1 1)) :
    (snlCoeffs ν σ₀ h₀).b t θ μ 0 = -Real.tanh (θ.2.1 0) := rfl

@[simp]
theorem snlCoeffs_f_apply (t : ℝ) (θ : TupleH ν 1 1 1) (μ : P2 (TupleH ν 1 1 1)) :
    (snlCoeffs ν σ₀ h₀).f t θ μ 0 = snlF (θ.1 0) := rfl

@[simp]
theorem snlCoeffs_g_apply (x : EuclideanSpace ℝ (Fin 1)) (ρ : P2 (EuclideanSpace ℝ (Fin 1))) :
    (snlCoeffs ν σ₀ h₀).g x ρ 0 = snlF (x 0) := rfl

/-- The inner product on `ℝ¹` is the product of the coordinates. -/
theorem inner_fin_one (a b : EuclideanSpace ℝ (Fin 1)) : inner ℝ a b = a 0 * b 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply', conj_trivial, mul_comm]

/-! ### Lipschitz bounds -/

/-- **(A2), interior, pointwise**: `|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ (3/2)(|δX| + |δY| + |δZ|_F
+ ‖δU‖_{L²(ν)} + W₂(μ, μ'))`. -/
theorem lipschitzCoefficients_snl :
    LipschitzCoefficients (3 / 2)
      (w2H (HX := EuclideanSpace ℝ (Fin 1)) (HY := EuclideanSpace ℝ (Fin 1))
        (HZY := EuclideanSpace ℝ (Fin 1 × Fin 1)) (HUY := Lp (EuclideanSpace ℝ (Fin 1)) 2 ν))
      (snlCoeffs ν σ₀ h₀).b (snlCoeffs ν σ₀ h₀).σ (snlCoeffs ν σ₀ h₀).h (snlCoeffs ν σ₀ h₀).f := by
  intro t θ θ' μ μ'
  have hb : ‖(snlCoeffs ν σ₀ h₀).b t θ μ - (snlCoeffs ν σ₀ h₀).b t θ' μ'‖
      ≤ ‖θ.2.1 - θ'.2.1‖ := by
    rw [norm_fin_one, norm_fin_one, PiLp.sub_apply, PiLp.sub_apply, snlCoeffs_b_apply,
      snlCoeffs_b_apply, show -Real.tanh (θ.2.1 0) - -Real.tanh (θ'.2.1 0)
        = -(Real.tanh (θ.2.1 0) - Real.tanh (θ'.2.1 0)) by ring, abs_neg]
    exact abs_tanh_sub_le _ _
  have hf : ‖(snlCoeffs ν σ₀ h₀).f t θ μ - (snlCoeffs ν σ₀ h₀).f t θ' μ'‖
      ≤ 3 / 2 * ‖θ.1 - θ'.1‖ := by
    rw [norm_fin_one, norm_fin_one, PiLp.sub_apply, PiLp.sub_apply, snlCoeffs_f_apply,
      snlCoeffs_f_apply]
    exact abs_snlF_sub_le _ _
  have hσ : ‖(snlCoeffs ν σ₀ h₀).σ t θ μ - (snlCoeffs ν σ₀ h₀).σ t θ' μ'‖ = 0 := by
    simp [snlCoeffs]
  have hh : ‖(snlCoeffs ν σ₀ h₀).h t θ μ - (snlCoeffs ν σ₀ h₀).h t θ' μ'‖ = 0 := by
    simp [snlCoeffs]
  rw [hσ, hh]
  unfold tupleNorm
  simp only [Prod.fst_sub, Prod.snd_sub]
  have := norm_nonneg (θ.2.2.1 - θ'.2.2.1)
  have := norm_nonneg (θ.2.2.2 - θ'.2.2.2)
  have := norm_nonneg (θ.1 - θ'.1)
  have := norm_nonneg (θ.2.1 - θ'.2.1)
  have := w2H_nonneg μ μ'
  nlinarith

/-- **(A2), terminal, pointwise**: `|g(x, ρ) − g(x', ρ')| ≤ (3/2)(|x − x'| + W₂(ρ, ρ'))`. -/
theorem lipschitzTerminalP2_snl : LipschitzTerminalP2 (3 / 2) (snlCoeffs ν σ₀ h₀).g := by
  intro x x' ρ ρ'
  rw [norm_fin_one, norm_fin_one, PiLp.sub_apply, PiLp.sub_apply, snlCoeffs_g_apply,
    snlCoeffs_g_apply]
  have := abs_snlF_sub_le (x 0) (x' 0)
  have := w2P_nonneg ρ ρ'
  nlinarith

variable [MeasurableSpace.CountablyGenerated E]
  {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

omit [MeasurableSpace.CountablyGenerated E] in
/-- (A2), terminal, along the diagonal, with `L = 3/2`. -/
theorem terminalLipschitz_snl : TerminalLipschitz ℱ P T (3 / 2) (snlCoeffs ν σ₀ h₀).g :=
  terminalLipschitz_of_lipschitzTerminalP2 lipschitzTerminalP2_snl

/-- (A2), interior, along the diagonal, with `L = 3/2`. -/
theorem diagonalLipschitzH_snl : DiagonalLipschitzH ℱ P T (3 / 2) (snlCoeffs ν σ₀ h₀) :=
  Eventually.of_forall fun t Θ Θ' _ _ _ _ => Eventually.of_forall fun ω =>
    lipschitzCoefficients_snl t (Θ ω) (Θ' ω) _ _

/-- (A1): the origin values are independent of the time. -/
theorem coeffOrigin_snl (T : ℝ) : CoeffOrigin T (snlCoeffs ν σ₀ h₀) :=
  originIntegrable_const T _ _ _ _

/-- The coefficients are continuous, hence Borel measurable on `[0, T] × H × P₂(H)`. -/
theorem coeffBorelW2_snl (T : ℝ) : CoeffBorelW2 T (snlCoeffs ν σ₀ h₀) := by
  set S := Set.Icc (0 : ℝ) T × TupleH ν 1 1 1 × TupleP2WH ν 1 1 1
  have hθ : Continuous fun p : S => p.2.1 := continuous_fst.comp continuous_snd
  have hy : Continuous fun p : S => p.2.1.2.1 := hθ.snd.fst
  have hx : Continuous fun p : S => p.2.1.1 := hθ.fst
  exact
    { b_meas := (by fun_prop : Continuous fun p : S =>
          (toLp 2 fun i => -Real.tanh (p.2.1.2.1 i) : EuclideanSpace ℝ (Fin 1))).borel_measurable
      σ_meas := continuous_const.borel_measurable
      h_meas := continuous_const.borel_measurable
      f_meas := (by fun_prop : Continuous fun p : S =>
          (toLp 2 fun i => snlF (p.2.1.1 i) : EuclideanSpace ℝ (Fin 1))).borel_measurable }

omit [MeasurableSpace.CountablyGenerated E] in
/-- The terminal map `(x, ρ) ↦ x + ½ tanh x` is continuous on `ℝ × P₂(ℝ)`. -/
theorem continuous_snl_g :
    Continuous fun p : EuclideanSpace ℝ (Fin 1) × P2W (EuclideanSpace ℝ (Fin 1)) =>
      (snlCoeffs ν σ₀ h₀).g p.1 p.2.toP2 := by
  simp only [snlCoeffs]
  fun_prop

/-- The joint Borel measurability of §2.2. -/
theorem jointBorel_snl (T : ℝ) : JointBorel T (snlCoeffs ν σ₀ h₀) :=
  jointBorel_iff.mpr ⟨coeffBorelW2_snl T, continuous_snl_g.borel_measurable⟩

/-! ### Monotonicity -/

omit [MeasurableSpace.CountablyGenerated E] in
/-- The interior pairing at `G = 1`, pointwise:
`⟨δb, δY⟩ + ⟨δσ, δZ⟩_F + ⟨−δf, δX⟩ + ⟨δh, δU⟩_{L²(ν)} = δb δY − δf δX`. -/
theorem interiorPairing_snl (t : ℝ) (θ θ' : TupleH ν 1 1 1) (μ μ' : P2 (TupleH ν 1 1 1)) :
    interiorPairing (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν)
        (diagDiff (snlCoeffs ν σ₀ h₀) t θ θ' μ μ')
      = (-Real.tanh (θ.2.1 0) - -Real.tanh (θ'.2.1 0)) * (θ.2.1 0 - θ'.2.1 0)
        - (snlF (θ.1 0) - snlF (θ'.1 0)) * (θ.1 0 - θ'.1 0) := by
  simp only [interiorPairing, diagDiff, GX_one, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]
  have hσ : (snlCoeffs ν σ₀ h₀).σ t θ μ - (snlCoeffs ν σ₀ h₀).σ t θ' μ' = 0 := by
    simp [snlCoeffs]
  have hh : (snlCoeffs ν σ₀ h₀).h t θ μ - (snlCoeffs ν σ₀ h₀).h t θ' μ' = 0 := by
    simp [snlCoeffs]
  rw [hσ, hh, inner_zero_left, inner_zero_left, add_zero, add_zero, inner_neg_left,
    inner_fin_one, inner_fin_one]
  simp only [PiLp.sub_apply, snlCoeffs_b_apply, snlCoeffs_f_apply]
  ring

omit [MeasurableSpace.CountablyGenerated E] in
/-- The dissipation at `G = 1`, `β₁ = 0`, `β₂ = 1` is `−|δX|²`. -/
theorem dissipation_snl (t : ℝ) (θ θ' : TupleH ν 1 1 1) (μ μ' : P2 (TupleH ν 1 1 1)) :
    dissipation (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν) 0 1
        (diagDiff (snlCoeffs ν σ₀ h₀) t θ θ' μ μ')
      = -|θ.1 0 - θ'.1 0| ^ 2 := by
  simp only [dissipation, diagDiff, GX_one, ContinuousLinearMap.id_apply, neg_zero, zero_mul,
    zero_sub, one_mul, norm_fin_one, PiLp.sub_apply]

omit [IsProbabilityMeasure P] [MeasurableSpace.CountablyGenerated E] in
/-- The terminal pairing is bounded by `(3/2)|δX|²`, hence integrable for square-integrable
states. -/
theorem integrable_inner_snl_g_sub {ξ ξ' : Ω → EuclideanSpace ℝ (Fin 1)} (hξ : MemLp ξ 2 P)
    (hξ' : MemLp ξ' 2 P) (ρ ρ' : P2 (EuclideanSpace ℝ (Fin 1))) :
    Integrable (fun ω => inner ℝ ((snlCoeffs ν σ₀ h₀).g (ξ ω) ρ
      - (snlCoeffs ν σ₀ h₀).g (ξ' ω) ρ') (ξ ω - ξ' ω)) P := by
  have hd : MemLp (fun ω => ξ ω - ξ' ω) 2 P := hξ.sub hξ'
  have hc : ∀ ρ : P2 (EuclideanSpace ℝ (Fin 1)),
      Continuous fun x => (snlCoeffs ν σ₀ h₀).g x ρ := fun ρ => by
    simp only [snlCoeffs]
    fun_prop
  have hm : AEStronglyMeasurable (fun ω => inner ℝ ((snlCoeffs ν σ₀ h₀).g (ξ ω) ρ
      - (snlCoeffs ν σ₀ h₀).g (ξ' ω) ρ') (ξ ω - ξ' ω)) P :=
    (((hc ρ).comp_aestronglyMeasurable hξ.aestronglyMeasurable).sub
      ((hc ρ').comp_aestronglyMeasurable hξ'.aestronglyMeasurable)).inner hd.aestronglyMeasurable
  refine ((hd.integrable_norm_pow two_ne_zero).const_mul (3 / 2)).mono' hm
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 := lipschitzTerminalP2_snl (ν := ν) (σ₀ := σ₀) (h₀ := h₀) (ξ ω) (ξ' ω) ρ ρ
  rw [w2P_self, add_zero] at h1
  calc ‖(snlCoeffs ν σ₀ h₀).g (ξ ω) ρ - (snlCoeffs ν σ₀ h₀).g (ξ' ω) ρ'‖ * ‖ξ ω - ξ' ω‖
      = ‖(snlCoeffs ν σ₀ h₀).g (ξ ω) ρ - (snlCoeffs ν σ₀ h₀).g (ξ' ω) ρ‖ * ‖ξ ω - ξ' ω‖ := rfl
    _ ≤ 3 / 2 * ‖ξ ω - ξ' ω‖ * ‖ξ ω - ξ' ω‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = 3 / 2 * ‖ξ ω - ξ' ω‖ ^ 2 := by ring

omit [MeasurableSpace.CountablyGenerated E] in
/-- (A4), terminal, with `G = 1` and `α = 1`. -/
theorem terminalMonotone_snl :
    TerminalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (snlCoeffs ν σ₀ h₀).g := by
  intro ξ ξ' _ _ hξ hξ'
  simp only [GX_one, ContinuousLinearMap.id_apply, one_mul]
  refine integral_mono ((hξ.sub hξ').integrable_norm_pow two_ne_zero)
    (integrable_inner_snl_g_sub hξ hξ' _ _) fun ω => ?_
  rw [inner_fin_one, norm_fin_one]
  simp only [PiLp.sub_apply, snlCoeffs_g_apply]
  exact snl_terminal_ge _ _

/-- (A4), interior, with `G = 1`, `β₁ = 0` and `β₂ = 1`. -/
theorem diagonalMonotone_snl :
    DiagonalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 (snlCoeffs ν σ₀ h₀) := by
  filter_upwards [(diagonalLipschitzH_snl : DiagonalLipschitzH ℱ P T (3 / 2)
    (snlCoeffs ν σ₀ h₀)), ae_restrict_mem measurableSet_Icc] with t hLt htI Θ Θ' hs hs' h2 h2'
  have hI := integrable_interiorPairing_of_diagonalLipschitzHAt
    (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (coeffBorelW2_snl T) htI hLt hs hs' h2 h2'
  have hD : Integrable (fun ω => dissipation (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν)
      0 1 (diagDiff (snlCoeffs ν σ₀ h₀) t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ'))) P := by
    simp only [dissipation_snl]
    have h0 : MemLp (fun ω => (Θ ω).1 - (Θ' ω).1) 2 P := (h2.sub h2').fst
    exact ((h0.integrable_norm_pow two_ne_zero).neg).congr (Eventually.of_forall fun ω => by
      simp [norm_fin_one])
  refine integral_mono hI hD fun ω => ?_
  rw [interiorPairing_snl, dissipation_snl]
  exact snl_pairing_le _ _ _ _

/-- The constants `(α, β₁, β₂) = (1, 0, 1)` are admissible at `n = m = 1`. -/
theorem constants_snl : Constants 1 1 1 0 1 :=
  Constants.square zero_le_one le_rfl zero_le_one (by norm_num) (by norm_num)

/-- **The hypotheses of the paper for the state-nonlinear benchmark**: for a horizon `T > 0` and
`ξ₀ ∈ L²(Ω, ℱ₀; ℝ)`, the joint Borel measurability of §2.2, (A1), (A2) with `L = 3/2`, (A4) with
`G = 1`, `α = 1`, `β₁ = 0`, `β₂ = 1`, Convention 3.1 on every grid, time independence and (A6) with
`L_μ = 0`. -/
theorem snl_assumptions (hT : 0 < T) {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)}
    (hξm : StronglyMeasurable[ℱ 0] ξ₀) (hξ : MemLp ξ₀ 2 P) :
    JointBorel T (snlCoeffs ν σ₀ h₀)
      ∧ Assumption22 ℱ P T (snlCoeffs ν σ₀ h₀) ξ₀
      ∧ Assumption23 ℱ P T (3 / 2) (snlCoeffs ν σ₀ h₀)
      ∧ Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 (snlCoeffs ν σ₀ h₀)
      ∧ (∀ N, Convention31 ℱ P T N (1 : Matrix (Fin 1) (Fin 1) ℝ) (3 / 2) 0 1
          (snlCoeffs ν σ₀ h₀))
      ∧ TimeIndependent T (snlCoeffs ν σ₀ h₀)
      ∧ AssumptionC1 T 0 (snlCoeffs ν σ₀ h₀) := by
  have hJ := jointBorel_snl (ν := ν) (σ₀ := σ₀) (h₀ := h₀) T
  have h23 : Assumption23 ℱ P T (3 / 2) (snlCoeffs ν σ₀ h₀) :=
    assumption23_iff.mpr ⟨by norm_num, diagonalLipschitzH_snl, terminalLipschitz_snl⟩
  have h25 := Assumption25.of_monotone hJ h23 constants_snl diagonalMonotone_snl
    terminalMonotone_snl
  have hreg := coeffTimeRegular_of_timeIndependent (timeIndependent_snl (ν := ν) (σ₀ := σ₀)
    (h₀ := h₀) T)
  exact ⟨hJ, ⟨hξm, hξ, originValues_iff_coeffOrigin.mpr (coeffOrigin_snl T)⟩, h23, h25,
    Spec.convention31_of_assumptions hT hJ h23 h25 hreg, timeIndependent_snl T,
    Spec.assumptionC1_of_law_eq le_rfl snlCoeffs_law_eq.1 snlCoeffs_law_eq.2⟩

end APosteriori
