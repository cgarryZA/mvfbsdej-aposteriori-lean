/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkSineMonotone
import APosteriori.Spec.Preamble6
import APosteriori.WellPosedness.Spec.Bridge25

/-!
# The scalar feedback system with a nonlinear terminal function

For `κ > 0`, a diffusion floor `σ₀ ∈ ℝ^{1×d}`, a jump floor `h₀ ∈ L²(ν; ℝ)` and a function
`g : ℝ → ℝ`, the scalar system `n = m = 1` has, at `θ = (x, y, z, u)` and a law `ρ` on `ℝ`,

`b = −κ y`, `σ = σ₀ − κ z`, `h = h₀ − κ u`, `f = κ⁻¹ x`, `g(x, ρ) = g(x)`.

The interior coefficients are affine and no coefficient depends on its law argument. The interior
inequality of Assumption 2.5 holds with equality at `G = 1`, `β₁ = κ` and `β₂ = κ⁻¹`; its terminal
inequality holds with `α = 0` when `g` is nondecreasing. If `g` is also Lipschitz, the coefficients
satisfy the hypotheses of the well-posedness theorem, on every horizon and for every σ-finite
mark measure.

## Main definitions

* `nlTermCoeffs` — the coefficients of the system.
* `nlTermLip` — the interior Lipschitz constant `max κ κ⁻¹`.

## Main statements

* `lipschitzCoefficients_nlTerm`, `lipschitzTerminalP2_nlTerm` — Assumption 2.3, pointwise.
* `interiorPairing_nlTerm` — the interior pairing equals the dissipation at `(κ, κ⁻¹)`.
* `terminalMonotone_nlTerm` — the terminal inequality with `α = 0`.
* `Spec.nlTerm_assumptions` — the joint Borel measurability and Assumptions 2.2, 2.3 and 2.5.
* `Spec.exists_solutionSEnl_unique_nlTerm` — existence and uniqueness of the solution.
-/

open MeasureTheory Filter ProbabilityTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence
open scoped NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) {d : ℕ} (κ : ℝ) (g : ℝ → ℝ)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)

/-- **The scalar feedback system with terminal function `g`** on `H = ℝ × ℝ × ℝ^{1×d} × L²(ν; ℝ)`:
for `θ = (x, y, z, u)` and a law `ρ` on `ℝ`, `b = −κ y`, `σ = σ₀ − κ z`, `h = h₀ − κ u`,
`f = κ⁻¹ x`, `g(x, ρ) = g(x)`. -/
noncomputable def nlTermCoeffs : Coeffs ν 1 1 d where
  b _ θ _ := -(κ • θ.2.1)
  σ _ θ _ := σ₀ - κ • θ.2.2.1
  h _ θ _ := h₀ - κ • θ.2.2.2
  f _ θ _ := κ⁻¹ • θ.1
  g x _ := WithLp.toLp 2 fun i => g (x i)

/-- The interior Lipschitz constant `max κ κ⁻¹` of the scalar feedback system. -/
noncomputable def nlTermLip : ℝ :=
  max κ κ⁻¹

variable {ν κ g σ₀ h₀}

/-! ### The terminal function -/

/-- **The terminal function is Lipschitz with the constant of `g`**, for all laws `ρ, ρ'`. -/
theorem norm_nlTerm_g_sub_le {K : ℝ≥0} (hg : LipschitzWith K g) (x x' : EuclideanSpace ℝ (Fin 1))
    (ρ ρ' : P2 (EuclideanSpace ℝ (Fin 1))) :
    ‖(nlTermCoeffs ν κ g σ₀ h₀).g x ρ - (nlTermCoeffs ν κ g σ₀ h₀).g x' ρ'‖ ≤ K * ‖x - x'‖ := by
  have h := hg.dist_le_mul (x 0) (x' 0)
  simpa [nlTermCoeffs, EuclideanSpace.norm_eq, Real.dist_eq, Real.sqrt_sq_eq_abs] using h

/-- The terminal function is continuous on `ℝ × P₂(ℝ)`. -/
theorem continuous_nlTerm_g (hg : Continuous g) :
    Continuous fun p : EuclideanSpace ℝ (Fin 1) × P2W (EuclideanSpace ℝ (Fin 1)) =>
      (nlTermCoeffs ν κ g σ₀ h₀).g p.1 p.2.toP2 := by
  simp only [nlTermCoeffs]
  fun_prop

/-- **Assumption 2.3, terminal, pointwise**, with the Lipschitz constant of `g`. -/
theorem lipschitzTerminalP2_nlTerm {K : ℝ≥0} (hg : LipschitzWith K g) :
    LipschitzTerminalP2 (K : ℝ) (nlTermCoeffs ν κ g σ₀ h₀).g := by
  intro x x' ρ ρ'
  refine (norm_nlTerm_g_sub_le hg x x' ρ ρ').trans ?_
  have := mul_nonneg K.coe_nonneg (w2P_nonneg ρ ρ')
  rw [mul_add]
  linarith

/-- **The terminal pairing is nonnegative** when `g` is nondecreasing. -/
theorem inner_nlTerm_g_sub_nonneg (hg : Monotone g) (x x' : EuclideanSpace ℝ (Fin 1))
    (ρ ρ' : P2 (EuclideanSpace ℝ (Fin 1))) :
    0 ≤ inner ℝ ((nlTermCoeffs ν κ g σ₀ h₀).g x ρ - (nlTermCoeffs ν κ g σ₀ h₀).g x' ρ')
      (x - x') := by
  have h : 0 ≤ (x 0 - x' 0) * (g (x 0) - g (x' 0)) := by
    rcases le_total (x 0) (x' 0) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hg h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hg h))
  simpa [nlTermCoeffs, PiLp.inner_apply] using h

/-! ### The interior coefficients -/

/-- The system is time-independent. -/
theorem timeIndependent_nlTerm (T : ℝ) : TimeIndependent T (nlTermCoeffs ν κ g σ₀ h₀) :=
  fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

/-- The interior Lipschitz constant is nonnegative. -/
theorem nlTermLip_nonneg (hκ : 0 < κ) : 0 ≤ nlTermLip κ :=
  hκ.le.trans (le_max_left _ _)

/-- An affine map of slope `−κ` has increments `−κ (v − w)`. -/
private theorem sub_smul_sub_sub_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a v w : V) : a - κ • v - (a - κ • w) = -(κ • (v - w)) := by
  module

/-- **Assumption 2.3, interior, pointwise**, with the constant `max κ κ⁻¹`: the differences are
`δb = −κ δY`, `δσ = −κ δZ`, `δh = −κ δU` and `δf = κ⁻¹ δX`. -/
theorem lipschitzCoefficients_nlTerm (hκ : 0 < κ) :
    LipschitzCoefficients (nlTermLip κ)
      (w2H (HX := EuclideanSpace ℝ (Fin 1)) (HY := EuclideanSpace ℝ (Fin 1))
        (HZY := EuclideanSpace ℝ (Fin 1 × Fin d)) (HUY := Lp (EuclideanSpace ℝ (Fin 1)) 2 ν))
      (nlTermCoeffs ν κ g σ₀ h₀).b (nlTermCoeffs ν κ g σ₀ h₀).σ
      (nlTermCoeffs ν κ g σ₀ h₀).h (nlTermCoeffs ν κ g σ₀ h₀).f := by
  intro t θ θ' μ μ'
  have eb : -(κ • θ.2.1) - -(κ • θ'.2.1) = -(κ • (θ.2.1 - θ'.2.1)) := by module
  simp only [nlTermCoeffs, eb, sub_smul_sub_sub_smul, norm_neg, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hκ.le, Real.norm_of_nonneg (inv_pos.mpr hκ).le]
  have h1 := mul_le_mul_of_nonneg_right (le_max_left κ κ⁻¹) (norm_nonneg (θ.2.1 - θ'.2.1))
  have h2 := mul_le_mul_of_nonneg_right (le_max_left κ κ⁻¹) (norm_nonneg (θ.2.2.1 - θ'.2.2.1))
  have h3 := mul_le_mul_of_nonneg_right (le_max_left κ κ⁻¹) (norm_nonneg (θ.2.2.2 - θ'.2.2.2))
  have h4 := mul_le_mul_of_nonneg_right (le_max_right κ κ⁻¹) (norm_nonneg (θ.1 - θ'.1))
  have h5 := mul_nonneg (nlTermLip_nonneg hκ) (w2H_nonneg μ μ')
  unfold tupleNorm nlTermLip at *
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [mul_add, mul_add, mul_add, mul_add]
  linarith

/-- **The interior pairing at `G = 1`**, pointwise, is `−κ (|δY|² + |δZ|² + ‖δU‖²) − κ⁻¹ |δX|²`,
the dissipation with `β₁ = κ` and `β₂ = κ⁻¹`. -/
theorem interiorPairing_nlTerm (t : ℝ) (θ θ' : TupleH ν 1 1 d) (μ μ' : P2 (TupleH ν 1 1 d)) :
    interiorPairing (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν)
        (diagDiff (nlTermCoeffs ν κ g σ₀ h₀) t θ θ' μ μ')
      = dissipation (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν) κ κ⁻¹
        (diagDiff (nlTermCoeffs ν κ g σ₀ h₀) t θ θ' μ μ') := by
  have eb : -(κ • θ.2.1) - -(κ • θ'.2.1) = -(κ • (θ.2.1 - θ'.2.1)) := by module
  simp only [interiorPairing, dissipation, diagDiff, nlTermCoeffs, GX_one, GZ_one, GU_one,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id, sub_smul_sub_sub_smul, eb,
    ← smul_sub,
    inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- **The constants are admissible**: at `n = m = 1` the pattern `(0, κ, κ⁻¹)` meets the conditions
of Assumption 2.5. -/
theorem constants_nlTerm (hκ : 0 < κ) : Constants 1 1 0 κ κ⁻¹ :=
  Constants.square le_rfl hκ.le (inv_pos.mpr hκ).le (by rwa [zero_add])
    (add_pos hκ (inv_pos.mpr hκ))

/-! ### The assumptions along the diagonal -/

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- **Assumption 2.3, terminal, along the diagonal**, with any constant `L ≥ K`. -/
theorem terminalLipschitz_nlTerm {K : ℝ≥0} (hg : LipschitzWith K g) {L : ℝ} (hL : (K : ℝ) ≤ L) :
    TerminalLipschitz ℱ P T L (nlTermCoeffs ν κ g σ₀ h₀).g :=
  terminalLipschitz_of_lipschitzTerminalP2 fun x x' ρ ρ' =>
    (lipschitzTerminalP2_nlTerm hg x x' ρ ρ').trans
      (mul_le_mul_of_nonneg_right hL (add_nonneg (norm_nonneg _) (w2P_nonneg _ _)))

/-- **Assumption 2.5, terminal, with `G = 1` and `α = 0`**: `0 ≤ 𝔼⟨δg_T, δX_T⟩`. -/
theorem terminalMonotone_nlTerm (hg : Monotone g) :
    TerminalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (nlTermCoeffs ν κ g σ₀ h₀).g := by
  intro ξ ξ' _ _ _ _
  simp only [GX_one, ContinuousLinearMap.id_apply, zero_mul]
  exact integral_nonneg fun ω => inner_nlTerm_g_sub_nonneg hg _ _ _ _

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **Assumption 2.2, origin values**: they are independent of the time. -/
theorem coeffOrigin_nlTerm (T : ℝ) : CoeffOrigin T (nlTermCoeffs ν κ g σ₀ h₀) :=
  originIntegrable_const T _ _ _ _

/-- **Assumption 2.3, interior, along the diagonal**, with any constant `L ≥ max κ κ⁻¹`. -/
theorem diagonalLipschitzH_nlTerm (hκ : 0 < κ) {L : ℝ} (hL : nlTermLip κ ≤ L) :
    DiagonalLipschitzH ℱ P T L (nlTermCoeffs ν κ g σ₀ h₀) :=
  Eventually.of_forall fun t Θ Θ' _ _ _ _ => Eventually.of_forall fun ω =>
    (lipschitzCoefficients_nlTerm hκ t (Θ ω) (Θ' ω) _ _).trans
      (mul_le_mul_of_nonneg_right hL (add_nonneg (by unfold tupleNorm; positivity)
        (w2H_nonneg _ _)))

/-- **The joint Borel measurability of §2.2**: the interior coefficients are continuous. -/
theorem coeffBorelW2_nlTerm (T : ℝ) : CoeffBorelW2 T (nlTermCoeffs ν κ g σ₀ h₀) := by
  set S := Set.Icc (0 : ℝ) T × TupleH ν 1 1 d × TupleP2WH ν 1 1 d
  have hθ : Continuous fun p : S => p.2.1 := continuous_fst.comp continuous_snd
  exact
    { b_meas := (hθ.snd.fst.const_smul κ).neg.borel_measurable
      σ_meas := (continuous_const.sub (hθ.snd.snd.fst.const_smul κ)).borel_measurable
      h_meas := (continuous_const.sub (hθ.snd.snd.snd.const_smul κ)).borel_measurable
      f_meas := (hθ.fst.const_smul κ⁻¹).borel_measurable }

/-- **Assumption 2.5, interior, with `G = 1`, `β₁ = κ` and `β₂ = κ⁻¹`**, with equality. -/
theorem diagonalMonotone_nlTerm :
    DiagonalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) κ κ⁻¹ (nlTermCoeffs ν κ g σ₀ h₀) :=
  Eventually.of_forall fun t Θ Θ' _ _ _ _ => le_of_eq (integral_congr_ae
    (Eventually.of_forall fun ω => by simp only [interiorPairing_nlTerm]))

namespace Spec
open MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged
  LevyStochCalc.Driver

/-- **The assumptions of the well-posedness theorem hold for the scalar feedback system**, for
`κ > 0`, a nondecreasing `g` with Lipschitz constant `K` and an initial datum `ξ₀ ∈ L²(ℱ₀)`: the
joint Borel measurability of §2.2, Assumption 2.2, Assumption 2.3 with `max (max κ κ⁻¹) K`, and
Assumption 2.5 with `G = 1`, `α = 0`, `β₁ = κ` and `β₂ = κ⁻¹`. -/
theorem nlTerm_assumptions (hκ : 0 < κ) {K : ℝ≥0} (hgL : LipschitzWith K g) (hgm : Monotone g)
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)} (hξm : StronglyMeasurable[ℱ 0] ξ₀) (hξ : MemLp ξ₀ 2 P) :
    JointBorel T (nlTermCoeffs ν κ g σ₀ h₀)
      ∧ Assumption22 ℱ P T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀
      ∧ Assumption23 ℱ P T (max (nlTermLip κ) K) (nlTermCoeffs ν κ g σ₀ h₀)
      ∧ Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 κ κ⁻¹
          (nlTermCoeffs ν κ g σ₀ h₀) := by
  have hJ : JointBorel T (nlTermCoeffs ν κ g σ₀ h₀) := jointBorel_iff.mpr
    ⟨coeffBorelW2_nlTerm T, (continuous_nlTerm_g hgL.continuous).borel_measurable⟩
  have h23 : Assumption23 ℱ P T (max (nlTermLip κ) K) (nlTermCoeffs ν κ g σ₀ h₀) :=
    assumption23_iff.mpr ⟨(nlTermLip_nonneg hκ).trans (le_max_left _ _),
      diagonalLipschitzH_nlTerm hκ (le_max_left _ _),
      terminalLipschitz_nlTerm hgL (le_max_right _ _)⟩
  exact ⟨hJ, ⟨hξm, hξ, originValues_iff_coeffOrigin.mpr (coeffOrigin_nlTerm T)⟩, h23,
    Assumption25.of_monotone hJ h23 (constants_nlTerm hκ) diagonalMonotone_nlTerm
      (terminalMonotone_nlTerm hgm)⟩

end Spec

section Existence

open MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged

universe u v w

/-- **Existence and uniqueness for the scalar feedback system.** Over `enlJoint 𝒢₀ D h𝒢₀`, with
`d ≥ 1`, `T > 0`, `κ > 0`, a nondecreasing Lipschitz `g` and an initial datum `ξ₀ ∈ L²(ℱ₀)`, the
system has a solution in the class `𝒮`, and any two solutions in `𝒮` coincide. -/
theorem Spec.exists_solutionSEnl_unique_nlTerm {Ω : Type u} {𝒢₀ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hd : 0 < d) {T : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {K : ℝ≥0} (hgL : LipschitzWith K g) (hgm : Monotone g) {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)}
    (hξm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀) (hξ : MemLp ξ₀ 2 P) :
    (∃ (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin d → ℝ)
      (U : Fin 1 → ℝ → Ω → E → ℝ) (γ : Fin 1 → ℝ → Ω → E → ℝ),
      SolutionSEnl D h𝒢₀ hind₀ T (nlTermCoeffs ν κ g σ₀ h₀) (fun i ω => ξ₀ ω i) X Y Z U γ)
    ∧ ∀ (X₁ X₂ : Fin 1 → ℝ → Ω → ℝ) (Y₁ Y₂ : Fin 1 → ℝ → Ω → ℝ)
      (Z₁ Z₂ : Fin 1 → ℝ → Ω → Fin d → ℝ) (U₁ U₂ : Fin 1 → ℝ → Ω → E → ℝ)
      (γ₁ γ₂ : Fin 1 → ℝ → Ω → E → ℝ),
      SolutionSEnl D h𝒢₀ hind₀ T (nlTermCoeffs ν κ g σ₀ h₀) (fun i ω => ξ₀ ω i) X₁ Y₁ Z₁ U₁ γ₁ →
      SolutionSEnl D h𝒢₀ hind₀ T (nlTermCoeffs ν κ g σ₀ h₀) (fun i ω => ξ₀ ω i) X₂ Y₂ Z₂ U₂ γ₂ →
      (∀ i, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, X₁ i t ω = X₂ i t ω)
        ∧ (∀ k, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, Y₁ k t ω = Y₂ k t ω)
        ∧ (∀ k j, LevyStochCalc.Brownian.Ito.energy P T
            (fun ω s => Z₁ k s ω j - Z₂ k s ω j) = 0)
        ∧ (∀ k, LevyStochCalc.Poisson.Compensated.markedEnergy P ν T
            (fun ω s e => U₁ k s ω e - U₂ k s ω e) = 0) := by
  obtain ⟨hJ, h22, h23, h25⟩ := Spec.nlTerm_assumptions (T := T) (σ₀ := σ₀) (h₀ := h₀)
    (ℱ := enlJoint 𝒢₀ D h𝒢₀) (P := P) hκ hgL hgm hξm hξ
  exact Spec.exists_solutionSEnl_unique_of_assumptions D h𝒢₀ hind₀ hd hT hJ h22 h23
    (by rw [Matrix.rank_one, Fintype.card_fin, min_self]) h25

end Existence

end APosteriori
