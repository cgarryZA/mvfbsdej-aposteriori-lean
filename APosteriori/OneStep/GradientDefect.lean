/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.EnergyIncrement
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The gradient defect along the maximiser of a template

Let `w` be the next field of a good field `v`, `U` the state after one step from `x`, `T` an affine
template and `ξ = R_{∇w(x)} l_T(x)`. For the solutions at `x + η ξ` and `x`,

`∇v(U) ξ − ∇w(x) ξ = [∇v(U) ξ − (v(U + η ξ) − v(U)) / η] + (v(U + η ξ) − v(U')) / η`
`  + (δV − δy) / η + (δy − δw) / η + [δw / η − ∇w(x) ξ]`.

The brackets tend to `0`, and the other terms are bounded in mean square by the energy of the
difference and `τ |ξ|²`. So the increment of the energy form bounds the gradient defect:

`E|∇v(U) ξ − ∇w(x) ξ|² ≤ C (E V[v](U; T) − V[w](x; T)) + C τ ‖T‖² (1 + |x|²)`.

## Main definitions

* `StepConst.CD`, `StepConst.CD'` — the constants of the bound.

## Main statements

* `StepConst.IsStep.integral_quotient_defect_le` — the bound at a fixed scale.
* `StepConst.IsStep.gradient_defect_template_le` — the bound along the maximiser of a template.
-/

namespace APosteriori.OneStep

open MeasureTheory Filter Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {X Y A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {P : Measure Ω} {G : X →L[ℝ] Y} {v : X → Y} {τ Λ L T₀ β γ a : ℝ}

omit [InnerProductSpace ℝ Y] in
theorem norm_add_five_sq_le (a₁ a₂ a₃ a₄ a₅ : Y) :
    ‖a₁ + a₂ + a₃ + a₄ + a₅‖ ^ 2
      ≤ 5 * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₃‖ ^ 2 + ‖a₄‖ ^ 2 + ‖a₅‖ ^ 2) := by
  have h : ‖a₁ + a₂ + a₃ + a₄ + a₅‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ :=
    (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
      (add_le_add_left (norm_add₃_le) _)) _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (‖a₁‖ - ‖a₂‖), sq_nonneg (‖a₁‖ - ‖a₃‖), sq_nonneg (‖a₁‖ - ‖a₄‖),
    sq_nonneg (‖a₁‖ - ‖a₅‖), sq_nonneg (‖a₂‖ - ‖a₃‖), sq_nonneg (‖a₂‖ - ‖a₄‖),
    sq_nonneg (‖a₂‖ - ‖a₅‖), sq_nonneg (‖a₃‖ - ‖a₄‖), sq_nonneg (‖a₃‖ - ‖a₅‖),
    sq_nonneg (‖a₄‖ - ‖a₅‖)]

/-- `‖f‖² = E|f|²` in `L²`. -/
theorem integrable_norm_sq_lp (f : Lp X 2 P) :
    Integrable (fun ω => ‖f ω‖ ^ 2) P ∧ ∫ ω, ‖f ω‖ ^ 2 ∂P = ‖f‖ ^ 2 := by
  refine ⟨(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f), ?_⟩
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

namespace StepConst

variable (S : StepConst Λ L T₀ β γ a)

/-- The factor of the energy in the bound of the gradient defect. -/
noncomputable def CD (G : X →L[ℝ] Y) : ℝ :=
  5 * (1 + 2 * Λ * (S.Cv G ^ 2 + 1)) * (8 / S.ε)

/-- The factor of `τ ‖T‖² (1 + |x|²)` in the bound of the gradient defect. -/
noncomputable def CD' (G : X →L[ℝ] Y) : ℝ :=
  5 * ((S.Cv G ^ 2 + 1) * Λ * S.varConst G) * (2 / S.cQ ^ 2)

variable {S}

theorem CD_pos (hΛ : 0 ≤ Λ) : 0 < S.CD G := by
  have := S.ε_pos; unfold CD; positivity

theorem CD'_nonneg (hΛ : 0 ≤ Λ) : 0 ≤ S.CD' G := by
  have := S.varConst_nonneg (G := G); unfold CD'; positivity

variable [FiniteDimensional ℝ X] [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ Y]
  [IsProbabilityMeasure P] {N : CellNoise P G A B τ} {c : PtCoeffs X Y A B} {y : X → Y}
  {k : X → B}

omit [FiniteDimensional ℝ X] [CompleteSpace X] [IsProbabilityMeasure P] in
/-- The directional derivative of a field along a random point is measurable. -/
theorem aestronglyMeasurable_fderiv_apply (v : X → Y) (U : Lp X 2 P) (ξ : X) :
    AEStronglyMeasurable (fun ω => fderiv ℝ v (U ω) ξ) P := by
  borelize X
  borelize Y
  haveI := FiniteDimensional.proper_real Y
  exact ((measurable_fderiv_apply_const ℝ v ξ).comp
    (Lp.stronglyMeasurable U).measurable).aestronglyMeasurable

omit [FiniteDimensional ℝ X] [CompleteSpace X] in
/-- The square of `∇v(U) ξ − r` is integrable for a good field. -/
theorem IsGood.integrable_fderiv_sub_sq (hv : S.IsGood G v) (U : Lp X 2 P) (ξ : X) (r : Y) :
    Integrable (fun ω => ‖fderiv ℝ v (U ω) ξ - r‖ ^ 2) P := by
  refine Integrable.of_bound (((aestronglyMeasurable_fderiv_apply v U ξ).sub
    aestronglyMeasurable_const).norm.pow 2) ((S.Cv G * ‖ξ‖ + ‖r‖) ^ 2) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((_root_.norm_sub_le _ _).trans ?_) 2
  gcongr
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hv.norm_fderiv_le _)

omit [FiniteDimensional ℝ X] [CompleteSpace X] in
/-- The difference quotients of a good field along a random point converge in mean square. -/
theorem IsGood.tendsto_integral_quotient (hv : S.IsGood G v) {U : Lp X 2 P}
    (hd : ∀ᵐ ω ∂P, DifferentiableAt ℝ v (U ω)) (ξ : X) {η : ℕ → ℝ} (hη0 : ∀ j, 0 < η j)
    (hη : Tendsto η atTop (𝓝 0)) :
    let f := fun j ω => ‖fderiv ℝ v (U ω) ξ - (η j)⁻¹ • (v (U ω + η j • ξ) - v (U ω))‖ ^ 2
    (∀ j, Integrable (f j) P) ∧ Tendsto (fun j => ∫ ω, f j ω ∂P) atTop (𝓝 0) := by
  intro f
  have hvc := hv.lipschitzWith.continuous
  have hU := Lp.aestronglyMeasurable U
  have hCv := S.Cv_nonneg G
  have hm : ∀ j, AEStronglyMeasurable (f j) P := fun j =>
    ((aestronglyMeasurable_fderiv_apply v U ξ).sub
      (((hvc.comp_aestronglyMeasurable (hU.add aestronglyMeasurable_const)).sub
        (hvc.comp_aestronglyMeasurable hU)).const_smul _)).norm.pow 2
  have hb : ∀ j, ∀ᵐ ω ∂P, ‖f j ω‖ ≤ (2 * (S.Cv G * ‖ξ‖)) ^ 2 := fun j =>
    ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((_root_.norm_sub_le _ _).trans ?_) 2
      have h1 : ‖fderiv ℝ v (U ω) ξ‖ ≤ S.Cv G * ‖ξ‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hv.norm_fderiv_le _)
      have h2 : ‖(η j)⁻¹ • (v (U ω + η j • ξ) - v (U ω))‖ ≤ S.Cv G * ‖ξ‖ := by
        have h3 := hv.norm_sub_le (U ω + η j • ξ) (U ω)
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hη0 j).le] at h3
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hη0 j).le), inv_mul_le_iff₀ (hη0 j)]
        linarith
      linarith
  have hbi : Integrable (fun _ : Ω => (2 * (S.Cv G * ‖ξ‖)) ^ 2) P := integrable_const _
  refine ⟨fun j => hbi.mono' (hm j) (hb j), ?_⟩
  have h := tendsto_integral_of_dominated_convergence (μ := P) (f := fun _ => (0 : ℝ)) _ hm hbi hb
    (by
      filter_upwards [hd] with ω h
      have h1 := (h.hasFDerivAt.hasLineDerivAt ξ).tendsto_slope_zero
      have h2 : Tendsto η atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hη, Eventually.of_forall fun j => (hη0 j).ne'⟩
      have h3 := ((h1.comp h2).const_sub (fderiv ℝ v (U ω) ξ)).norm.pow 2
      simpa using h3)
  simpa using h

variable (h : S.IsStep N c v y k) {x : X}
include h

omit [FiniteDimensional ℝ X] in
/-- **The gradient defect at a fixed scale**, for the solutions at `x + η ξ` and `x`. -/
theorem IsStep.integral_quotient_defect_le {η : ℝ} (hη : 0 < η) (ξ : X) (r : Y)
    (hi : Integrable (fun ω => ‖fderiv ℝ v (state N c y k x ω) ξ
      - η⁻¹ • (v (state N c y k x ω + η • ξ) - v (state N c y k x ω))‖ ^ 2) P) :
    ∫ ω, ‖fderiv ℝ v (state N c y k x ω) ξ - r‖ ^ 2 ∂P
      ≤ 5 * (∫ ω, ‖fderiv ℝ v (state N c y k x ω) ξ
            - η⁻¹ • (v (state N c y k x ω + η • ξ) - v (state N c y k x ω))‖ ^ 2 ∂P
          + ‖η⁻¹ • (nextField c τ y k (x + η • ξ) - nextField c τ y k x) - r‖ ^ 2)
        + 5 * (1 + 2 * Λ * (S.Cv G ^ 2 + 1)) * (h.energy (x + η • ξ) x / η ^ 2)
        + 5 * ((S.Cv G ^ 2 + 1) * Λ * S.varConst G) * (τ * ‖ξ‖ ^ 2) := by
  have hτ := N.τ_pos
  have hΛ := h.Λ_nonneg
  have hCv := S.Cv_nonneg G
  have hη2 : 0 < η ^ 2 := by positivity
  obtain ⟨hτ1, -, -⟩ := S.small hΛ hτ h.le_τ₀
  set w := nextField c τ y k with hw
  set U := state N c y k x with hU
  set x' := x + η • ξ with hx'
  set U' := state N c y k x' with hU'
  set hL := h.good.lipschitzWith
  have ex : x' - x = η • ξ := by rw [hx', add_sub_cancel_left]
  -- the state and the value of the difference
  set E₂ : Lp X 2 P := U' - U - Lp.const 2 P (x' - x) with hE₂
  set E₃ : Lp Y 2 P := fieldLp hL U' - fieldLp hL U - Lp.const 2 P (y x' - y x) with hE₃
  set F := ‖c.b x' (y x') (k x') - c.b x (y x) (k x)‖ ^ 2
    + ‖c.s x' (y x') (k x') - c.s x (y x) (k x)‖ ^ 2
    + ‖c.f x' (y x') (k x') - c.f x (y x) (k x)‖ ^ 2 with hF
  set D := h.energy x' x with hD
  have hF0 : 0 ≤ F := by positivity
  have h2 : ‖E₂‖ ^ 2 ≤ τ * F := by
    refine (N.norm_next_sub_sub_const_sq_le hτ1).trans ?_
    have := sq_nonneg ‖c.f x' (y x') (k x') - c.f x (y x) (k x)‖
    gcongr
    linarith
  have h3 : ‖E₃‖ ^ 2 = D := N.norm_sub_const_sq_eq ((isOneStep_iff_isProj hL).1 (h.sol x'))
    ((isOneStep_iff_isProj hL).1 (h.sol x))
  have h4 : ‖(y x' - y x) - (w x' - w x)‖ ^ 2 ≤ τ * F := by
    have e1 : (y x' - y x) - (w x' - w x)
        = -(τ • (c.f x' (y x') (k x') - c.f x (y x) (k x))) := by
      rw [hw, nextField, nextField, c.value_sub]; abel
    rw [e1, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have e2 : τ ^ 2 ≤ τ := by nlinarith
    have e3 : ‖c.f x' (y x') (k x') - c.f x (y x) (k x)‖ ^ 2 ≤ F := by
      rw [hF]; exact le_add_of_nonneg_left (by positivity)
    exact mul_le_mul e2 e3 (sq_nonneg _) hτ.le
  have h5 : τ * F ≤ Λ * (S.varConst G * (τ * (η ^ 2 * ‖ξ‖ ^ 2)) + 2 * D) := by
    have e1 := S.coeff_sub_sq_le h.lipSq hΛ hτ h.le_τ₀ (h.good_next.norm_sub_le x' x)
    have e2 := N.mul_norm_sub_sq_le_pairEnergy (y := y x) (y' := y x') (k := k x) (k' := k x')
      (fieldLp hL U') (fieldLp hL U)
    change _ ≤ D at e2
    rw [ex, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← hF] at e1
    have e3 := mul_le_mul_of_nonneg_left e1 hτ.le
    have e4 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 2 * Λ)
    unfold varConst
    linarith
  obtain ⟨i2, j2⟩ := integrable_norm_sq_lp E₂
  obtain ⟨i3, j3⟩ := integrable_norm_sq_lp E₃
  set f := fun ω => ‖fderiv ℝ v (U ω) ξ - η⁻¹ • (v (U ω + η • ξ) - v (U ω))‖ ^ 2 with hf
  set q := η⁻¹ • (w x' - w x) - r with hq
  -- the decomposition
  have key : ∀ᵐ ω ∂P, ‖fderiv ℝ v (U ω) ξ - r‖ ^ 2
      ≤ 5 * (f ω + S.Cv G ^ 2 * (η⁻¹ ^ 2 * ‖E₂ ω‖ ^ 2) + η⁻¹ ^ 2 * ‖E₃ ω‖ ^ 2
        + η⁻¹ ^ 2 * (τ * F) + ‖q‖ ^ 2) := by
    filter_upwards [Lp.coeFn_sub (U' - U) (Lp.const 2 P (x' - x)), Lp.coeFn_sub U' U,
      Lp.coeFn_const (p := 2) (μ := P) (x' - x),
      Lp.coeFn_sub (fieldLp hL U' - fieldLp hL U) (Lp.const 2 P (y x' - y x)),
      Lp.coeFn_sub (fieldLp hL U') (fieldLp hL U),
      Lp.coeFn_const (p := 2) (μ := P) (y x' - y x), coeFn_fieldLp hL U', coeFn_fieldLp hL U]
      with ω a1 a2 a3 b1 b2 b3 b4 b5
    have hE2 : E₂ ω = U' ω - U ω - η • ξ := by
      rw [hE₂, a1, Pi.sub_apply, a2, Pi.sub_apply, a3, Function.const_apply, ex]
    have hE3 : E₃ ω = v (U' ω) - v (U ω) - (y x' - y x) := by
      rw [hE₃, b1, Pi.sub_apply, b2, Pi.sub_apply, b3, b4, b5, Function.const_apply]
    have dec : fderiv ℝ v (U ω) ξ - r
        = (fderiv ℝ v (U ω) ξ - η⁻¹ • (v (U ω + η • ξ) - v (U ω)))
          + η⁻¹ • (v (U ω + η • ξ) - v (U' ω)) + η⁻¹ • E₃ ω
          + η⁻¹ • ((y x' - y x) - (w x' - w x)) + q := by
      rw [hE3, hq]; simp only [smul_sub]; abel
    rw [dec]
    refine (norm_add_five_sq_le _ _ _ _ _).trans ?_
    have nsm : ∀ z : Y, ‖η⁻¹ • z‖ ^ 2 = η⁻¹ ^ 2 * ‖z‖ ^ 2 := fun z => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have c2 : ‖v (U ω + η • ξ) - v (U' ω)‖ ^ 2 ≤ S.Cv G ^ 2 * ‖E₂ ω‖ ^ 2 := by
      have e := h.good.norm_sub_le (U ω + η • ξ) (U' ω)
      have e' : ‖U ω + η • ξ - U' ω‖ = ‖E₂ ω‖ := by
        rw [hE2, ← norm_neg]; congr 1; abel
      rw [e'] at e
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) e 2
    rw [nsm, nsm, nsm]
    have c2' := mul_le_mul_of_nonneg_left c2 (sq_nonneg η⁻¹)
    have c4' := mul_le_mul_of_nonneg_left h4 (sq_nonneg η⁻¹)
    simp only [hf]
    linarith
  have ii2 : Integrable (fun ω => S.Cv G ^ 2 * (η⁻¹ ^ 2 * ‖E₂ ω‖ ^ 2)) P :=
    (i2.const_mul _).const_mul _
  have ii3 : Integrable (fun ω => η⁻¹ ^ 2 * ‖E₃ ω‖ ^ 2) P := i3.const_mul _
  have ic : ∀ t : ℝ, Integrable (fun _ : Ω => t) P := fun t => integrable_const t
  have s1 := hi.add ii2
  have s2 := s1.add ii3
  have s3 := s2.add (ic (η⁻¹ ^ 2 * (τ * F)))
  have s4 := s3.add (ic (‖q‖ ^ 2))
  have hint := integral_mono_ae (h.good.integrable_fderiv_sub_sq U ξ r) (s4.const_mul 5) key
  refine hint.trans ?_
  have e1 : ∫ ω, 5 * (f ω + S.Cv G ^ 2 * (η⁻¹ ^ 2 * ‖E₂ ω‖ ^ 2) + η⁻¹ ^ 2 * ‖E₃ ω‖ ^ 2
        + η⁻¹ ^ 2 * (τ * F) + ‖q‖ ^ 2) ∂P
      = 5 * (∫ ω, f ω ∂P + S.Cv G ^ 2 * (η⁻¹ ^ 2 * ‖E₂‖ ^ 2) + η⁻¹ ^ 2 * ‖E₃‖ ^ 2
        + η⁻¹ ^ 2 * (τ * F) + ‖q‖ ^ 2) := by
    rw [integral_const_mul]
    congr 1
    have t4 := integral_add s3 (ic (‖q‖ ^ 2))
    have t3 := integral_add s2 (ic (η⁻¹ ^ 2 * (τ * F)))
    have t2 := integral_add s1 ii3
    have t1 := integral_add hi ii2
    simp only [Pi.add_apply, integral_const, probReal_univ, one_smul, integral_const_mul]
      at t1 t2 t3 t4
    rw [j2] at t1
    rw [j3] at t2
    linarith
  change ∫ ω, 5 * (f ω + S.Cv G ^ 2 * (η⁻¹ ^ 2 * ‖E₂ ω‖ ^ 2) + η⁻¹ ^ 2 * ‖E₃ ω‖ ^ 2
        + η⁻¹ ^ 2 * (τ * F) + ‖q‖ ^ 2) ∂P ≤ _
  rw [e1, h3]
  have k2 := mul_le_mul_of_nonneg_left (h2.trans h5)
    (by positivity : 0 ≤ S.Cv G ^ 2 * η⁻¹ ^ 2)
  have k4 := mul_le_mul_of_nonneg_left h5 (sq_nonneg η⁻¹)
  have hinv : η⁻¹ ^ 2 * η ^ 2 = 1 := by field_simp
  have e2 : η⁻¹ ^ 2 * (Λ * (S.varConst G * (τ * (η ^ 2 * ‖ξ‖ ^ 2)) + 2 * D))
      = Λ * (S.varConst G * (τ * ‖ξ‖ ^ 2)) + 2 * Λ * (D / η ^ 2) := by
    field_simp
  have e3 : η⁻¹ ^ 2 * D = D / η ^ 2 := by field_simp
  have e4 : S.Cv G ^ 2 * η⁻¹ ^ 2 * (Λ * (S.varConst G * (τ * (η ^ 2 * ‖ξ‖ ^ 2)) + 2 * D))
      = S.Cv G ^ 2 * (Λ * (S.varConst G * (τ * ‖ξ‖ ^ 2)) + 2 * Λ * (D / η ^ 2)) := by
    rw [← e2]; ring
  rw [e2] at k4
  rw [e4] at k2
  rw [e3]
  linarith

variable (hd : ∀ᵐ ω ∂P, DifferentiableAt ℝ v (state N c y k x ω))
  (hx : DifferentiableAt ℝ (nextField c τ y k) x) {Cg : ℝ} (hCg : 0 ≤ Cg)
  (hg : ‖c.b x (y x) (k x)‖ ^ 2 + ‖c.s x (y x) (k x)‖ ^ 2 ≤ Cg * (1 + ‖x‖ ^ 2))
include hd hx hCg hg

/-- **The gradient defect along the maximiser of a template**: for `ξ = R_{∇w(x)} l_T(x)`,
`E|∇v(U) ξ − ∇w(x) ξ|² ≤ C_D (E V[v](U; T) − V[w](x; T) + C_V τ ‖T‖² (1 + |x|²))
  + C_D' τ ‖T‖² (1 + |x|²)`. -/
theorem IsStep.gradient_defect_template_le (T : X × (X →L[ℝ] X)) :
    let ξ := Ring.inverse (energyOp G S.ε S.θ (fderiv ℝ (nextField c τ y k) x)) (affineEval T x)
    ∫ ω, ‖fderiv ℝ v (state N c y k x ω) ξ - fderiv ℝ (nextField c τ y k) x ξ‖ ^ 2 ∂P
      ≤ S.CD G * (∫ ω, S.templateVal G v T (state N c y k x ω) ∂P
            - S.templateVal G (nextField c τ y k) T x
            + S.CV G Cg * τ * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2))
        + S.CD' G * τ * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
  intro ξ
  have hΛ := h.Λ_nonneg
  have hc := S.cQ_pos
  have hε := S.ε_pos
  have hτ := N.τ_pos
  set w := nextField c τ y k with hw
  have hco := h.good_next.energyCoer_fderiv hx.hasFDerivAt
  set η : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hηdef
  have hη0 : ∀ j, 0 < η j := fun j => by positivity
  have hη : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hi, ht⟩ := h.good.tendsto_integral_quotient hd ξ hη0 hη
  have ht' : Tendsto (fun j => ‖(η j)⁻¹ • (w (x + η j • ξ) - w x) - fderiv ℝ w x ξ‖ ^ 2)
      atTop (𝓝 0) := by
    have h1 := (hx.hasFDerivAt.hasLineDerivAt ξ).tendsto_slope_zero
    have h2 : Tendsto η atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hη, Eventually.of_forall fun j => (hη0 j).ne'⟩
    have h3 := ((h1.comp h2).sub_const (fderiv ℝ w x ξ)).norm.pow 2
    simpa using h3
  have hsum := (ht.add ht').const_mul 5
  rw [add_zero, mul_zero] at hsum
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hCD := S.CD_pos (G := G) hΛ
  have h1 := h.eventually_energy_le hd hx hCg hg T hη0 hη (δ := δ / (2 * S.CD G)) (by positivity)
  obtain ⟨j, hj1, hj2⟩ := (h1.and (hsum.eventually (gt_mem_nhds (half_pos hδ)))).exists
  have h2 := h.integral_quotient_defect_le (hη0 j) ξ (fderiv ℝ w x ξ) (hi j)
  refine h2.trans ?_
  -- the energy
  have h3 : 5 * (1 + 2 * Λ * (S.Cv G ^ 2 + 1)) * (h.energy (x + η j • ξ) x / η j ^ 2)
      ≤ S.CD G * (∫ ω, S.templateVal G v T (state N c y k x ω) ∂P
            - S.templateVal G w T x + S.CV G Cg * τ * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2)) + δ / 2 := by
    have e1 : 5 * (1 + 2 * Λ * (S.Cv G ^ 2 + 1)) * (h.energy (x + η j • ξ) x / η j ^ 2)
        = S.CD G * (S.ε / 8 * (h.energy (x + η j • ξ) x / η j ^ 2)) := by
      unfold CD; field_simp
    have e2 : S.CD G * (δ / (2 * S.CD G)) = δ / 2 := by field_simp
    have e3 := mul_le_mul_of_nonneg_left hj1 hCD.le
    rw [mul_add, mul_add, e2] at e3
    rw [e1]
    linarith
  have h4 : 5 * ((S.Cv G ^ 2 + 1) * Λ * S.varConst G) * (τ * ‖ξ‖ ^ 2)
      ≤ S.CD' G * τ * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
    have e1 : ‖ξ‖ ^ 2 ≤ 2 / S.cQ ^ 2 * (‖T‖ ^ 2 * (1 + ‖x‖ ^ 2)) := by
      have e2 := pow_le_pow_left₀ (norm_nonneg _) (hco.norm_inverse_le hc (affineEval T x)) 2
      rw [div_pow] at e2
      refine e2.trans ((div_le_div_of_nonneg_right (norm_affineEval_sq_le T x)
        (sq_nonneg _)).trans (le_of_eq (by ring)))
    have hvc := S.varConst_nonneg (G := G)
    calc _ ≤ 5 * ((S.Cv G ^ 2 + 1) * Λ * S.varConst G)
          * (τ * (2 / S.cQ ^ 2 * (‖T‖ ^ 2 * (1 + ‖x‖ ^ 2)))) := by gcongr
      _ = _ := by unfold CD'; ring
  linarith

end StepConst

end APosteriori.OneStep
