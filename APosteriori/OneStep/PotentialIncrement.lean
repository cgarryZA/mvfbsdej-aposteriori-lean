/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.GradientDefect

/-!
# The gradient defect is bounded by the increment of the potential

For a good field `v` let `𝔣[v](x) = (1 + |x|²) tr R_{∇v(x)}`, which lies between `0` and
`(dim X / c_Q) (1 + |x|²)`. For one step of the recursion, with `w` the next field and `U` the state
after one step from `x`, and every vector `ξ`,

`E|∇v(U) ξ − ∇w(x) ξ|² ≤ C |ξ|² / (1 + |x|²) (E 𝔣[v](U) − 𝔣[w](x) + C' τ (1 + |x|²))`,

and the last factor is nonnegative. The values `V[·](x; T)` of the energy form are quadratic in the
template `T`, their sum over the unit templates is `𝔣`, and their increment is nonnegative up to
`C τ ‖T‖² (1 + |x|²)`; so the increment at any `T` is bounded by that of `𝔣`. The template of rank
one with value `S_{∇w(x)} ξ` at `x` has the maximiser `ξ`.

The constants depend only on `Λ`, the constants `S`, `‖G‖`, `dim X` and the growth constant `C_g`
of the coefficients along the solutions.

## Main definitions

* `StepConst.CG`, `StepConst.CP` — the constants `C` and `C'`.

## Main statements

* `StepConst.IsStep.potential_le_integral` — the increment of the potential is at least
  `−C' τ (1 + |x|²)`.
* `StepConst.IsStep.templateVal_increment_le` — the increment at a combination of unit templates.
* `StepConst.IsStep.gradient_defect_le`, `StepConst.IsStep.sum_gradient_defect_le` — the bound of
  the gradient defect for one vector and for a finite family.
-/

namespace APosteriori.OneStep

open MeasureTheory Filter Topology Module

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {X Y A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {P : Measure Ω} {G : X →L[ℝ] Y} {v : X → Y} {τ Λ L T₀ β γ a : ℝ}

namespace StepConst

variable (S : StepConst Λ L T₀ β γ a)

/-- The bound `θ + ‖G‖ C_v + ε C_v²` of the operators `S_{∇v(x)}`. -/
noncomputable def CS (G : X →L[ℝ] Y) : ℝ := S.θ + ‖G‖ * S.Cv G + S.ε * S.Cv G ^ 2

/-- The number of unit templates. -/
noncomputable def numT (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : ℝ :=
  Fintype.card (TemplateIdx X)

/-- The factor of the bound of the gradient defect. -/
noncomputable def CG (G : X →L[ℝ] Y) : ℝ := S.CS G ^ 2 * S.CD G

/-- The constant of the increment of the potential, for coefficients with
`|b|² + ‖s‖² ≤ C_g (1 + |x|²)` along the solutions. -/
noncomputable def CP (G : X →L[ℝ] Y) (Cg : ℝ) : ℝ :=
  numT X * (3 * S.CV G Cg + S.CD' G / S.CD G)

variable {S}

theorem CS_nonneg : 0 ≤ S.CS G := by
  have := S.θ_nonneg; have := S.Cv_nonneg G; have := S.ε_pos; unfold CS; positivity

theorem numT_nonneg : 0 ≤ numT X := Nat.cast_nonneg _

theorem CG_nonneg (hΛ : 0 ≤ Λ) : 0 ≤ S.CG G :=
  mul_nonneg (sq_nonneg _) (S.CD_pos hΛ).le

theorem CP_nonneg (hΛ : 0 ≤ Λ) {Cg : ℝ} (hCg : 0 ≤ Cg) : 0 ≤ S.CP G Cg :=
  mul_nonneg numT_nonneg (add_nonneg (mul_nonneg (by norm_num) (S.CV_nonneg hΛ hCg))
    (div_nonneg (S.CD'_nonneg hΛ) (S.CD_pos hΛ).le))

variable [FiniteDimensional ℝ X] [CompleteSpace X] [CompleteSpace Y] [IsProbabilityMeasure P]

/-- The potential of a good field along a square-integrable variable is integrable. -/
theorem IsGood.integrable_potential (hv : S.IsGood G v) {U : Lp X 2 P}
    (hd : ∀ᵐ ω ∂P, DifferentiableAt ℝ v (U ω)) :
    Integrable (fun ω => S.potential G v (U ω)) P := by
  borelize X
  have hm := (S.measurable_potential (G := G) (v := v)).comp (Lp.stronglyMeasurable U).measurable
  refine (((integrable_const (1 : ℝ)).add (integrable_norm_sq_lp U).1).const_mul
    (finrank ℝ X / S.cQ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hd] with ω h
  change ‖S.potential G v (U ω)‖ ≤ _
  rw [Real.norm_of_nonneg (S.potential_nonneg hv h)]
  exact S.potential_le hv h

theorem sum_templateVal_unitTemplate (v : X → Y) (x : X) :
    ∑ k, S.templateVal G v (unitTemplate k) x = S.potential G v x :=
  sum_energyVal_unitTemplate _ _

/-- The values of the energy form at `t_{k'} E_k − t_k E_{k'}`, summed. -/
theorem sum_templateVal_sub (v : X → Y) (x : X) (t : TemplateIdx X → ℝ) :
    ∑ k, ∑ k', S.templateVal G v (t k' • unitTemplate k - t k • unitTemplate k') x
      = 2 * (∑ k, t k ^ 2) * S.potential G v x
        - 2 * S.templateVal G v (∑ k, t k • unitTemplate k) x := by
  rw [← sum_templateVal_unitTemplate]
  simp only [templateVal, affineEval_sub, affineEval_smul, affineEval_sum]
  exact sum_energyVal_sub _ t _

variable {N : CellNoise P G A B τ} {c : PtCoeffs X Y A B} {y : X → Y} {k : X → B}
  (h : S.IsStep N c v y k) {x : X}
  (hd : ∀ᵐ ω ∂P, DifferentiableAt ℝ v (state N c y k x ω))
  (hx : DifferentiableAt ℝ (nextField c τ y k) x) {Cg : ℝ} (hCg : 0 ≤ Cg)
  (hg : ‖c.b x (y x) (k x)‖ ^ 2 + ‖c.s x (y x) (k x)‖ ^ 2 ≤ Cg * (1 + ‖x‖ ^ 2))
include h hd hx hCg hg

/-- The increment of the potential is at least `−C τ (1 + |x|²)`. -/
theorem IsStep.potential_le_integral_aux :
    S.potential G (nextField c τ y k) x ≤ ∫ ω, S.potential G v (state N c y k x ω) ∂P
      + numT X * (S.CV G Cg * τ * (1 + ‖x‖ ^ 2)) := by
  have hτ := N.τ_pos
  have hCV := S.CV_nonneg (G := G) h.Λ_nonneg hCg
  have h1 : ∀ k' : TemplateIdx X, S.templateVal G (nextField c τ y k) (unitTemplate k') x
      ≤ ∫ ω, S.templateVal G v (unitTemplate k') (state N c y k x ω) ∂P
        + S.CV G Cg * τ * (1 + ‖x‖ ^ 2) := fun k' => by
    refine (h.templateVal_le hd hx hCg hg (unitTemplate k')).trans ?_
    have h2 : ‖unitTemplate k'‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (norm_unitTemplate_le k')
    have h3 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ S.CV G Cg * τ * (1 + ‖x‖ ^ 2))
    linarith
  have h2 := Finset.sum_le_sum fun k' (_ : k' ∈ Finset.univ) => h1 k'
  rw [sum_templateVal_unitTemplate, Finset.sum_add_distrib,
    ← integral_finsetSum _ fun k' _ => h.good.integrable_templateVal hd (unitTemplate k')] at h2
  simp only [sum_templateVal_unitTemplate] at h2
  simpa [numT] using h2

/-- **The increment at a combination of unit templates** is bounded by that of the potential:
`E V[v](U; T) − V[w](x; T) ≤ (∑ t²) (E 𝔣[v](U) − 𝔣[w](x) + C τ (1 + |x|²))`, `T = ∑ t E`. -/
theorem IsStep.templateVal_increment_le (t : TemplateIdx X → ℝ) :
    ∫ ω, S.templateVal G v (∑ k', t k' • unitTemplate k') (state N c y k x ω) ∂P
        - S.templateVal G (nextField c τ y k) (∑ k', t k' • unitTemplate k') x
      ≤ (∑ k', t k' ^ 2) * (∫ ω, S.potential G v (state N c y k x ω) ∂P
          - S.potential G (nextField c τ y k) x
          + 2 * numT X * (S.CV G Cg * τ * (1 + ‖x‖ ^ 2))) := by
  have hτ := N.τ_pos
  have hCV := S.CV_nonneg (G := G) h.Λ_nonneg hCg
  set w := nextField c τ y k with hw
  set q := S.CV G Cg * τ * (1 + ‖x‖ ^ 2) with hq
  have hq0 : 0 ≤ q := by positivity
  set m := ∑ k', t k' ^ 2 with hm
  have h1 : ∀ k₁ k₂ : TemplateIdx X,
      S.templateVal G w (t k₂ • unitTemplate k₁ - t k₁ • unitTemplate k₂) x
        ≤ ∫ ω, S.templateVal G v (t k₂ • unitTemplate k₁ - t k₁ • unitTemplate k₂)
            (state N c y k x ω) ∂P + 2 * q * (t k₂ ^ 2 + t k₁ ^ 2) := fun k₁ k₂ => by
    refine (h.templateVal_le hd hx hCg hg _).trans ?_
    have e1 : ‖t k₂ • unitTemplate k₁ - t k₁ • unitTemplate (X := X) k₂‖ ≤ |t k₂| + |t k₁| := by
      refine (_root_.norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (norm_unitTemplate_le k₁))
        (mul_le_of_le_one_right (abs_nonneg _) (norm_unitTemplate_le k₂))
    have e2 : ‖t k₂ • unitTemplate k₁ - t k₁ • unitTemplate (X := X) k₂‖ ^ 2
        ≤ 2 * (t k₂ ^ 2 + t k₁ ^ 2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) e1 2).trans ?_
      nlinarith [sq_nonneg (|t k₂| - |t k₁|), sq_abs (t k₂), sq_abs (t k₁)]
    have e3 := mul_le_mul_of_nonneg_left e2 hq0
    linarith
  have h2 := Finset.sum_le_sum fun k₁ (_ : k₁ ∈ Finset.univ) =>
    Finset.sum_le_sum fun k₂ (_ : k₂ ∈ Finset.univ) => h1 k₁ k₂
  rw [sum_templateVal_sub] at h2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have hi : ∀ k₁ k₂ : TemplateIdx X, Integrable (fun ω => S.templateVal G v
      (t k₂ • unitTemplate k₁ - t k₁ • unitTemplate k₂) (state N c y k x ω)) P :=
    fun k₁ k₂ => h.good.integrable_templateVal hd _
  have e4 : ∑ k₁ : TemplateIdx X, ∑ k₂ : TemplateIdx X, ∫ ω, S.templateVal G v
        (t k₂ • unitTemplate k₁ - t k₁ • unitTemplate k₂) (state N c y k x ω) ∂P
      = 2 * m * ∫ ω, S.potential G v (state N c y k x ω) ∂P
        - 2 * ∫ ω, S.templateVal G v (∑ k', t k' • unitTemplate k') (state N c y k x ω) ∂P := by
    rw [Finset.sum_congr rfl fun k₁ _ => (integral_finsetSum _ fun k₂ _ => hi k₁ k₂).symm,
      ← integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun k₂ _ => hi k₁ k₂]
    simp only [sum_templateVal_sub]
    rw [integral_sub ((h.good.integrable_potential hd).const_mul _)
      ((h.good.integrable_templateVal hd _).const_mul _), integral_const_mul, integral_const_mul]
  rw [e4] at h2
  simp only [← hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  rw [← Finset.mul_sum, ← hm] at h2
  change _ ≤ _ + 2 * q * (numT X * m + numT X * m) at h2
  linarith

/-- **The increment of the potential** is at least `−C_P τ (1 + |x|²)`. -/
theorem IsStep.potential_le_integral :
    0 ≤ ∫ ω, S.potential G v (state N c y k x ω) ∂P - S.potential G (nextField c τ y k) x
      + S.CP G Cg * τ * (1 + ‖x‖ ^ 2) := by
  have h1 := h.potential_le_integral_aux hd hx hCg hg
  have hτ := N.τ_pos
  have hCV := S.CV_nonneg (G := G) h.Λ_nonneg hCg
  have h2 := div_nonneg (S.CD'_nonneg (G := G) h.Λ_nonneg) (S.CD_pos (G := G) h.Λ_nonneg).le
  have hn : 0 ≤ numT X := numT_nonneg
  have e : S.CP G Cg * τ * (1 + ‖x‖ ^ 2) = numT X * (S.CV G Cg * τ * (1 + ‖x‖ ^ 2))
      + numT X * (2 * S.CV G Cg + S.CD' G / S.CD G) * τ * (1 + ‖x‖ ^ 2) := by
    unfold CP; ring
  have h3 : 0 ≤ numT X * (2 * S.CV G Cg + S.CD' G / S.CD G) * τ * (1 + ‖x‖ ^ 2) := by positivity
  linarith

variable [FiniteDimensional ℝ Y]

/-- **The gradient defect**: for every vector `ξ`,
`E|∇v(U) ξ − ∇w(x) ξ|²
  ≤ C_G |ξ|² / (1 + |x|²) (E 𝔣[v](U) − 𝔣[w](x) + C_P τ (1 + |x|²))`. -/
theorem IsStep.gradient_defect_le (ξ : X) :
    ∫ ω, ‖fderiv ℝ v (state N c y k x ω) ξ - fderiv ℝ (nextField c τ y k) x ξ‖ ^ 2 ∂P
      ≤ S.CG G * (‖ξ‖ ^ 2 / (1 + ‖x‖ ^ 2))
        * (∫ ω, S.potential G v (state N c y k x ω) ∂P - S.potential G (nextField c τ y k) x
          + S.CP G Cg * τ * (1 + ‖x‖ ^ 2)) := by
  have hΛ := h.Λ_nonneg
  have hτ := N.τ_pos
  have hn : 0 ≤ numT X := numT_nonneg
  have hCV := S.CV_nonneg (G := G) hΛ hCg
  have hCD := S.CD_pos (G := G) hΛ
  have hCD' := S.CD'_nonneg (G := G) hΛ
  have h0 := h.potential_le_integral hd hx hCg hg
  set w := nextField c τ y k with hw
  have hw1 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hco := h.good_next.energyCoer_fderiv hx.hasFDerivAt
  set l := energyOp G S.ε S.θ (fderiv ℝ w x) ξ with hl
  set t := rankOneCoeff l x with ht
  set T := ∑ k', t k' • unitTemplate (X := X) k' with hT
  have h1 := h.gradient_defect_template_le hd hx hCg hg T
  have e1 : affineEval T x = l := affineEval_rankOne l x
  have e2 : Ring.inverse (energyOp G S.ε S.θ (fderiv ℝ w x)) l = ξ :=
    hco.inverse_apply S.cQ_pos ξ
  simp only [← hw, e1, e2] at h1
  have h2 := h.templateVal_increment_le hd hx hCg hg t
  rw [← hT, ← hw] at h2
  set m := ∑ k', t k' ^ 2 with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ‖T‖ ^ 2 ≤ numT X * m := norm_sum_unitTemplate_sq_le t
  have h4 : m ≤ S.CS G ^ 2 * (‖ξ‖ ^ 2 / (1 + ‖x‖ ^ 2)) := by
    rw [hm, ht, sum_rankOneCoeff_sq, ← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (norm_energyOp_apply_le S.ε_pos.le S.θ_nonneg (h.good_next.norm_fderiv_le x) ξ) 2) hw1.le
  set Δ := ∫ ω, S.potential G v (state N c y k x ω) ∂P - S.potential G w x with hΔ
  set V := ∫ ω, S.templateVal G v T (state N c y k x ω) ∂P - S.templateVal G w T x with hV
  have k1 : S.CV G Cg * τ * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2)
      ≤ S.CV G Cg * τ * (numT X * m) * (1 + ‖x‖ ^ 2) := by gcongr
  have k2 : S.CD' G * τ * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2)
      ≤ S.CD' G * τ * (numT X * m) * (1 + ‖x‖ ^ 2) := by gcongr
  have k3 := mul_le_mul_of_nonneg_left (add_le_add h2 k1) hCD.le
  have e3 : S.CD G * m * (Δ + S.CP G Cg * τ * (1 + ‖x‖ ^ 2))
      = S.CD G * (m * (Δ + 2 * numT X * (S.CV G Cg * τ * (1 + ‖x‖ ^ 2)))
          + S.CV G Cg * τ * (numT X * m) * (1 + ‖x‖ ^ 2))
        + S.CD' G * τ * (numT X * m) * (1 + ‖x‖ ^ 2) := by
    unfold CP; field_simp; ring
  have k4 : S.CD G * m * (Δ + S.CP G Cg * τ * (1 + ‖x‖ ^ 2))
      ≤ S.CD G * (S.CS G ^ 2 * (‖ξ‖ ^ 2 / (1 + ‖x‖ ^ 2)))
        * (Δ + S.CP G Cg * τ * (1 + ‖x‖ ^ 2)) := by gcongr
  have e4 : S.CD G * (S.CS G ^ 2 * (‖ξ‖ ^ 2 / (1 + ‖x‖ ^ 2)))
      = S.CG G * (‖ξ‖ ^ 2 / (1 + ‖x‖ ^ 2)) := by unfold CG; ring
  rw [← e4]
  linarith

/-- **The gradient defect along a finite family** with `∑ |ξ_j|² ≤ M (1 + |x|²)`:
`∑_j E|∇v(U) ξ_j − ∇w(x) ξ_j|² ≤ C_G M (E 𝔣[v](U) − 𝔣[w](x) + C_P τ (1 + |x|²))`. -/
theorem IsStep.sum_gradient_defect_le {κ : Type*} (s : Finset κ) (ξ : κ → X) {M : ℝ}
    (hξ : ∑ j ∈ s, ‖ξ j‖ ^ 2 ≤ M * (1 + ‖x‖ ^ 2)) :
    ∑ j ∈ s, ∫ ω, ‖fderiv ℝ v (state N c y k x ω) (ξ j)
        - fderiv ℝ (nextField c τ y k) x (ξ j)‖ ^ 2 ∂P
      ≤ S.CG G * M
        * (∫ ω, S.potential G v (state N c y k x ω) ∂P - S.potential G (nextField c τ y k) x
          + S.CP G Cg * τ * (1 + ‖x‖ ^ 2)) := by
  have h0 := h.potential_le_integral hd hx hCg hg
  have hCG := S.CG_nonneg (G := G) h.Λ_nonneg
  refine (Finset.sum_le_sum fun j _ => h.gradient_defect_le hd hx hCg hg (ξ j)).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
  have h1 : (∑ j ∈ s, ‖ξ j‖ ^ 2) / (1 + ‖x‖ ^ 2) ≤ M := (div_le_iff₀ (by positivity)).2 hξ
  gcongr

end StepConst

end APosteriori.OneStep
