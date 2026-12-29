/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.QuadraticForm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The energy form along affine templates

An element `T = (T₀, T₁)` of `X × (X →L X)` is the affine map `l_T(x) = T₀ + T₁ x`. For a linear
map `A` with the coercivity of `EnergyCoer`, `T ↦ ⟪R_A l_T(x), l_T(x)⟫` is a nonnegative quadratic
form. In an orthonormal basis `e_j` of `X` the unit templates `E_{j}(x) = e_j` and
`E_{j,i}(x) = ⟪e_i, x⟫ e_j` satisfy

`∑ ⟪R_A E(x), E(x)⟫ = (1 + |x|²) tr R_A`,

and every vector `a` is the value `l_T(x)` of a combination `T = ∑ t E` of them with
`∑ t² = |a|² / (1 + |x|²)`. The identity

`∑_{k, k'} q(t_{k'} l_k − t_k l_{k'}) = 2 (∑ t²) (∑ q(l_k)) − 2 q(∑ t_k l_k)`

for a quadratic form `q` bounds the value of a form at a combination by its trace.

## Main definitions

* `affineEval` — the affine map of a template.
* `unitTemplate`, `rankOneCoeff` — the unit templates and the coefficients of a vector.
* `energyTrace` — the trace of `R_A`.
* `StepConst.potential` — the potential `(1 + |x|²) tr R_{∇v(x)}` of a field.

## Main statements

* `sum_energyVal_sub` — the identity above for `q(l) = ⟪R_A l, l⟫`.
* `sum_energyVal_unitTemplate` — the trace over the unit templates.
* `affineEval_rankOne`, `sum_rankOneCoeff_sq` — the combination with a given value.
* `StepConst.potential_nonneg`, `StepConst.potential_le`, `StepConst.measurable_potential`.
-/

namespace APosteriori.OneStep

open MeasureTheory Module

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {G : X →L[ℝ] Y} {ε θ c : ℝ}

/-! ### Affine templates -/

/-- The affine map `x ↦ T₀ + T₁ x` of a template `T = (T₀, T₁)`. -/
def affineEval (T : X × (X →L[ℝ] X)) (x : X) : X := T.1 + T.2 x

theorem affineEval_add (T T' : X × (X →L[ℝ] X)) (x : X) :
    affineEval (T + T') x = affineEval T x + affineEval T' x := by
  simp only [affineEval, Prod.fst_add, Prod.snd_add, _root_.add_apply]; abel

theorem affineEval_smul (t : ℝ) (T : X × (X →L[ℝ] X)) (x : X) :
    affineEval (t • T) x = t • affineEval T x := by
  simp only [affineEval, Prod.smul_fst, Prod.smul_snd, _root_.smul_apply, smul_add]

theorem affineEval_sub (T T' : X × (X →L[ℝ] X)) (x : X) :
    affineEval (T - T') x = affineEval T x - affineEval T' x := by
  simp only [affineEval, Prod.fst_sub, Prod.snd_sub, _root_.sub_apply]; abel

theorem affineEval_sum {κ : Type*} (s : Finset κ) (T : κ → X × (X →L[ℝ] X)) (x : X) :
    affineEval (∑ k ∈ s, T k) x = ∑ k ∈ s, affineEval (T k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [affineEval]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, affineEval_add, ih]

theorem continuous_affineEval (T : X × (X →L[ℝ] X)) : Continuous (affineEval T) := by
  unfold affineEval; fun_prop

/-- `|l_T(x)|² ≤ 2 ‖T‖² (1 + |x|²)`. -/
theorem norm_affineEval_sq_le (T : X × (X →L[ℝ] X)) (x : X) :
    ‖affineEval T x‖ ^ 2 ≤ 2 * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
  have h1 : ‖affineEval T x‖ ≤ ‖T‖ * (1 + ‖x‖) := by
    refine (norm_add_le _ _).trans ?_
    have h2 := (T.2.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_snd_le T) (norm_nonneg x))
    have h3 := norm_fst_le T
    linarith
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  rw [mul_pow]
  nlinarith [mul_nonneg (sq_nonneg ‖T‖) (sq_nonneg (1 - ‖x‖))]

section Form

variable [CompleteSpace X] [CompleteSpace Y]

/-- For the quadratic form `q(l) = ⟪R_A l, l⟫`:
`∑_{k, k'} q(t_{k'} l_k − t_k l_{k'}) = 2 (∑ t²) (∑ q(l_k)) − 2 q(∑ t_k l_k)`. -/
theorem sum_energyVal_sub (A : X →L[ℝ] Y) {κ : Type*} [Fintype κ] (t : κ → ℝ) (l : κ → X) :
    ∑ k, ∑ k', energyVal G ε θ A (t k' • l k - t k • l k')
      = 2 * (∑ k, t k ^ 2) * (∑ k, energyVal G ε θ A (l k))
        - 2 * energyVal G ε θ A (∑ k, t k • l k) := by
  set R := Ring.inverse (energyOp G ε θ A) with hR
  have e1 : ∀ k k', energyVal G ε θ A (t k' • l k - t k • l k')
      = t k' ^ 2 * energyVal G ε θ A (l k) + t k ^ 2 * energyVal G ε θ A (l k')
        - t k * t k' * inner ℝ (R (l k)) (l k') - t k' * t k * inner ℝ (R (l k')) (l k) := by
    intro k k'
    simp only [energyVal, ← hR, map_sub, map_smul, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have e2 : energyVal G ε θ A (∑ k, t k • l k)
      = ∑ k, ∑ k', t k * t k' * inner ℝ (R (l k)) (l k') := by
    rw [energyVal, ← hR, map_sum, sum_inner]
    simp only [map_smul, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun k' _ => ?_
    ring
  have e3 : ∑ k, ∑ k', t k' ^ 2 * energyVal G ε θ A (l k)
      = (∑ k, t k ^ 2) * ∑ k, energyVal G ε θ A (l k) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  have e4 : ∑ k, ∑ k', t k ^ 2 * energyVal G ε θ A (l k')
      = (∑ k, t k ^ 2) * ∑ k, energyVal G ε θ A (l k) := by rw [Finset.sum_mul_sum]
  have e5 : ∑ k, ∑ k', t k' * t k * inner ℝ (R (l k')) (l k)
      = ∑ k, ∑ k', t k * t k' * inner ℝ (R (l k)) (l k') := Finset.sum_comm
  simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e3, e4, e5, e2]
  ring

/-- `(A, l) ↦ ⟪R_A l, l⟫` along measurable maps. -/
theorem measurable_energyVal_comp [FiniteDimensional ℝ X] {S : Type*} [MeasurableSpace S]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace (X →L[ℝ] Y)] [BorelSpace (X →L[ℝ] Y)]
    {A : S → X →L[ℝ] Y} {l : S → X} (hA : Measurable A) (hl : Measurable l) :
    Measurable fun s => energyVal G ε θ (A s) (l s) := by
  haveI := FiniteDimensional.proper_real X
  have h1 : ∀ A : X →L[ℝ] Y, Continuous fun l => energyVal G ε θ A l := fun A => by
    unfold energyVal
    exact (ContinuousLinearMap.continuous _).inner continuous_id
  have h2 : Measurable (Function.uncurry fun (l : X) (A : X →L[ℝ] Y) => energyVal G ε θ A l) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable h1
      fun l => (measurable_energyVal l).stronglyMeasurable).measurable
  have h3 : Measurable fun s => (l s, A s) := hl.prodMk hA
  have h4 := h2.comp h3
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using h4

end Form

/-! ### Unit templates -/

section Unit

variable [FiniteDimensional ℝ X]

/-- The index set of the unit templates. -/
abbrev TemplateIdx (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : Type :=
  Fin (finrank ℝ X) × Option (Fin (finrank ℝ X))

/-- The unit templates `x ↦ e_j` and `x ↦ ⟪e_i, x⟫ e_j` in an orthonormal basis. -/
noncomputable def unitTemplate (k : TemplateIdx X) : X × (X →L[ℝ] X) :=
  match k.2 with
  | none => (stdOrthonormalBasis ℝ X k.1, 0)
  | some i => (0, (innerSL ℝ (stdOrthonormalBasis ℝ X i)).smulRight (stdOrthonormalBasis ℝ X k.1))

/-- The coordinates `1` and `⟪e_i, x⟫` of `(1, x)`. -/
noncomputable def affineCoord (x : X) : Option (Fin (finrank ℝ X)) → ℝ
  | none => 1
  | some i => inner ℝ (stdOrthonormalBasis ℝ X i) x

theorem affineEval_unitTemplate (k : TemplateIdx X) (x : X) :
    affineEval (unitTemplate k) x = affineCoord x k.2 • stdOrthonormalBasis ℝ X k.1 := by
  obtain ⟨j, _ | i⟩ := k <;> simp [affineEval, unitTemplate, affineCoord]

theorem norm_unitTemplate_le (k : TemplateIdx X) : ‖unitTemplate k‖ ≤ 1 := by
  obtain ⟨j, _ | i⟩ := k
  · simp [unitTemplate, Prod.norm_def]
  · simp [unitTemplate, Prod.norm_def, ContinuousLinearMap.norm_smulRight_apply]

theorem sum_affineCoord_sq (x : X) : ∑ o, affineCoord x o ^ 2 = 1 + ‖x‖ ^ 2 := by
  rw [Fintype.sum_option]
  have h := (stdOrthonormalBasis ℝ X).sum_sq_norm_inner_right x
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp [affineCoord, h]

/-- The coefficients `⟪e_j, a⟫ (1, x)_o / (1 + |x|²)` of the template of rank one with value `a` at
`x`. -/
noncomputable def rankOneCoeff (a x : X) (k : TemplateIdx X) : ℝ :=
  inner ℝ (stdOrthonormalBasis ℝ X k.1) a * affineCoord x k.2 / (1 + ‖x‖ ^ 2)

/-- The combination of unit templates with the coefficients `rankOneCoeff a x` has the value `a` at
`x`. -/
theorem affineEval_rankOne (a x : X) :
    affineEval (∑ k, rankOneCoeff a x k • unitTemplate k) x = a := by
  have hw : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  rw [affineEval_sum, Fintype.sum_prod_type]
  conv_rhs => rw [← (stdOrthonormalBasis ℝ X).sum_repr' a]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [affineEval_smul, affineEval_unitTemplate, smul_smul, rankOneCoeff]
  rw [← Finset.sum_smul]
  congr 1
  have e : ∀ o, inner ℝ (stdOrthonormalBasis ℝ X j) a * affineCoord x o / (1 + ‖x‖ ^ 2)
      * affineCoord x o = inner ℝ (stdOrthonormalBasis ℝ X j) a / (1 + ‖x‖ ^ 2)
        * affineCoord x o ^ 2 := fun o => by ring
  simp only [e]
  rw [← Finset.mul_sum, sum_affineCoord_sq]
  field_simp

theorem sum_rankOneCoeff_sq (a x : X) :
    ∑ k, rankOneCoeff a x k ^ 2 = ‖a‖ ^ 2 / (1 + ‖x‖ ^ 2) := by
  have hw : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  have h := (stdOrthonormalBasis ℝ X).sum_sq_norm_inner_right a
  simp only [Real.norm_eq_abs, sq_abs] at h
  have e : ∀ k : TemplateIdx X, rankOneCoeff a x k ^ 2
      = inner ℝ (stdOrthonormalBasis ℝ X k.1) a ^ 2 * (affineCoord x k.2 ^ 2)
        / (1 + ‖x‖ ^ 2) ^ 2 := fun k => by rw [rankOneCoeff, div_pow, mul_pow]
  simp only [e]
  rw [← Finset.sum_div, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_affineCoord_sq]
  rw [h]
  field_simp

/-- `‖∑ t_k E_k‖² ≤ (number of unit templates) ∑ t_k²`. -/
theorem norm_sum_unitTemplate_sq_le (t : TemplateIdx X → ℝ) :
    ‖∑ k, t k • unitTemplate k‖ ^ 2 ≤ Fintype.card (TemplateIdx X) * ∑ k, t k ^ 2 := by
  have h1 : ‖∑ k, t k • unitTemplate k‖ ≤ ∑ k, |t k| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_unitTemplate_le k)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  have h2 := _root_.sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => |t k|)
  simpa using h2

variable [CompleteSpace X] [CompleteSpace Y]

/-- The trace `∑_j ⟪R_A e_j, e_j⟫` of `R_A` in an orthonormal basis. -/
noncomputable def energyTrace (G : X →L[ℝ] Y) (ε θ : ℝ) (A : X →L[ℝ] Y) : ℝ :=
  ∑ j, energyVal G ε θ A (stdOrthonormalBasis ℝ X j)

/-- **The trace over the unit templates**: `∑ ⟪R_A E(x), E(x)⟫ = (1 + |x|²) tr R_A`. -/
theorem sum_energyVal_unitTemplate (A : X →L[ℝ] Y) (x : X) :
    ∑ k, energyVal G ε θ A (affineEval (unitTemplate k) x)
      = (1 + ‖x‖ ^ 2) * energyTrace G ε θ A := by
  simp only [affineEval_unitTemplate, energyVal_smul]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_mul, sum_affineCoord_sq]
  rw [energyTrace, Finset.mul_sum]

theorem EnergyCoer.energyTrace_nonneg {A : X →L[ℝ] Y} (h : EnergyCoer G ε θ c A) (hc : 0 < c) :
    0 ≤ energyTrace G ε θ A := Finset.sum_nonneg fun _ _ => h.energyVal_nonneg hc _

/-- `tr R_A ≤ dim X / c`. -/
theorem EnergyCoer.energyTrace_le {A : X →L[ℝ] Y} (h : EnergyCoer G ε θ c A) (hc : 0 < c) :
    energyTrace G ε θ A ≤ finrank ℝ X / c := by
  refine (Finset.sum_le_sum fun j _ => h.energyVal_le hc (stdOrthonormalBasis ℝ X j)).trans ?_
  simp [div_eq_mul_inv]

theorem measurable_energyTrace [MeasurableSpace (X →L[ℝ] Y)] [BorelSpace (X →L[ℝ] Y)] :
    Measurable fun A : X →L[ℝ] Y => energyTrace G ε θ A := by
  unfold energyTrace
  exact Finset.measurable_fun_sum _ fun j _ => measurable_energyVal _

end Unit

/-! ### The potential of a field -/

namespace StepConst

variable {Λ L T₀ β γ a : ℝ} (S : StepConst Λ L T₀ β γ a) [FiniteDimensional ℝ X] [CompleteSpace X]
  [CompleteSpace Y] {v : X → Y}

/-- The potential `(1 + |x|²) tr R_{∇v(x)}` of a field. -/
noncomputable def potential (G : X →L[ℝ] Y) (v : X → Y) (x : X) : ℝ :=
  (1 + ‖x‖ ^ 2) * energyTrace G S.ε S.θ (fderiv ℝ v x)

variable {S}

omit [FiniteDimensional ℝ X] [CompleteSpace X] [CompleteSpace Y] in
theorem IsGood.energyCoer_fderiv_of_differentiableAt (hv : S.IsGood G v) {x : X}
    (hx : DifferentiableAt ℝ v x) : EnergyCoer G S.ε S.θ S.cQ (fderiv ℝ v x) :=
  hv.energyCoer_fderiv hx.hasFDerivAt

theorem potential_nonneg (hv : S.IsGood G v) {x : X} (hx : DifferentiableAt ℝ v x) :
    0 ≤ S.potential G v x :=
  mul_nonneg (by positivity)
    ((hv.energyCoer_fderiv_of_differentiableAt hx).energyTrace_nonneg S.cQ_pos)

/-- `(1 + |x|²) tr R_{∇v(x)} ≤ (dim X / c_Q) (1 + |x|²)`. -/
theorem potential_le (hv : S.IsGood G v) {x : X} (hx : DifferentiableAt ℝ v x) :
    S.potential G v x ≤ finrank ℝ X / S.cQ * (1 + ‖x‖ ^ 2) := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((hv.energyCoer_fderiv_of_differentiableAt hx).energyTrace_le S.cQ_pos) (by positivity)

/-- The potential of any map is Borel. -/
theorem measurable_potential [MeasurableSpace X] [BorelSpace X] :
    Measurable (S.potential G v) := by
  borelize (X →L[ℝ] Y)
  exact (by fun_prop : Measurable fun x : X => 1 + ‖x‖ ^ 2).mul
    (measurable_energyTrace.comp (measurable_fderiv ℝ v))

end StepConst

end APosteriori.OneStep
