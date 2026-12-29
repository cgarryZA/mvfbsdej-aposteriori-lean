/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.Fields
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# The quadratic form of the energy at a linear map

For a continuous linear map `A : X → Y` the energy `Q(ξ, A ξ) = ε |A ξ|² − ⟪G ξ, A ξ⟫ − θ |ξ|²` is
minus the quadratic form of the symmetric operator
`S_A = θ + (G* A + A* G) / 2 − ε A* A`. If `Q(ξ, A ξ) ≤ −c |ξ|²` with `c > 0`, then `S_A` is
invertible, and with `R_A = S_A⁻¹`

`sup_ξ (2 ⟪l, ξ⟫ + Q(ξ, A ξ)) = ⟪R_A l, l⟫ ∈ [0, |l|² / c]`,

attained at `ξ = R_A l`. As `r ↦ Q(ξ, r)` is convex, so is `A ↦ ⟪R_A l, l⟫`. The derivative of a
field with `Q(δx, δv) ≤ −c |δx|²` has the property `Q(ξ, A ξ) ≤ −c |ξ|²`.

## Main definitions

* `energyOp` — the operator `S_A`.
* `energyVal` — the value `⟪R_A l, l⟫`.
* `EnergyCoer` — the coercivity `Q(ξ, A ξ) ≤ −c |ξ|²`.

## Main statements

* `EnergyCoer.le_energyVal`, `EnergyCoer.energyVal_eq` — the supremum and its maximiser.
* `EnergyCoer.energyVal_nonneg`, `EnergyCoer.energyVal_le`, `EnergyCoer.norm_inverse_le`.
* `measurable_energyVal`, `EnergyCoer.continuousAt_energyVal` — dependence on `A`.
* `energyVal_integral_le` — Jensen's inequality in `A`.
* `StepConst.IsGood.energyCoer_fderiv` — the derivative of a field of the recursion.
-/

namespace APosteriori.OneStep

open MeasureTheory Filter Topology

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {G : X →L[ℝ] Y} {ε θ c : ℝ}

/-- The coercivity `Q(ξ, A ξ) ≤ −c |ξ|²` of the energy at a linear map. -/
def EnergyCoer (G : X →L[ℝ] Y) (ε θ c : ℝ) (A : X →L[ℝ] Y) : Prop :=
  ∀ ξ, energyQ G ε θ ξ (A ξ) ≤ -c * ‖ξ‖ ^ 2

theorem energyQ_smul_smul (t : ℝ) (p : X) (r : Y) :
    energyQ G ε θ (t • p) (t • r) = t ^ 2 * energyQ G ε θ p r := by
  simp only [energyQ, map_smul, inner_smul_left, inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, RCLike.conj_to_real]
  ring

theorem continuous_energyQ (ξ : X) : Continuous fun r : Y => energyQ G ε θ ξ r := by
  unfold energyQ; fun_prop

/-- The derivative of a field with `Q(δx, δv) ≤ −c |δx|²` is coercive. -/
theorem energyCoer_of_hasFDerivAt {v : X → Y}
    (h : ∀ x x', energyQ G ε θ (x - x') (v x - v x') ≤ -c * ‖x - x'‖ ^ 2) {x : X} {A : X →L[ℝ] Y}
    (hA : HasFDerivAt v A x) : EnergyCoer G ε θ c A := by
  intro ξ
  have h1 := (hA.hasLineDerivAt ξ).tendsto_slope_zero
  have h2 : Tendsto (fun t : ℝ => energyQ G ε θ ξ (t⁻¹ • (v (x + t • ξ) - v x))) (𝓝[≠] 0)
      (𝓝 (energyQ G ε θ ξ (A ξ))) := ((continuous_energyQ ξ).tendsto (A ξ)).comp h1
  refine le_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have h3 := h (x + t • ξ) x
  rw [add_sub_cancel_left] at h3
  have h4 : energyQ G ε θ ξ (t⁻¹ • (v (x + t • ξ) - v x))
      = (t⁻¹) ^ 2 * energyQ G ε θ (t • ξ) (v (x + t • ξ) - v x) := by
    rw [← energyQ_smul_smul, smul_smul, inv_mul_cancel₀ ht', one_smul]
  rw [h4]
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans (le_of_eq ?_)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

section Operator

variable [CompleteSpace X] [CompleteSpace Y]

/-- The symmetric operator `S_A = θ + (G* A + A* G) / 2 − ε A* A` of the energy at `A`. -/
noncomputable def energyOp (G : X →L[ℝ] Y) (ε θ : ℝ) (A : X →L[ℝ] Y) : X →L[ℝ] X :=
  θ • ContinuousLinearMap.id ℝ X
    + (1 / 2 : ℝ) • ((ContinuousLinearMap.adjoint G).comp A
      + (ContinuousLinearMap.adjoint A).comp G)
    - ε • (ContinuousLinearMap.adjoint A).comp A

theorem inner_energyOp (A : X →L[ℝ] Y) (ξ η : X) :
    inner ℝ (energyOp G ε θ A ξ) η = θ * inner ℝ ξ η
      + 1 / 2 * (inner ℝ (A ξ) (G η) + inner ℝ (G ξ) (A η)) - ε * inner ℝ (A ξ) (A η) := by
  simp only [energyOp, _root_.sub_apply, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    inner_sub_left, inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    RCLike.conj_to_real]

/-- `⟪S_A ξ, ξ⟫ = −Q(ξ, A ξ)`. -/
theorem inner_energyOp_self (A : X →L[ℝ] Y) (ξ : X) :
    inner ℝ (energyOp G ε θ A ξ) ξ = -energyQ G ε θ ξ (A ξ) := by
  rw [inner_energyOp, energyQ, real_inner_comm (G ξ) (A ξ), real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

/-- `S_A` is symmetric. -/
theorem inner_energyOp_comm (A : X →L[ℝ] Y) (ξ η : X) :
    inner ℝ (energyOp G ε θ A ξ) η = inner ℝ ξ (energyOp G ε θ A η) := by
  rw [real_inner_comm (energyOp G ε θ A η) ξ, inner_energyOp, inner_energyOp,
    real_inner_comm ξ η, real_inner_comm (A ξ) (A η), real_inner_comm (G ξ) (A η),
    real_inner_comm (A ξ) (G η)]
  ring

theorem norm_energyOp_apply_le (hε : 0 ≤ ε) (hθ : 0 ≤ θ) {A : X →L[ℝ] Y} {C : ℝ} (hA : ‖A‖ ≤ C)
    (ξ : X) : ‖energyOp G ε θ A ξ‖ ≤ (θ + ‖G‖ * C + ε * C ^ 2) * ‖ξ‖ := by
  have hC : 0 ≤ C := (norm_nonneg A).trans hA
  set s := energyOp G ε θ A ξ with hs
  have h1 : ‖s‖ ^ 2 = inner ℝ s s := (real_inner_self_eq_norm_sq s).symm
  conv_rhs at h1 => rw [hs, inner_energyOp]
  have a1 := real_inner_le_norm ξ s
  have hAu : ∀ u, ‖A u‖ ≤ C * ‖u‖ := fun u => (A.le_opNorm u).trans (by gcongr)
  have a2 := (real_inner_le_norm (A ξ) (G s)).trans
    (mul_le_mul (hAu ξ) (G.le_opNorm s) (norm_nonneg _) (by positivity))
  have a3 := (real_inner_le_norm (G ξ) (A s)).trans
    (mul_le_mul (G.le_opNorm ξ) (hAu s) (norm_nonneg _) (by positivity))
  have a4 := (neg_le_of_abs_le (abs_real_inner_le_norm (A ξ) (A s)) |> neg_le.1).trans
    (mul_le_mul (hAu ξ) (hAu s) (norm_nonneg _) (by positivity))
  have a5 := mul_le_mul_of_nonneg_left a1 hθ
  have a6 := mul_le_mul_of_nonneg_left a4 hε
  have h2 : ‖s‖ * ‖s‖ ≤ ((θ + ‖G‖ * C + ε * C ^ 2) * ‖ξ‖) * ‖s‖ := by nlinarith
  rcases (norm_nonneg s).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right h2 h0

theorem continuous_energyOp : Continuous fun A : X →L[ℝ] Y => energyOp G ε θ A := by
  have h1 : Continuous fun A : X →L[ℝ] Y => ContinuousLinearMap.adjoint A :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := X) (F := Y)).continuous
  have h2 : Continuous fun A : X →L[ℝ] Y => (ContinuousLinearMap.adjoint G).comp A
      + (ContinuousLinearMap.adjoint A).comp G :=
    (continuous_const.clm_comp continuous_id).add (h1.clm_comp continuous_const)
  have h3 : Continuous fun A : X →L[ℝ] Y => (ContinuousLinearMap.adjoint A).comp A :=
    h1.clm_comp continuous_id
  exact (continuous_const.add (h2.const_smul (1 / 2 : ℝ))).sub (h3.const_smul ε)

/-- The value `⟪R_A l, l⟫`, `R_A = S_A⁻¹`. -/
noncomputable def energyVal (G : X →L[ℝ] Y) (ε θ : ℝ) (A : X →L[ℝ] Y) (l : X) : ℝ :=
  inner ℝ (Ring.inverse (energyOp G ε θ A) l) l

theorem energyVal_smul (A : X →L[ℝ] Y) (t : ℝ) (l : X) :
    energyVal G ε θ A (t • l) = t ^ 2 * energyVal G ε θ A l := by
  simp only [energyVal, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

/-- `A ↦ ⟪R_A l, l⟫` is Borel. -/
theorem measurable_energyVal [MeasurableSpace (X →L[ℝ] Y)] [BorelSpace (X →L[ℝ] Y)] (l : X) :
    Measurable fun A : X →L[ℝ] Y => energyVal G ε θ A l := by
  borelize (X →L[ℝ] X)
  have h1 : Measurable (Ring.inverse : (X →L[ℝ] X) → X →L[ℝ] X) := by
    refine measurable_of_isOpen fun U hU => ?_
    have hop : IsOpen {T : X →L[ℝ] X | IsUnit T} := Units.isOpen
    have hc : ContinuousOn (Ring.inverse : (X →L[ℝ] X) → X →L[ℝ] X) {T | IsUnit T} :=
      fun T hT => by
        obtain ⟨u, rfl⟩ := hT
        exact (NormedRing.inverse_continuousAt u).continuousWithinAt
    have e : (Ring.inverse : (X →L[ℝ] X) → X →L[ℝ] X) ⁻¹' U
        = ({T | IsUnit T} ∩ Ring.inverse ⁻¹' U)
          ∪ ({T | IsUnit T}ᶜ ∩ {_T | (0 : X →L[ℝ] X) ∈ U}) := by
      ext T
      by_cases hT : IsUnit T
      · simp [hT]
      · simp [hT]
    rw [e]
    exact (hc.isOpen_inter_preimage hop hU).measurableSet.union
      (hop.measurableSet.compl.inter (MeasurableSet.const _))
  have h2 : Continuous fun T : X →L[ℝ] X => inner ℝ (T l) l := by fun_prop
  exact h2.measurable.comp (h1.comp (continuous_energyOp (G := G) (ε := ε) (θ := θ)).measurable)

namespace EnergyCoer

variable [FiniteDimensional ℝ X] {A : X →L[ℝ] Y} (h : EnergyCoer G ε θ c A) (hc : 0 < c)
include h hc

theorem isUnit : IsUnit (energyOp G ε θ A) := by
  have hinj : Function.Injective (energyOp G ε θ A) := by
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
    have h1 := inner_energyOp_self (G := G) (ε := ε) (θ := θ) A ξ
    rw [hξ, inner_zero_left] at h1
    have h2 := h ξ
    have h3 : ‖ξ‖ ^ 2 ≤ 0 := by nlinarith
    simpa using h3
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (energyOp G ε θ A : X →ₗ[ℝ] X))).1 hinj⟩

theorem apply_inverse (l : X) : energyOp G ε θ A (Ring.inverse (energyOp G ε θ A) l) = l := by
  exact congrArg (fun T : X →L[ℝ] X => T l) (Ring.mul_inverse_cancel _ (h.isUnit hc))

theorem inverse_apply (ξ : X) : Ring.inverse (energyOp G ε θ A) (energyOp G ε θ A ξ) = ξ := by
  exact congrArg (fun T : X →L[ℝ] X => T ξ) (Ring.inverse_mul_cancel _ (h.isUnit hc))

/-- `R_A` is symmetric. -/
theorem inner_inverse_comm (l l' : X) :
    inner ℝ (Ring.inverse (energyOp G ε θ A) l) l'
      = inner ℝ l (Ring.inverse (energyOp G ε θ A) l') := by
  conv_lhs => rw [← h.apply_inverse hc l']
  rw [← inner_energyOp_comm, h.apply_inverse hc]

/-- **The maximiser**: `2 ⟪l, ξ⟫ + Q(ξ, A ξ) = ⟪R_A l, l⟫` at `ξ = R_A l`. -/
theorem energyVal_eq (l : X) :
    2 * inner ℝ l (Ring.inverse (energyOp G ε θ A) l)
        + energyQ G ε θ (Ring.inverse (energyOp G ε θ A) l)
          (A (Ring.inverse (energyOp G ε θ A) l)) = energyVal G ε θ A l := by
  have h1 := inner_energyOp_self (G := G) (ε := ε) (θ := θ) A (Ring.inverse (energyOp G ε θ A) l)
  rw [h.apply_inverse hc] at h1
  rw [energyVal, real_inner_comm l]
  linarith

/-- **The supremum**: `2 ⟪l, ξ⟫ + Q(ξ, A ξ) ≤ ⟪R_A l, l⟫` for every `ξ`. -/
theorem le_energyVal (l ξ : X) :
    2 * inner ℝ l ξ + energyQ G ε θ ξ (A ξ) ≤ energyVal G ε θ A l := by
  set ρ := Ring.inverse (energyOp G ε θ A) l with hρ
  have h1 := h (ξ - ρ)
  have h2 := inner_energyOp_self (G := G) (ε := ε) (θ := θ) A (ξ - ρ)
  have h3 : 0 ≤ inner ℝ (energyOp G ε θ A (ξ - ρ)) (ξ - ρ) := by
    rw [h2]; nlinarith [sq_nonneg ‖ξ - ρ‖]
  have h4 := inner_energyOp_self (G := G) (ε := ε) (θ := θ) A ξ
  have h5 : energyOp G ε θ A ρ = l := h.apply_inverse hc l
  have h6 : inner ℝ (energyOp G ε θ A ξ) ρ = inner ℝ ξ l := by rw [inner_energyOp_comm, h5]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h5, h6, h4,
    real_inner_comm l ξ] at h3
  rw [energyVal, ← hρ, real_inner_comm l ρ]
  linarith

theorem energyVal_nonneg (l : X) : 0 ≤ energyVal G ε θ A l := by
  have := h.le_energyVal hc l 0
  simpa [energyQ] using this

/-- `|R_A l| ≤ |l| / c`. -/
theorem norm_inverse_le (l : X) : ‖Ring.inverse (energyOp G ε θ A) l‖ ≤ ‖l‖ / c := by
  set ρ := Ring.inverse (energyOp G ε θ A) l
  have h1 := inner_energyOp_self (G := G) (ε := ε) (θ := θ) A ρ
  rw [h.apply_inverse hc] at h1
  have h2 := h ρ
  have h3 := real_inner_le_norm l ρ
  rw [le_div_iff₀ hc]
  rcases (norm_nonneg ρ).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · refine le_of_mul_le_mul_right ?_ h0
    nlinarith

/-- `⟪R_A l, l⟫ ≤ |l|² / c`. -/
theorem energyVal_le (l : X) : energyVal G ε θ A l ≤ ‖l‖ ^ 2 / c := by
  have h1 := mul_le_mul_of_nonneg_right (h.norm_inverse_le hc l) (norm_nonneg l)
  refine (real_inner_le_norm _ _).trans (h1.trans (le_of_eq ?_))
  ring

/-- `|⟪R_A l, l⟫ − ⟪R_A l', l'⟫| ≤ (|l| + |l'|) |l − l'| / c`. -/
theorem abs_energyVal_sub_le (l l' : X) :
    |energyVal G ε θ A l - energyVal G ε θ A l'| ≤ (‖l‖ + ‖l'‖) * ‖l - l'‖ / c := by
  have e : energyVal G ε θ A l - energyVal G ε θ A l'
      = inner ℝ (Ring.inverse (energyOp G ε θ A) (l - l')) (l + l') := by
    have h1 := h.inner_inverse_comm hc l l'
    rw [real_inner_comm] at h1
    simp only [energyVal, map_sub, inner_sub_left, inner_add_right]
    have h2 : inner ℝ (Ring.inverse (energyOp G ε θ A) l) l'
        = inner ℝ (Ring.inverse (energyOp G ε θ A) l') l := by
      rw [h.inner_inverse_comm hc, real_inner_comm]
    linarith
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc _ ≤ ‖l - l'‖ / c * (‖l‖ + ‖l'‖) :=
        mul_le_mul (h.norm_inverse_le hc _) (norm_add_le _ _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- `A ↦ ⟪R_A l, l⟫` is continuous at a coercive map. -/
theorem continuousAt_energyVal (l : X) : ContinuousAt (fun A => energyVal G ε θ A l) A := by
  obtain ⟨u, hu⟩ := h.isUnit hc
  have h1 : ContinuousAt Ring.inverse (energyOp G ε θ A) := by
    rw [← hu]; exact NormedRing.inverse_continuousAt u
  have h2 : Continuous fun T : X →L[ℝ] X => inner ℝ (T l) l := by fun_prop
  exact h2.continuousAt.comp (h1.comp (f := fun A => energyOp G ε θ A)
    (continuous_energyOp (G := G) (ε := ε) (θ := θ)).continuousAt)

end EnergyCoer

/-! ### Jensen's inequality -/

section Jensen

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
  {A : S → X →L[ℝ] Y}

omit [CompleteSpace X] in
/-- `Q(ξ, E r) ≤ E Q(ξ, r)` for square-integrable `r`. -/
theorem energyQ_integral_le (hε : 0 ≤ ε) (ξ : X) {r : S → Y} (hr : Integrable r μ)
    (hr2 : Integrable (fun s => ‖r s‖ ^ 2) μ) :
    Integrable (fun s => energyQ G ε θ ξ (r s)) μ ∧
      energyQ G ε θ ξ (∫ s, r s ∂μ) ≤ ∫ s, energyQ G ε θ ξ (r s) ∂μ := by
  have hi : Integrable (fun s => energyQ G ε θ ξ (r s)) μ :=
    ((hr2.const_mul ε).sub (hr.const_inner (G ξ))).sub (integrable_const _)
  refine ⟨hi, ?_⟩
  set m := ∫ s, r s ∂μ with hm
  have h1 : ∀ s, energyQ G ε θ ξ m + (2 * ε * (inner ℝ m (r s) - ‖m‖ ^ 2)
      - (inner ℝ (G ξ) (r s) - inner ℝ (G ξ) m)) ≤ energyQ G ε θ ξ (r s) := fun s => by
    have h2 : 0 ≤ ‖m - r s‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h2
    unfold energyQ
    nlinarith
  have i1 : Integrable (fun s => 2 * ε * (inner ℝ m (r s) - ‖m‖ ^ 2)) μ :=
    ((hr.const_inner m).sub (integrable_const _)).const_mul _
  have i2 : Integrable (fun s => inner ℝ (G ξ) (r s) - inner ℝ (G ξ) m) μ :=
    (hr.const_inner (G ξ)).sub (integrable_const _)
  have i3 : Integrable (fun s => 2 * ε * (inner ℝ m (r s) - ‖m‖ ^ 2)
      - (inner ℝ (G ξ) (r s) - inner ℝ (G ξ) m)) μ := i1.sub i2
  have h3 := integral_mono (μ := μ) ((integrable_const (energyQ G ε θ ξ m)).add i3) hi h1
  simp only [Pi.add_apply] at h3
  rw [integral_add (integrable_const _) i3, integral_sub i1 i2, integral_const_mul,
    integral_sub (hr.const_inner m) (integrable_const _),
    integral_sub (hr.const_inner (G ξ)) (integrable_const _), integral_inner hr,
    integral_inner hr, ← hm, real_inner_self_eq_norm_sq] at h3
  simpa using h3

variable (hε : 0 ≤ ε) (hA : AEStronglyMeasurable A μ) {C : ℝ} (hAC : ∀ᵐ s ∂μ, ‖A s‖ ≤ C)
  (h : ∀ᵐ s ∂μ, EnergyCoer G ε θ c (A s))
include hε hA hAC h

omit [CompleteSpace X] in
/-- The average of coercive maps is coercive. -/
theorem energyCoer_integral : EnergyCoer G ε θ c (∫ s, A s ∂μ) := by
  intro ξ
  have hAi : Integrable A μ := Integrable.of_bound hA C hAC
  have hr : Integrable (fun s => A s ξ) μ := hAi.apply_continuousLinearMap ξ
  have hr2 : Integrable (fun s => ‖A s ξ‖ ^ 2) μ := by
    refine Integrable.of_bound (hr.1.norm.pow 2) ((C * ‖ξ‖) ^ 2) ?_
    filter_upwards [hAC] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (((A s).le_opNorm ξ).trans (by gcongr)) 2
  obtain ⟨h1, h2⟩ := energyQ_integral_le (G := G) (θ := θ) hε ξ hr hr2
  rw [ContinuousLinearMap.integral_apply hAi]
  refine h2.trans ((integral_mono_ae h1 (integrable_const (-c * ‖ξ‖ ^ 2)) ?_).trans
    (le_of_eq (by simp)))
  filter_upwards [h] with s hs using hs ξ

/-- **Jensen's inequality in the linear map**:
`⟪R_{E A} l, l⟫ ≤ E ⟪R_A l, l⟫` for bounded coercive `A`. -/
theorem energyVal_integral_le [FiniteDimensional ℝ X] (hc : 0 < c) (l : X) :
    Integrable (fun s => energyVal G ε θ (A s) l) μ ∧
      energyVal G ε θ (∫ s, A s ∂μ) l ≤ ∫ s, energyVal G ε θ (A s) l ∂μ := by
  borelize (X →L[ℝ] Y)
  have hi : Integrable (fun s => energyVal G ε θ (A s) l) μ := by
    refine Integrable.of_bound ((measurable_energyVal l).comp_aemeasurable
      hA.aemeasurable).aestronglyMeasurable (‖l‖ ^ 2 / c) ?_
    filter_upwards [h] with s hs
    rw [Real.norm_of_nonneg (hs.energyVal_nonneg hc l)]
    exact hs.energyVal_le hc l
  refine ⟨hi, ?_⟩
  have hbar := energyCoer_integral hε hA hAC h
  rw [← hbar.energyVal_eq hc]
  set ξ := Ring.inverse (energyOp G ε θ (∫ s, A s ∂μ)) l
  have hAi : Integrable A μ := Integrable.of_bound hA C hAC
  have hr : Integrable (fun s => A s ξ) μ := hAi.apply_continuousLinearMap ξ
  have hr2 : Integrable (fun s => ‖A s ξ‖ ^ 2) μ := by
    refine Integrable.of_bound (hr.1.norm.pow 2) ((C * ‖ξ‖) ^ 2) ?_
    filter_upwards [hAC] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (((A s).le_opNorm ξ).trans (by gcongr)) 2
  obtain ⟨h1, h2⟩ := energyQ_integral_le (G := G) (θ := θ) hε ξ hr hr2
  rw [ContinuousLinearMap.integral_apply hAi]
  have h3 : ∫ s, (2 * inner ℝ l ξ + energyQ G ε θ ξ (A s ξ)) ∂μ
      ≤ ∫ s, energyVal G ε θ (A s) l ∂μ := by
    refine integral_mono_ae ((integrable_const _).add h1) hi ?_
    filter_upwards [h] with s hs using hs.le_energyVal hc l ξ
  rw [integral_add (integrable_const _) h1] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  linarith

end Jensen

end Operator

/-! ### The derivative of a field of the recursion -/

section Derivative

variable {Λ L T β γ a : ℝ} {S : StepConst Λ L T β γ a} {v : X → Y}

/-- The derivative of a good field is coercive with the constant `c_Q`. -/
theorem StepConst.IsGood.energyCoer_fderiv (h : S.IsGood G v) {x : X} {A : X →L[ℝ] Y}
    (hA : HasFDerivAt v A x) : EnergyCoer G S.ε S.θ S.cQ A :=
  energyCoer_of_hasFDerivAt h.energyQ_le hA

/-- The derivative of a good field is bounded by `C_v`. -/
theorem StepConst.IsGood.norm_fderiv_le (h : S.IsGood G v) (x : X) : ‖fderiv ℝ v x‖ ≤ S.Cv G := by
  have := norm_fderiv_le_of_lipschitz ℝ h.lipschitzWith (x₀ := x)
  rwa [Real.coe_toNNReal _ (S.Cv_nonneg G)] at this

end Derivative

end APosteriori.OneStep
