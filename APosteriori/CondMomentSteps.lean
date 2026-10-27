/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CutoffCompletion
import APosteriori.OneStep.L2IncrementStep

/-!
# Increment steps from conditional moments

Let `m ≤ m'` be σ-algebras, `H` a real inner product space with continuous linear coordinates
`cₖ : H → ℝ` (`k` in a finite index set) and a matrix `M` with `‖h‖² = ∑ₖₗ cₖ(h) cₗ(h) Mₖₗ`,
and let `Xₖ` be square-integrable `m'`-measurable variables with `E[Xₖ | m] = 0` and
`E[Xₖ Xₗ | m] = τ Mₖₗ`. Then `U ↦ ∑ₖ cₖ(U) Xₖ` is an `L²` increment step from `m` to `m'` with
step size `τ`: the conditional second moments give `E[(∑ₖ cₖ(U) Xₖ)²] = τ E‖U‖²` and the
conditional centring gives orthogonality to the square-integrable `m`-measurable variables.

## Main definitions

* `APosteriori.OneStep.L2IncrementStep.ofCondMoments` — the increment step `U ↦ ∑ₖ cₖ(U) Xₖ`.

## Main statements

* `APosteriori.OneStep.integral_coordSum_sq` — `E[(∑ₖ cₖ(V) Xₖ)²] = τ E‖V‖²`.
* `APosteriori.OneStep.integral_mul_coordSum_eq_zero` — `E[A ∑ₖ cₖ(V) Xₖ] = 0` for
  `m`-measurable `A`.
* `APosteriori.OneStep.L2IncrementStep.ofCondMoments_I_toLpMeas` — the step sends `V` to
  `∑ₖ cₖ(V) Xₖ`.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.OneStep
open APosteriori

section CondMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {m m' : MeasurableSpace Ω} {τ : ℝ} (hmm' : m ≤ m') (hm' : m' ≤ mΩ) (c : ι → H →L[ℝ] ℝ)
  (M : ι → ι → ℝ) {X : ι → Ω → ℝ} (hX : ∀ k, MemLp (X k) 2 μ)
  (hXX : ∀ k l, μ[fun ω => X k ω * X l ω | m] =ᵐ[μ] fun _ => τ * M k l)

include hmm' hm' hX hXX

omit [Fintype ι] in
/-- A square-integrable `m`-measurable coordinate times an increment is square integrable. -/
theorem memLp_coord_mul {V : Ω → H} (hV : MemLp V 2 μ) (hVm : StronglyMeasurable[m] V)
    (k : ι) : MemLp (fun ω => c k (V ω) * X k ω) 2 μ :=
  memLp_mul_of_condExp_mul_self (hmm'.trans hm') ((c k).continuous.comp_stronglyMeasurable hVm)
    ((c k).comp_memLp' hV) (hX k) (hXX k k)

/-- **The energy of `∑ₖ cₖ(V) Xₖ`.** If `‖h‖² = ∑ₖₗ cₖ(h) cₗ(h) Mₖₗ` on `H` and
`E[Xₖ Xₗ | m] = τ Mₖₗ`, then `E[(∑ₖ cₖ(V) Xₖ)²] = τ E‖V‖²` for square-integrable
`m`-measurable `V`. -/
theorem integral_coordSum_sq (hc : ∀ h, ‖h‖ ^ 2 = ∑ k, ∑ l, c k h * c l h * M k l) {V : Ω → H}
    (hV : MemLp V 2 μ) (hVm : StronglyMeasurable[m] V) :
    ∫ ω, (∑ k, c k (V ω) * X k ω) ^ 2 ∂μ = τ * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hA : ∀ k, MemLp (fun ω => c k (V ω)) 2 μ := fun k => (c k).comp_memLp' hV
  have hAm : ∀ k, StronglyMeasurable[m] fun ω => c k (V ω) := fun k =>
    (c k).continuous.comp_stronglyMeasurable hVm
  have hAX := memLp_coord_mul hmm' hm' c M hX hXX hV hVm
  have hterm : ∀ k l, ∫ ω, (c k (V ω) * X k ω) * (c l (V ω) * X l ω) ∂μ
      = τ * M k l * ∫ ω, c k (V ω) * c l (V ω) ∂μ := by
    intro k l
    have hprod : StronglyMeasurable[m] fun ω => c k (V ω) * c l (V ω) := (hAm k).mul (hAm l)
    have hint : Integrable (fun ω => (c k (V ω) * c l (V ω)) * (X k ω * X l ω)) μ :=
      ((hAX k).integrable_mul (hAX l)).congr (Eventually.of_forall fun ω => by
        simp only [Pi.mul_apply]
        ring)
    have hXkl : Integrable (fun ω => X k ω * X l ω) μ := (hX k).integrable_mul (hX l)
    calc ∫ ω, (c k (V ω) * X k ω) * (c l (V ω) * X l ω) ∂μ
        = ∫ ω, μ[fun ω => (c k (V ω) * c l (V ω)) * (X k ω * X l ω) | m] ω ∂μ := by
          rw [integral_condExp (hmm'.trans hm')]
          congr 1
          funext ω
          ring
      _ = ∫ ω, (c k (V ω) * c l (V ω)) * (τ * M k l) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [condExp_mul_of_stronglyMeasurable_left hprod hint hXkl, hXX k l]
            with ω h h'
          change μ[(fun ω => c k (V ω) * c l (V ω)) * (fun ω => X k ω * X l ω) | m] ω = _
          rw [h, Pi.mul_apply, h']
      _ = τ * M k l * ∫ ω, c k (V ω) * c l (V ω) ∂μ := by
          rw [integral_mul_const]
          ring
  have e : (fun ω => (∑ k, c k (V ω) * X k ω) ^ 2)
      = fun ω => ∑ k, ∑ l, (c k (V ω) * X k ω) * (c l (V ω) * X l ω) := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
  have e' : (fun ω => ‖V ω‖ ^ 2) = fun ω => ∑ k, ∑ l, c k (V ω) * c l (V ω) * M k l :=
    funext fun ω => hc (V ω)
  have hkl : ∀ k l, Integrable (fun ω => c k (V ω) * c l (V ω) * M k l) μ := fun k l =>
    ((hA k).integrable_mul (hA l)).mul_const _
  have hXkl : ∀ k l, Integrable (fun ω => (c k (V ω) * X k ω) * (c l (V ω) * X l ω)) μ :=
    fun k l => (hAX k).integrable_mul (hAX l)
  rw [e, e', integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hXkl k l,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hkl k l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hXkl k l,
    integral_finsetSum _ fun l _ => hkl k l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hterm, integral_mul_const]
  ring

omit hXX in
/-- **`∑ₖ cₖ(V) Xₖ` is orthogonal to the past.** If `E[Xₖ | m] = 0`, then
`E[A ∑ₖ cₖ(V) Xₖ] = 0` for square-integrable `m`-measurable `A` and `V`, provided each
`cₖ(V) Xₖ` is square integrable. -/
theorem integral_mul_coordSum_eq_zero (hX0 : ∀ k, μ[X k | m] =ᵐ[μ] 0) {V : Ω → H}
    (hVm : StronglyMeasurable[m] V) (hAX : ∀ k, MemLp (fun ω => c k (V ω) * X k ω) 2 μ)
    {A : Ω → ℝ} (hA : MemLp A 2 μ) (hAm : StronglyMeasurable[m] A) :
    ∫ ω, A ω * ∑ k, c k (V ω) * X k ω ∂μ = 0 := by
  have e : (fun ω => A ω * ∑ k, c k (V ω) * X k ω)
      = fun ω => ∑ k, A ω * (c k (V ω) * X k ω) := funext fun ω => Finset.mul_sum _ _ _
  have hint : ∀ k, Integrable (fun ω => A ω * (c k (V ω) * X k ω)) μ := fun k =>
    hA.integrable_mul (hAX k)
  rw [e, integral_finsetSum _ fun k _ => hint k]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h := integral_mul_eq_zero_of_condExp_eq_zero (hmm'.trans hm')
    (A := fun ω => A ω * c k (V ω)) (ξ := X k)
    (hAm.mul ((c k).continuous.comp_stronglyMeasurable hVm))
    ((hint k).congr (Eventually.of_forall fun ω => by
      simp only [Pi.mul_apply]
      ring))
    ((hX k).integrable one_le_two) (hX0 k)
  rw [← h]
  congr 1
  funext ω
  ring

end CondMoments

section Step

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {m m' : MeasurableSpace Ω} {τ : ℝ} (hmm' : m ≤ m') (hm' : m' ≤ mΩ) (c : ι → H →L[ℝ] ℝ)
  (M : ι → ι → ℝ) (hc : ∀ h, ‖h‖ ^ 2 = ∑ k, ∑ l, c k h * c l h * M k l) {X : ι → Ω → ℝ}
  (hX : ∀ k, MemLp (X k) 2 μ) (hXm : ∀ k, StronglyMeasurable[m'] (X k))
  (hX0 : ∀ k, μ[X k | m] =ᵐ[μ] 0)
  (hXX : ∀ k l, μ[fun ω => X k ω * X l ω | m] =ᵐ[μ] fun _ => τ * M k l)

omit [IsProbabilityMeasure μ] in
/-- `∑ₖ cₖ(U) Xₖ` agrees a.e. with the same sum for the `m`-measurable version of `U`. -/
theorem coordSum_ae_eq_mk (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) :
    (fun ω => ∑ k, c k ((U : Lp H 2 μ) ω) * X k ω)
      =ᵐ[μ] fun ω => ∑ k, c k ((lpMeas.aestronglyMeasurable U).mk _ ω) * X k ω := by
  filter_upwards [(lpMeas.aestronglyMeasurable U).ae_eq_mk] with ω h
  rw [h]

omit [IsProbabilityMeasure μ] in
/-- The `m`-measurable version of a square-integrable `m`-measurable integrand is square
integrable. -/
theorem memLp_mk_lpMeas (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) :
    MemLp ((lpMeas.aestronglyMeasurable U).mk _) 2 μ :=
  (Lp.memLp (U : Lp H 2 μ)).ae_eq (lpMeas.aestronglyMeasurable U).ae_eq_mk

include hmm' hm' hX hXX

/-- `∑ₖ cₖ(U) Xₖ` is square integrable. -/
theorem memLp_coordSum (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) :
    MemLp (fun ω => ∑ k, c k ((U : Lp H 2 μ) ω) * X k ω) 2 μ :=
  (memLp_finsetSum _ fun k _ => memLp_coord_mul hmm' hm' c M hX hXX
    (memLp_mk_lpMeas U) (lpMeas.aestronglyMeasurable U).stronglyMeasurable_mk
      k).ae_eq (coordSum_ae_eq_mk c U).symm

/-- The map `U ↦ ∑ₖ cₖ(U) Xₖ` on the square-integrable `m`-measurable integrands. -/
noncomputable def coordSumLin : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun U := (memLp_coordSum hmm' hm' c M hX hXX U).toLp _
  map_add' U V := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add (U : Lp H 2 μ) (V : Lp H 2 μ)] with ω h
    simp only [Submodule.coe_add, h, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r U := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul r (U : Lp H 2 μ)] with ω h
    simp only [Submodule.coe_smul, h, Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

include hc in
/-- `‖∑ₖ cₖ(U) Xₖ‖² = τ ‖U‖²`. -/
theorem norm_coordSumLin_sq (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) :
    ‖coordSumLin hmm' hm' c M hX hXX U‖ ^ 2 = τ * ‖U‖ ^ 2 := by
  have hU := lpMeas.aestronglyMeasurable U
  change ‖(memLp_coordSum hmm' hm' c M hX hXX U).toLp _‖ ^ 2 = _
  have hsq : (fun ω => (∑ k, c k ((U : Lp H 2 μ) ω) * X k ω) ^ 2)
      =ᵐ[μ] fun ω => (∑ k, c k (hU.mk _ ω) * X k ω) ^ 2 := by
    filter_upwards [coordSum_ae_eq_mk c U] with ω h
    rw [h]
  rw [norm_toLp_sq, integral_congr_ae hsq,
    integral_coordSum_sq hmm' hm' c M hX hXX hc (memLp_mk_lpMeas U)
      hU.stronglyMeasurable_mk, ← real_inner_self_eq_norm_sq, Submodule.coe_inner, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hU.ae_eq_mk] with ω h
  rw [real_inner_self_eq_norm_sq, h]

include hc hXm hX0 in
/-- **The increment step of increments with prescribed conditional moments.** For
square-integrable `m'`-measurable `Xₖ` with `E[Xₖ | m] = 0` and `E[Xₖ Xₗ | m] = τ Mₖₗ`, and
continuous linear coordinates `cₖ` on `H` with `‖h‖² = ∑ₖₗ cₖ(h) cₗ(h) Mₖₗ`, the map
`U ↦ ∑ₖ cₖ(U) Xₖ` is an `L²` increment step from `m` to `m'` with step size `τ`. -/
noncomputable def L2IncrementStep.ofCondMoments : L2IncrementStep μ H m m' τ where
  I := (coordSumLin hmm' hm' c M hX hXX).mkContinuous (Real.sqrt τ) fun U => by
    rw [← Real.sqrt_sq (norm_nonneg (coordSumLin hmm' hm' c M hX hXX U)),
      norm_coordSumLin_sq hmm' hm' c M hc hX hXX U, Real.sqrt_mul' _ (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  norm_sq U := norm_coordSumLin_sq hmm' hm' c M hc hX hXX U
  inner_past U A := by
    have hU := lpMeas.aestronglyMeasurable U
    have hA := lpMeas.aestronglyMeasurable A
    change inner ℝ (A : Lp ℝ 2 μ) ((memLp_coordSum hmm' hm' c M hX hXX U).toLp _) = 0
    rw [L2.inner_def]
    have h0 := integral_mul_coordSum_eq_zero hmm' hm' c hX hX0 hU.stronglyMeasurable_mk
      (memLp_coord_mul hmm' hm' c M hX hXX (memLp_mk_lpMeas U)
        hU.stronglyMeasurable_mk) ((Lp.memLp (A : Lp ℝ 2 μ)).ae_eq hA.ae_eq_mk)
      hA.stronglyMeasurable_mk
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [hA.ae_eq_mk, MemLp.coeFn_toLp (memLp_coordSum hmm' hm' c M hX hXX U),
      coordSum_ae_eq_mk c U] with ω h1 h2 h3
    rw [h1, h2, h3]
    simp [mul_comm]
  mem_next U := by
    have hU := lpMeas.aestronglyMeasurable U
    refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_, ?_,
      (MemLp.coeFn_toLp (memLp_coordSum hmm' hm' c M hX hXX U)).trans (coordSum_ae_eq_mk c U)⟩
    exact Finset.stronglyMeasurable_fun_sum _ fun k _ =>
      ((c k).continuous.comp_stronglyMeasurable (hU.stronglyMeasurable_mk.mono hmm')).mul (hXm k)

/-- The step `L2IncrementStep.ofCondMoments` sends a square-integrable `m`-measurable `V` to
`∑ₖ cₖ(V) Xₖ`. -/
theorem L2IncrementStep.ofCondMoments_I_toLpMeas {V : Ω → H} (hV : MemLp V 2 μ)
    (hVm : StronglyMeasurable[m] V) :
    ((L2IncrementStep.ofCondMoments hmm' hm' c M hc hX hXm hX0 hXX).I (toLpMeas m hV hVm)
      : Ω → ℝ) =ᵐ[μ] fun ω => ∑ k, c k (V ω) * X k ω := by
  refine (MemLp.coeFn_toLp (memLp_coordSum hmm' hm' c M hX hXX _)).trans ?_
  filter_upwards [hV.coeFn_toLp] with ω h
  simp only [coe_toLpMeas, h]

end Step

end APosteriori.OneStep
