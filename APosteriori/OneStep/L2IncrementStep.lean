/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.L2Increments
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# One-step `L²` increments with Hilbert-valued integrands

Let `m` and `m'` be σ-algebras on `Ω` (the past and the next node), `H` a real inner product
space and `τ` a step size. An `L²` increment step from `m` to `m'` is a continuous linear map
`I` from the square-integrable `m`-measurable `H`-valued integrands to square-integrable real
variables such that

* `‖I U‖² = τ ‖U‖²`,
* `I U` is orthogonal in `L²` to every square-integrable `m`-measurable real variable,
* `I U` is a.e. equal to an `m'`-measurable variable.

The motivating example is the cell map `(Z, U) ↦ Z · ΔW + ∫ U dÑ` of a Brownian increment `ΔW`
and a compensated Poisson random measure `Ñ` over one cell of length `τ`, with integrands in
`H = ℝᵈ × L²(ν)` carrying the `L²` product norm.

## Main definitions

* `L2IncrementStep` — the increment map with its three properties.
* `toLpMeas` — an `m`-strongly measurable square-integrable function as an element of `lpMeas`.
* `L2IncrementStep.incrFun` — an `m'`-strongly measurable representative of `I U`.
* `lpMeasCompL` — composition with a linear isometry `H' →ₗᵢ[ℝ] H` on `m`-measurable `L²`
  integrands.
* `L2IncrementStep.restrict` — the step restricted along a linear isometry `H' →ₗᵢ[ℝ] H`.

## Main statements

* `L2IncrementStep.inner_I_I` — the polarised isometry `⟪I U, I U'⟫ = τ ⟪U, U'⟫`.
* `L2IncrementStep.inner_I_toLpMeas` — the same identity as `τ ∫ ⟪U ω, V ω⟫`.
* `L2IncrementStep.inner_toLp_I_eq_zero`, `L2IncrementStep.exists_stronglyMeasurable_ae_eq` —
  `I U` is orthogonal to the past and adapted to the next σ-algebra.
* `L2IncrementStep.condExp_I_eq_zero` — `𝔼[I U | m] = 0`: the increments are martingale
  differences.
-/

namespace APosteriori.OneStep
open APosteriori

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

section Structure

variable (μ : Measure Ω) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An `L²` increment step from the σ-algebra `m` to `m'` with step size `τ`: a continuous
linear map `I` from the square-integrable `m`-measurable `H`-valued integrands to
square-integrable real variables with `‖I U‖² = τ ‖U‖²`, whose values are orthogonal to the
square-integrable `m`-measurable real variables and `m'`-measurable. -/
structure L2IncrementStep (m m' : MeasurableSpace Ω) (τ : ℝ) where
  /-- The increment map. -/
  I : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ →L[ℝ] Lp ℝ 2 μ
  /-- The isometry up to the factor `τ`. -/
  norm_sq : ∀ U, ‖I U‖ ^ 2 = τ * ‖U‖ ^ 2
  /-- The increments are orthogonal to the square-integrable `m`-measurable variables. -/
  inner_past : ∀ U (A : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ), inner ℝ (A : Lp ℝ 2 μ) (I U) = 0
  /-- The increments are `m'`-measurable. -/
  mem_next : ∀ U, I U ∈ @lpMeas Ω ℝ ℝ _ _ _ m' mΩ 2 μ

end Structure

section ToLpMeas

variable {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An `m`-strongly measurable square-integrable function as an element of `lpMeas`. -/
def toLpMeas (m : MeasurableSpace Ω) {U : Ω → E} (hU : MemLp U 2 μ)
    (hUm : StronglyMeasurable[m] U) : @lpMeas Ω E ℝ _ _ _ m mΩ 2 μ :=
  ⟨hU.toLp U, mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨U, hUm, hU.coeFn_toLp⟩⟩

variable (m : MeasurableSpace Ω) {U V : Ω → E} (hU : MemLp U 2 μ) (hUm : StronglyMeasurable[m] U)
  (hV : MemLp V 2 μ) (hVm : StronglyMeasurable[m] V)

@[simp]
theorem coe_toLpMeas : (toLpMeas m hU hUm : Lp E 2 μ) = hU.toLp U := rfl

theorem toLpMeas_congr (h : U =ᵐ[μ] V) : toLpMeas m hU hUm = toLpMeas m hV hVm :=
  Subtype.ext (MemLp.toLp_congr hU hV h)

theorem toLpMeas_add :
    toLpMeas m (hU.add hV) (hUm.add hVm) = toLpMeas m hU hUm + toLpMeas m hV hVm :=
  Subtype.ext (MemLp.toLp_add hU hV)

theorem toLpMeas_sub :
    toLpMeas m (hU.sub hV) (hUm.sub hVm) = toLpMeas m hU hUm - toLpMeas m hV hVm :=
  Subtype.ext (MemLp.toLp_sub hU hV)

theorem toLpMeas_smul (c : ℝ) :
    toLpMeas m (hU.const_smul c) (hUm.const_smul c) = c • toLpMeas m hU hUm :=
  Subtype.ext (MemLp.toLp_const_smul c hU)

end ToLpMeas

section InnerToLpMeas

variable {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (m : MeasurableSpace Ω) {U V : Ω → E} (hU : MemLp U 2 μ) (hUm : StronglyMeasurable[m] U)
  (hV : MemLp V 2 μ) (hVm : StronglyMeasurable[m] V)

/-- The inner product of two `m`-measurable `L²` integrands is the integral of the pointwise
inner product. -/
theorem inner_toLpMeas :
    inner ℝ (toLpMeas m hU hUm) (toLpMeas m hV hVm) = ∫ ω, inner ℝ (U ω) (V ω) ∂μ := by
  rw [Submodule.coe_inner, coe_toLpMeas, coe_toLpMeas, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hU.coeFn_toLp, hV.coeFn_toLp] with ω h1 h2
  rw [h1, h2]

/-- The squared norm of an `m`-measurable `L²` integrand is its energy `∫ ‖U ω‖²`. -/
theorem norm_toLpMeas_sq : ‖toLpMeas m hU hUm‖ ^ 2 = ∫ ω, ‖U ω‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toLpMeas]
  simp_rw [real_inner_self_eq_norm_sq]

end InnerToLpMeas

namespace L2IncrementStep
open APosteriori

variable {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {m m' : MeasurableSpace Ω} {τ : ℝ} (S : L2IncrementStep μ H m m' τ)

/-- The polarised isometry `⟪I U, I U'⟫ = τ ⟪U, U'⟫`. -/
theorem inner_I_I (U U' : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) :
    inner ℝ (S.I U) (S.I U') = τ * inner ℝ U U' := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two U U',
    ← map_add, ← sq, ← sq, ← sq, S.norm_sq, S.norm_sq, S.norm_sq]
  ring

/-- The norm of an increment: `‖I U‖ = √τ ‖U‖`. -/
theorem norm_I (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) : ‖S.I U‖ = Real.sqrt τ * ‖U‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (S.I U)), S.norm_sq, Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

/-! ### Increments of functions -/

section Functions

variable {U V : Ω → H} (hU : MemLp U 2 μ) (hUm : StronglyMeasurable[m] U) (hV : MemLp V 2 μ)
  (hVm : StronglyMeasurable[m] V)

theorem I_toLpMeas_sub : S.I (toLpMeas m (hU.sub hV) (hUm.sub hVm))
    = S.I (toLpMeas m hU hUm) - S.I (toLpMeas m hV hVm) := by
  rw [toLpMeas_sub, map_sub]

/-- The polarised isometry for functions: `⟪I U, I V⟫ = τ ∫ ⟪U ω, V ω⟫`. -/
theorem inner_I_toLpMeas : inner ℝ (S.I (toLpMeas m hU hUm)) (S.I (toLpMeas m hV hVm))
    = τ * ∫ ω, inner ℝ (U ω) (V ω) ∂μ := by
  rw [S.inner_I_I, inner_toLpMeas]

/-- The energy of an increment: `‖I U‖² = τ ∫ ‖U ω‖²`. -/
theorem norm_I_toLpMeas_sq : ‖S.I (toLpMeas m hU hUm)‖ ^ 2 = τ * ∫ ω, ‖U ω‖ ^ 2 ∂μ := by
  rw [S.norm_sq, norm_toLpMeas_sq]

end Functions

/-! ### A measurable representative -/

section Representative

variable (U V : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ)

theorem aestronglyMeasurable_I : AEStronglyMeasurable[m'] (S.I U : Ω → ℝ) μ :=
  mem_lpMeas_iff_aestronglyMeasurable.mp (S.mem_next U)

/-- An `m'`-strongly measurable representative of the increment `I U`. -/
noncomputable def incrFun : Ω → ℝ := (S.aestronglyMeasurable_I U).mk _

theorem stronglyMeasurable_incrFun : StronglyMeasurable[m'] (S.incrFun U) :=
  (S.aestronglyMeasurable_I U).stronglyMeasurable_mk

theorem coeFn_I_ae_eq_incrFun : (S.I U : Ω → ℝ) =ᵐ[μ] S.incrFun U :=
  (S.aestronglyMeasurable_I U).ae_eq_mk

theorem memLp_incrFun : MemLp (S.incrFun U) 2 μ :=
  (Lp.memLp (S.I U)).ae_eq (S.coeFn_I_ae_eq_incrFun U)

theorem incrFun_add : S.incrFun (U + V) =ᵐ[μ] S.incrFun U + S.incrFun V := by
  filter_upwards [S.coeFn_I_ae_eq_incrFun (U + V), S.coeFn_I_ae_eq_incrFun U,
    S.coeFn_I_ae_eq_incrFun V, Lp.coeFn_add (S.I U) (S.I V)] with ω h h1 h2 h3
  rw [← h, map_add, h3, Pi.add_apply, h1, h2, Pi.add_apply]

theorem incrFun_sub : S.incrFun (U - V) =ᵐ[μ] S.incrFun U - S.incrFun V := by
  filter_upwards [S.coeFn_I_ae_eq_incrFun (U - V), S.coeFn_I_ae_eq_incrFun U,
    S.coeFn_I_ae_eq_incrFun V, Lp.coeFn_sub (S.I U) (S.I V)] with ω h h1 h2 h3
  rw [← h, map_sub, h3, Pi.sub_apply, h1, h2, Pi.sub_apply]

theorem incrFun_smul (c : ℝ) : S.incrFun (c • U) =ᵐ[μ] c • S.incrFun U := by
  filter_upwards [S.coeFn_I_ae_eq_incrFun (c • U), S.coeFn_I_ae_eq_incrFun U,
    Lp.coeFn_smul c (S.I U)] with ω h h1 h2
  rw [← h, map_smul, h2, Pi.smul_apply, h1, Pi.smul_apply]

end Representative

/-! ### Martingale differences -/

section MartingaleDifference

variable (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ)

/-- An increment is orthogonal to every square-integrable `m`-measurable variable. -/
theorem inner_toLp_I_eq_zero {A : Ω → ℝ} (hA : MemLp A 2 μ) (hAm : StronglyMeasurable[m] A) :
    inner ℝ (hA.toLp A) (S.I U) = 0 :=
  S.inner_past U (toLpMeas m hA hAm)

/-- An increment is a.e. equal to an `m'`-strongly measurable variable. -/
theorem exists_stronglyMeasurable_ae_eq :
    ∃ g : Ω → ℝ, StronglyMeasurable[m'] g ∧ (S.I U : Ω → ℝ) =ᵐ[μ] g :=
  ⟨S.incrFun U, S.stronglyMeasurable_incrFun U, S.coeFn_I_ae_eq_incrFun U⟩

/-- An increment integrates to zero over every `m`-measurable set of finite measure. -/
theorem setIntegral_I_eq_zero (hm : m ≤ mΩ) {s : Set Ω} (hs : MeasurableSet[m] s)
    (hμs : μ s ≠ ⊤) : ∫ ω in s, (S.I U : Ω → ℝ) ω ∂μ = 0 := by
  rw [← L2.inner_indicatorConstLp_one (𝕜 := ℝ) (hm s hs) hμs]
  exact S.inner_past U ⟨_, mem_lpMeas_indicatorConstLp hm hs hμs⟩

/-- The increments are martingale differences: `𝔼[I U | m] = 0`. -/
theorem condExp_I_eq_zero (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] :
    μ[(S.I U : Ω → ℝ) | m] =ᵐ[μ] 0 := by
  by_cases hint : Integrable (S.I U : Ω → ℝ) μ
  · refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint (fun s _ _ => integrableOn_zero)
      (fun s hs hμs => ?_) aestronglyMeasurable_zero).symm
    rw [S.setIntegral_I_eq_zero U hm hs hμs.ne]
    simp
  · rw [condExp_of_not_integrable hint]

end MartingaleDifference

end L2IncrementStep

/-! ### Restriction along a linear isometry -/

section Restrict

variable {μ : Measure Ω} {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {m : MeasurableSpace Ω}

theorem mem_lpMeas_compLp (e : H' →L[ℝ] H) (U : @lpMeas Ω H' ℝ _ _ _ m mΩ 2 μ) :
    e.compLp (U : Lp H' 2 μ) ∈ @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ := by
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  exact (e.continuous.comp_aestronglyMeasurable (lpMeas.aestronglyMeasurable U)).congr
    (e.coeFn_compLp' _).symm

variable (m μ) in
/-- Composition with a linear isometry `e : H' →ₗᵢ[ℝ] H`, as a continuous linear map between
the square-integrable `m`-measurable integrands. -/
noncomputable def lpMeasCompL (e : H' →ₗᵢ[ℝ] H) :
    @lpMeas Ω H' ℝ _ _ _ m mΩ 2 μ →L[ℝ] @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ :=
  ((e.toContinuousLinearMap.compLpL 2 μ).comp (@lpMeas Ω H' ℝ _ _ _ m mΩ 2 μ).subtypeL).codRestrict
    _ fun U => mem_lpMeas_compLp e.toContinuousLinearMap U

theorem coeFn_lpMeasCompL (e : H' →ₗᵢ[ℝ] H) (U : @lpMeas Ω H' ℝ _ _ _ m mΩ 2 μ) :
    ((lpMeasCompL μ m e U : Lp H 2 μ) : Ω → H) =ᵐ[μ] fun ω => e ((U : Lp H' 2 μ) ω) :=
  e.toContinuousLinearMap.coeFn_compLp' _

theorem norm_lpMeasCompL (e : H' →ₗᵢ[ℝ] H) (U : @lpMeas Ω H' ℝ _ _ _ m mΩ 2 μ) :
    ‖lpMeasCompL μ m e U‖ = ‖U‖ := by
  rw [Submodule.coe_norm, Submodule.coe_norm, Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [coeFn_lpMeasCompL e U] with ω h
  rw [h, e.norm_map]

/-- The step restricted along a linear isometry `e : H' →ₗᵢ[ℝ] H`: the integrand `U` is sent to
the increment of `e ∘ U`. -/
noncomputable def L2IncrementStep.restrict {m' : MeasurableSpace Ω} {τ : ℝ}
    (S : L2IncrementStep μ H m m' τ) (e : H' →ₗᵢ[ℝ] H) : L2IncrementStep μ H' m m' τ where
  I := S.I.comp (lpMeasCompL μ m e)
  norm_sq U := by rw [ContinuousLinearMap.comp_apply, S.norm_sq, norm_lpMeasCompL]
  inner_past U A := S.inner_past _ A
  mem_next U := S.mem_next _

@[simp]
theorem L2IncrementStep.restrict_I {m' : MeasurableSpace Ω} {τ : ℝ}
    (S : L2IncrementStep μ H m m' τ) (e : H' →ₗᵢ[ℝ] H) (U : @lpMeas Ω H' ℝ _ _ _ m mΩ 2 μ) :
    (S.restrict e).I U = S.I (lpMeasCompL μ m e U) := rfl

/-- On functions, the restricted step sends `U` to the increment of `e ∘ U`. -/
theorem L2IncrementStep.restrict_I_toLpMeas {m' : MeasurableSpace Ω} {τ : ℝ}
    (S : L2IncrementStep μ H m m' τ) (e : H' →ₗᵢ[ℝ] H) {U : Ω → H'} (hU : MemLp U 2 μ)
    (hUm : StronglyMeasurable[m] U) :
    (S.restrict e).I (toLpMeas m hU hUm)
      = S.I (toLpMeas m (e.toContinuousLinearMap.comp_memLp' hU)
          (e.continuous.comp_stronglyMeasurable hUm)) := by
  rw [restrict_I]
  congr 1

end Restrict

end APosteriori.OneStep
