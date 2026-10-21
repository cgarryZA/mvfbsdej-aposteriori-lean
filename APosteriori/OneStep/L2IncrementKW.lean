/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.L2IncrementStep
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# The Kunita–Watanabe decomposition at an `L²` increment step

Let `I` be an `L²` increment step from `m` to `m'` with step size `τ`, on square-integrable
`m`-measurable integrands with values in a real Hilbert space `H`. Every `ξ ∈ L²` splits as
`ξ = 𝔼[ξ | m] + I Ũ + R`, where the coefficient `Ũ = τ⁻¹ I† ξ` is the image of `ξ` under the
adjoint of `I` scaled by `τ⁻¹`, and the remainder `R` is orthogonal both to the square-integrable
`m`-measurable variables and to every increment `I U`. Since `⟪I U, I V⟫ = τ ⟪U, V⟫`, the
increment `I Ũ` is the orthogonal projection of `ξ − 𝔼[ξ | m]` onto the range of `I`, so `Ũ`
minimises `‖ξ − 𝔼[ξ | m] − I U‖` over all integrands `U`; no coordinate structure on `H` enters.
The remainder is a martingale difference, `𝔼[R | m] = 0`, and it is `m'`-measurable when `ξ` is.

## Main definitions

* `L2IncrementStep.adjointI` — the adjoint `I† : L² → L²(m; H)`.
* `L2IncrementStep.kwCoeff` — the coefficient `τ⁻¹ I† ξ`.
* `L2IncrementStep.kwRem` — the remainder `ξ − 𝔼[ξ | m] − I (τ⁻¹ I† ξ)`.
* `L2IncrementStep.kwCoeffFun` — an `m`-strongly measurable representative of the coefficient.
* `L2IncrementStep.kwRemFun` — the remainder of a function `ξ`, as the function
  `ξ − 𝔼[ξ | m] − I Ũ`.

## Main statements

* `L2IncrementStep.inner_I_kwRem` — the remainder is orthogonal to every increment.
* `L2IncrementStep.inner_kwRem_eq_zero` — the remainder is orthogonal to `L²(m)`.
* `L2IncrementStep.stronglyMeasurable_kwRemFun` — the remainder of an `m'`-strongly measurable
  `ξ` is `m'`-strongly measurable.
* `L2IncrementStep.condExp_kwRem` — `𝔼[R | m] = 0`.
* `L2IncrementStep.norm_sub_I_sq` — `‖ξ − 𝔼[ξ | m] − I U‖² = ‖R‖² + τ ‖Ũ − U‖²`.
-/

namespace APosteriori.OneStep
open APosteriori

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Variables orthogonal to the past -/

section Orthogonal

variable {μ : Measure Ω} {m : MeasurableSpace Ω}

/-- A square-integrable variable orthogonal to `L²(m)` integrates to zero over every
`m`-measurable set of finite measure. -/
theorem setIntegral_eq_zero_of_mem_orthogonal (hm : m ≤ mΩ) {f : Lp ℝ 2 μ}
    (hf : f ∈ (@lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ)ᗮ) {s : Set Ω} (hs : MeasurableSet[m] s)
    (hμs : μ s ≠ ⊤) : ∫ ω in s, (f : Ω → ℝ) ω ∂μ = 0 := by
  rw [← L2.inner_indicatorConstLp_one (𝕜 := ℝ) (hm s hs) hμs]
  exact (Submodule.mem_orthogonal _ f).mp hf _ (mem_lpMeas_indicatorConstLp hm hs hμs)

/-- A square-integrable variable orthogonal to `L²(m)` has conditional expectation zero. -/
theorem condExp_eq_zero_of_mem_orthogonal (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    {f : Lp ℝ 2 μ} (hf : f ∈ (@lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ)ᗮ) :
    μ[(f : Ω → ℝ) | m] =ᵐ[μ] 0 := by
  by_cases hint : Integrable (f : Ω → ℝ) μ
  · refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint (fun s _ _ => integrableOn_zero)
      (fun s hs hμs => ?_) aestronglyMeasurable_zero).symm
    rw [setIntegral_eq_zero_of_mem_orthogonal hm hf hs hμs.ne]
    simp
  · rw [condExp_of_not_integrable hint]

/-- `ξ − 𝔼[ξ | m]` is orthogonal to `L²(m)`. -/
theorem sub_condExpL2_mem_orthogonal (hm : m ≤ mΩ) (ξ : Lp ℝ 2 μ) :
    ξ - (condExpL2 ℝ ℝ hm ξ : Lp ℝ 2 μ) ∈ (@lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro A hA
  rw [inner_sub_right, real_inner_comm _ A, real_inner_comm _ A,
    inner_condExpL2_eq_inner_fun hm ξ A (mem_lpMeas_iff_aestronglyMeasurable.mp hA), sub_self]

end Orthogonal

namespace L2IncrementStep
open APosteriori

variable {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {m m' : MeasurableSpace Ω} {τ : ℝ} (S : L2IncrementStep μ H m m' τ)
  (hm : m ≤ mΩ)

/-! ### The coefficient and the remainder -/

/-- The adjoint `I† : L² → L²(m; H)` of the increment map. -/
noncomputable def adjointI : Lp ℝ 2 μ →L[ℝ] @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ :=
  haveI : Fact (m ≤ mΩ) := ⟨hm⟩
  ContinuousLinearMap.adjoint S.I

theorem inner_adjointI (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) (ξ : Lp ℝ 2 μ) :
    inner ℝ U (S.adjointI hm ξ) = inner ℝ (S.I U) ξ :=
  haveI : Fact (m ≤ mΩ) := ⟨hm⟩
  ContinuousLinearMap.adjoint_inner_right S.I U ξ

/-- The Kunita–Watanabe coefficient `τ⁻¹ I† ξ` of `ξ ∈ L²`. -/
noncomputable def kwCoeff (ξ : Lp ℝ 2 μ) : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ :=
  τ⁻¹ • S.adjointI hm ξ

/-- The Kunita–Watanabe remainder `ξ − 𝔼[ξ | m] − I (τ⁻¹ I† ξ)` of `ξ ∈ L²`. -/
noncomputable def kwRem (ξ : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ξ - (condExpL2 ℝ ℝ hm ξ : Lp ℝ 2 μ) - S.I (S.kwCoeff hm ξ)

omit [CompleteSpace H] in
/-- With step size zero the increment map vanishes. -/
theorem I_eq_zero_of_tau_eq_zero (hτ : τ = 0) (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) : S.I U = 0 := by
  have h : ‖S.I U‖ ^ 2 = 0 := by rw [S.norm_sq, hτ, zero_mul]
  rwa [sq_eq_zero_iff, norm_eq_zero] at h

/-- The coefficient represents the pairing with the increments: `τ ⟪U, Ũ⟫ = ⟪I U, ξ⟫`. -/
theorem mul_inner_kwCoeff (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) (ξ : Lp ℝ 2 μ) :
    τ * inner ℝ U (S.kwCoeff hm ξ) = inner ℝ (S.I U) ξ := by
  by_cases hτ : τ = 0
  · rw [S.I_eq_zero_of_tau_eq_zero hτ, inner_zero_left]
    exact mul_eq_zero_of_left hτ _
  · rw [kwCoeff, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right,
      ← Submodule.coe_inner, S.inner_adjointI, ← mul_assoc, mul_inv_cancel₀ hτ, one_mul]

/-! ### Orthogonality of the remainder -/

/-- The remainder is orthogonal to every increment: `⟪I U, R⟫ = 0`. -/
theorem inner_I_kwRem (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) (ξ : Lp ℝ 2 μ) :
    inner ℝ (S.I U) (S.kwRem hm ξ) = 0 := by
  rw [kwRem, inner_sub_right, inner_sub_right,
    real_inner_comm (condExpL2 ℝ ℝ hm ξ : Lp ℝ 2 μ) (S.I U), S.inner_past, S.inner_I_I,
    S.mul_inner_kwCoeff, sub_zero, sub_self]

/-- The remainder is orthogonal to `L²(m)`: `⟪A, R⟫ = 0` for every square-integrable
`m`-measurable `A`. -/
theorem inner_kwRem_eq_zero (ξ : Lp ℝ 2 μ) (A : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ) :
    inner ℝ (A : Lp ℝ 2 μ) (S.kwRem hm ξ) = 0 := by
  rw [kwRem, inner_sub_right, S.inner_past, sub_zero]
  exact (Submodule.mem_orthogonal _ _).mp (sub_condExpL2_mem_orthogonal hm ξ) A A.2

theorem kwRem_mem_orthogonal (ξ : Lp ℝ 2 μ) :
    S.kwRem hm ξ ∈ (@lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro A hA
  exact S.inner_kwRem_eq_zero hm ξ ⟨A, hA⟩

/-- The remainder is a martingale difference: `𝔼[R | m] = 0`. -/
theorem condExp_kwRem [SigmaFinite (μ.trim hm)] (ξ : Lp ℝ 2 μ) :
    μ[(S.kwRem hm ξ : Ω → ℝ) | m] =ᵐ[μ] 0 :=
  condExp_eq_zero_of_mem_orthogonal hm (S.kwRem_mem_orthogonal hm ξ)

/-! ### Minimality -/

/-- The residual of any integrand `U` splits orthogonally:
`‖ξ − 𝔼[ξ | m] − I U‖² = ‖R‖² + τ ‖Ũ − U‖²`. -/
theorem norm_sub_I_sq (ξ : Lp ℝ 2 μ) (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) :
    ‖ξ - (condExpL2 ℝ ℝ hm ξ : Lp ℝ 2 μ) - S.I U‖ ^ 2
      = ‖S.kwRem hm ξ‖ ^ 2 + τ * ‖S.kwCoeff hm ξ - U‖ ^ 2 := by
  have e : ξ - (condExpL2 ℝ ℝ hm ξ : Lp ℝ 2 μ) - S.I U
      = S.kwRem hm ξ + S.I (S.kwCoeff hm ξ - U) := by
    rw [kwRem, map_sub]
    abel
  rw [e, ← S.norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm (S.I (S.kwCoeff hm ξ - U)) (S.kwRem hm ξ), S.inner_I_kwRem]
  ring

/-! ### Function representatives -/

/-- An `m`-strongly measurable representative of the coefficient. -/
noncomputable def kwCoeffFun (ξ : Lp ℝ 2 μ) : Ω → H :=
  (lpMeas.aestronglyMeasurable (S.kwCoeff hm ξ)).mk _

theorem stronglyMeasurable_kwCoeffFun (ξ : Lp ℝ 2 μ) :
    StronglyMeasurable[m] (S.kwCoeffFun hm ξ) :=
  (lpMeas.aestronglyMeasurable (S.kwCoeff hm ξ)).stronglyMeasurable_mk

theorem coeFn_kwCoeff_ae_eq_kwCoeffFun (ξ : Lp ℝ 2 μ) :
    ((S.kwCoeff hm ξ : Lp H 2 μ) : Ω → H) =ᵐ[μ] S.kwCoeffFun hm ξ :=
  (lpMeas.aestronglyMeasurable (S.kwCoeff hm ξ)).ae_eq_mk

theorem memLp_kwCoeffFun (ξ : Lp ℝ 2 μ) : MemLp (S.kwCoeffFun hm ξ) 2 μ :=
  (Lp.memLp (S.kwCoeff hm ξ : Lp H 2 μ)).ae_eq (S.coeFn_kwCoeff_ae_eq_kwCoeffFun hm ξ)

theorem toLpMeas_kwCoeffFun (ξ : Lp ℝ 2 μ) :
    toLpMeas m (S.memLp_kwCoeffFun hm ξ) (S.stronglyMeasurable_kwCoeffFun hm ξ)
      = S.kwCoeff hm ξ :=
  Subtype.ext (Lp.ext ((S.memLp_kwCoeffFun hm ξ).coeFn_toLp.trans
    (S.coeFn_kwCoeff_ae_eq_kwCoeffFun hm ξ).symm))

/-- The remainder of a square-integrable function `ξ`, as the function
`ξ − 𝔼[ξ | m] − I Ũ` with the `m'`-measurable representative of the increment. -/
noncomputable def kwRemFun {ξ : Ω → ℝ} (hξ : MemLp ξ 2 μ) : Ω → ℝ :=
  fun ω => ξ ω - (μ[ξ | m]) ω - S.incrFun (S.kwCoeff hm (hξ.toLp ξ)) ω

variable {ξ : Ω → ℝ} (hξ : MemLp ξ 2 μ)

theorem memLp_kwRemFun : MemLp (S.kwRemFun hm hξ) 2 μ :=
  (hξ.sub (hξ.condExp one_le_two)).sub (S.memLp_incrFun _)

/-- The remainder of an `m'`-strongly measurable `ξ` is `m'`-strongly measurable. -/
theorem stronglyMeasurable_kwRemFun (hmm' : m ≤ m') (hξm : StronglyMeasurable[m'] ξ) :
    StronglyMeasurable[m'] (S.kwRemFun hm hξ) :=
  (hξm.sub (stronglyMeasurable_condExp.mono hmm')).sub (S.stronglyMeasurable_incrFun _)

theorem toLp_kwRemFun [IsFiniteMeasure μ] :
    (S.memLp_kwRemFun hm hξ).toLp (S.kwRemFun hm hξ) = S.kwRem hm (hξ.toLp ξ) := by
  refine Lp.ext ?_
  filter_upwards [(S.memLp_kwRemFun hm hξ).coeFn_toLp,
    Lp.coeFn_sub (hξ.toLp ξ - (condExpL2 ℝ ℝ hm (hξ.toLp ξ) : Lp ℝ 2 μ))
      (S.I (S.kwCoeff hm (hξ.toLp ξ))),
    Lp.coeFn_sub (hξ.toLp ξ) (condExpL2 ℝ ℝ hm (hξ.toLp ξ) : Lp ℝ 2 μ), hξ.coeFn_toLp,
    hξ.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm,
    S.coeFn_I_ae_eq_incrFun (S.kwCoeff hm (hξ.toLp ξ))] with ω h1 h2 h3 h4 h5 h6
  rw [h1, kwRem, h2, Pi.sub_apply, h3, Pi.sub_apply, h4, h5, h6, kwRemFun]

/-- The remainder of a function is a martingale difference: `𝔼[R | m] = 0`. -/
theorem condExp_kwRemFun [IsFiniteMeasure μ] : μ[S.kwRemFun hm hξ | m] =ᵐ[μ] 0 := by
  have h := S.condExp_kwRem hm (hξ.toLp ξ)
  rw [← S.toLp_kwRemFun hm hξ] at h
  exact (condExp_congr_ae (S.memLp_kwRemFun hm hξ).coeFn_toLp).symm.trans h

end L2IncrementStep

end APosteriori.OneStep
