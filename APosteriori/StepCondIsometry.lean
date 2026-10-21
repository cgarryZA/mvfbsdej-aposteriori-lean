/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.L2IncrementExtension

/-!
# The conditional isometry of a local increment step

Let `I` be an `L²` increment step from the σ-algebra `m` to `m'` with step size `τ`, on
square-integrable `m`-measurable integrands with values in a real inner product space `H`. The
step is *local* if it commutes with multiplication by the indicators of the events of `m`:
`I (1_B · U) = 1_B · I U` for `B ∈ m`.

For a local step the isometry `⟪I U, I V⟫ = τ ⟪U, V⟫` localises to every event of `m`, and
therefore holds conditionally: `𝔼[I U · I V | m] = τ ⟪U, V⟫`. Likewise a square-integrable `ξ`
is orthogonal to every increment `I U` if and only if it is conditionally orthogonal to every
increment, `𝔼[I U · ξ | m] = 0`: the event `B ∈ m` is absorbed into the integrand.

## Main definitions

* `L2IncrementStep.IsLocal` — the step commutes with the indicators of the events of `m`.

## Main statements

* `L2IncrementStep.IsLocal.setIntegral_I_mul_I` — `∫_B I U · I V = τ ∫_B ⟪U, V⟫` for `B ∈ m`.
* `L2IncrementStep.IsLocal.condExp_I_mul_I` — `𝔼[I U · I V | m] = τ ⟪U, V⟫`.
* `L2IncrementStep.IsLocal.forall_inner_I_eq_zero_iff` — orthogonality to every increment is
  conditional orthogonality to every increment.
* `condExp_eq_zero_iff_forall_setIntegral_eq_zero` — `𝔼[f | m] = 0` if and only if `f`
  integrates to zero over every event of `m`.
-/

namespace APosteriori.OneStep
open APosteriori

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **An integrable variable has conditional expectation zero if and only if it integrates to
zero over every event of the conditioning σ-algebra.** -/
theorem condExp_eq_zero_iff_forall_setIntegral_eq_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] {f : Ω → ℝ} (hf : Integrable f μ) :
    μ[f | m] =ᵐ[μ] 0 ↔ ∀ B, MeasurableSet[m] B → ∫ ω in B, f ω ∂μ = 0 := by
  constructor
  · intro h B hB
    rw [← setIntegral_condExp hm hf hB, setIntegral_congr_ae (hm B hB) (h.mono fun ω hω _ => hω)]
    simp
  · intro h
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun _ _ _ => integrableOn_zero)
      (fun B hB _ => ?_) aestronglyMeasurable_zero).symm
    rw [h B hB]
    simp

section Local

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m m' : MeasurableSpace Ω}
  {τ : ℝ}

namespace L2IncrementStep
open APosteriori

/-- The step is local: it commutes with multiplication by the indicator of every event of the
σ-algebra `m`, `I (1_B · U) = 1_B · I U`. -/
def IsLocal (S : L2IncrementStep μ H m m' τ) (hm : m ≤ mΩ) : Prop :=
  ∀ (B : Set Ω) (hB : MeasurableSet[m] B) (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ),
    S.I (indicatorLpMeas hm hB U) = indicatorL2 (hm B hB) (S.I U)

variable {S : L2IncrementStep μ H m m' τ} {hm : m ≤ mΩ}

/-- The pairing of `1_B · f` with `g` in `L²` is the integral of `f g` over `B`. -/
theorem inner_indicatorL2_eq_setIntegral {B : Set Ω} (hB : MeasurableSet[mΩ] B)
    (f g : Lp ℝ 2 μ) :
    inner ℝ (indicatorL2 hB f) g = ∫ ω in B, (f : Ω → ℝ) ω * (g : Ω → ℝ) ω ∂μ := by
  rw [L2.inner_def, ← integral_indicator hB]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorL2 hB f] with ω h
  rw [h]
  by_cases hω : ω ∈ B
  · simp only [Set.indicator_of_mem hω, RCLike.inner_apply, conj_trivial, mul_comm]
  · simp only [Set.indicator_of_notMem hω, inner_zero_left]

/-- **The localised isometry**: for a local step and `B ∈ m`,
`∫_B I U · I V = τ ∫_B ⟪U, V⟫`. -/
theorem IsLocal.setIntegral_I_mul_I (hS : S.IsLocal hm) {B : Set Ω} (hB : MeasurableSet[m] B)
    (U V : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) :
    ∫ ω in B, (S.I U : Ω → ℝ) ω * (S.I V : Ω → ℝ) ω ∂μ
      = τ * ∫ ω in B, inner ℝ ((U : Lp H 2 μ) ω) ((V : Lp H 2 μ) ω) ∂μ := by
  have h1 : inner ℝ (S.I (indicatorLpMeas hm hB U)) (S.I V)
      = ∫ ω in B, (S.I U : Ω → ℝ) ω * (S.I V : Ω → ℝ) ω ∂μ := by
    rw [hS B hB U, inner_indicatorL2_eq_setIntegral]
  have h2 : inner ℝ (indicatorLpMeas hm hB U) V
      = ∫ ω in B, inner ℝ ((U : Lp H 2 μ) ω) ((V : Lp H 2 μ) ω) ∂μ := by
    rw [Submodule.coe_inner, coe_indicatorLpMeas, L2.inner_def, ← integral_indicator (hm B hB)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_indicatorL2 (hm B hB) (U : Lp H 2 μ)] with ω h
    rw [h]
    by_cases hω : ω ∈ B
    · simp only [Set.indicator_of_mem hω]
    · simp only [Set.indicator_of_notMem hω, inner_zero_left]
  rw [← h1, S.inner_I_I, h2]

/-- **The conditional isometry of a local step**: `𝔼[I U · I V | m] = τ ⟪U, V⟫` for
square-integrable `m`-measurable integrands `U` and `V`. -/
theorem IsLocal.condExp_I_mul_I_lpMeas [IsFiniteMeasure μ] (hS : S.IsLocal hm)
    (U V : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) :
    μ[fun ω => (S.I U : Ω → ℝ) ω * (S.I V : Ω → ℝ) ω | m]
      =ᵐ[μ] fun ω => τ * inner ℝ ((U : Lp H 2 μ) ω) ((V : Lp H 2 μ) ω) := by
  have hf : Integrable (fun ω => (S.I U : Ω → ℝ) ω * (S.I V : Ω → ℝ) ω) μ :=
    (Lp.memLp (S.I U)).integrable_mul (Lp.memLp (S.I V))
  have hg : Integrable (fun ω => τ * inner ℝ ((U : Lp H 2 μ) ω) ((V : Lp H 2 μ) ω)) μ :=
    (L2.integrable_inner (𝕜 := ℝ) (U : Lp H 2 μ) (V : Lp H 2 μ)).const_mul τ
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun _ _ _ => hg.integrableOn)
    (fun B hB _ => ?_) ?_).symm
  · rw [hS.setIntegral_I_mul_I hB U V, integral_const_mul]
  · exact ((lpMeas.aestronglyMeasurable U).inner (lpMeas.aestronglyMeasurable V)).const_mul τ

/-- **The conditional isometry of a local step, for functions**: for square-integrable
`m`-strongly measurable `U` and `V`, `𝔼[I U · I V | m] = τ ⟪U, V⟫` almost everywhere. -/
theorem IsLocal.condExp_I_mul_I [IsFiniteMeasure μ] (hS : S.IsLocal hm) {U V : Ω → H}
    (hU : MemLp U 2 μ) (hUm : StronglyMeasurable[m] U) (hV : MemLp V 2 μ)
    (hVm : StronglyMeasurable[m] V) :
    μ[fun ω => (S.I (toLpMeas m hU hUm) : Ω → ℝ) ω * (S.I (toLpMeas m hV hVm) : Ω → ℝ) ω | m]
      =ᵐ[μ] fun ω => τ * inner ℝ (U ω) (V ω) := by
  filter_upwards [hS.condExp_I_mul_I_lpMeas (toLpMeas m hU hUm) (toLpMeas m hV hVm),
    hU.coeFn_toLp, hV.coeFn_toLp] with ω h h1 h2
  rw [h, coe_toLpMeas, coe_toLpMeas, h1, h2]

/-- **Orthogonality to every increment is conditional orthogonality to every increment**: for a
local step and a square-integrable `ξ`, `⟪I U, ξ⟫ = 0` for every `U` if and only if
`𝔼[I U · ξ | m] = 0` for every `U`. -/
theorem IsLocal.forall_inner_I_eq_zero_iff [IsFiniteMeasure μ] (hS : S.IsLocal hm) {ξ : Ω → ℝ}
    (hξ : MemLp ξ 2 μ) :
    (∀ U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ, inner ℝ (S.I U) (hξ.toLp ξ) = 0)
      ↔ ∀ U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ,
        μ[fun ω => (S.I U : Ω → ℝ) ω * ξ ω | m] =ᵐ[μ] 0 := by
  have hint : ∀ U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ,
      Integrable (fun ω => (S.I U : Ω → ℝ) ω * ξ ω) μ := fun U =>
    (Lp.memLp (S.I U)).integrable_mul hξ
  have hinner : ∀ U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ,
      inner ℝ (S.I U) (hξ.toLp ξ) = ∫ ω, (S.I U : Ω → ℝ) ω * ξ ω ∂μ := fun U => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hξ.coeFn_toLp] with ω h
    rw [h, RCLike.inner_apply, conj_trivial, mul_comm]
  constructor
  · intro h U
    refine (condExp_eq_zero_iff_forall_setIntegral_eq_zero hm (hint U)).mpr fun B hB => ?_
    have e := h (indicatorLpMeas hm hB U)
    rw [hS B hB U, inner_indicatorL2_eq_setIntegral] at e
    refine (setIntegral_congr_ae (hm B hB) ?_).trans e
    filter_upwards [hξ.coeFn_toLp] with ω h _
    rw [h]
  · intro h U
    rw [hinner U, ← integral_condExp hm, integral_congr_ae (h U)]
    simp

end L2IncrementStep

end Local

end APosteriori.OneStep
