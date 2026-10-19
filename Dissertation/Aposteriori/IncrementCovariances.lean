/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.Def33

/-!
# The conditional covariances of the jump increments

Over the enlarged filtration `ℱ = enlJoint 𝒢₀ D h𝒢₀` of a Lévy driver `D = (W, N)`, along the
uniform grid `tᵢ = iτ`, write `Eᵢ[·] = 𝔼[· | ℱ_{tᵢ}]`, `ΔWᵢʲ = Wʲ_{tᵢ₊₁} − Wʲ_{tᵢ}` and `∫ a ΔÑᵢ`
for the compensated integral over the cell `(tᵢ, tᵢ₊₁]` of a square-integrable random mark
profile `a : Ω → L²(ν)` measurable at `tᵢ`. The increment step of the grid drivers is local, so
its isometry holds conditionally, and the jump increments have the conditional covariances

* `Eᵢ[ΔWᵢʲ ∫ a ΔÑᵢ] = 0`;
* `Eᵢ[∫ a ΔÑᵢ ∫ a' ΔÑᵢ] = τ ∫ a a' dν`.

## Main statements

* `condExp_gridDW_mul_gridJump` — `Eᵢ[ΔWᵢʲ ∫ a ΔÑᵢ] = 0`.
* `condExp_gridJump_mul_gridJump` — `Eᵢ[∫ a ΔÑᵢ ∫ a' ΔÑᵢ] = τ ∫ a a' dν`.
-/

open MeasureTheory ProbabilityTheory

namespace Dissertation.Aposteriori

open LevyStochCalc LevyStochCalc.Driver Dissertation.CoupledFBSDEJ Dissertation.OneStep
  Dissertation.WellPosedness.Enlarged

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [SigmaFinite ν] {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {τ : ℝ} (hτ : 0 < τ) {n : ℕ}

/-- **`Eᵢ[ΔWᵢʲ ∫ a ΔÑᵢ] = 0`**: the Brownian increments are conditionally orthogonal to the
compensated integrals of the square-integrable random mark profiles measurable at `tᵢ`. -/
theorem condExp_gridDW_mul_gridJump (i : Fin n) (j : Fin d) {a : Ω → Lp ℝ 2 ν}
    (ha : MemLp a 2 P) (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a) :
    P[fun ω => gridDW D τ i j ω * gridJump D h𝒢₀ hind₀ hτ i ha ham ω |
        enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] =ᵐ[P] 0 := by
  have h := (isLocal_levyL2GridDriversEnl_step D h𝒢₀ hind₀ hτ i).condExp_I_mul_I
    (memLp_const (brownianUnit ν j)) stronglyMeasurable_const
    ((jumpIntegrand d ν).toContinuousLinearMap.comp_memLp' ha)
    ((jumpIntegrand d ν).continuous.comp_stronglyMeasurable ham)
  rw [gridJump_eq]
  refine (condExp_congr_ae ?_).trans (h.trans ?_)
  · filter_upwards [gridDW_ae_eq_I D h𝒢₀ hind₀ hτ i j] with ω h1
    rw [h1]
  · filter_upwards with ω
    simp [brownianUnit, WithLp.prod_inner_apply]

/-- **`Eᵢ[∫ a ΔÑᵢ ∫ a' ΔÑᵢ] = τ ∫ a a' dν`**: the conditional covariance of the compensated
integrals of two square-integrable random mark profiles measurable at `tᵢ`. -/
theorem condExp_gridJump_mul_gridJump (i : Fin n) {a a' : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P)
    (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a) (ha' : MemLp a' 2 P)
    (ham' : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a') :
    P[fun ω => gridJump D h𝒢₀ hind₀ hτ i ha ham ω * gridJump D h𝒢₀ hind₀ hτ i ha' ham' ω |
        enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] =ᵐ[P] fun ω => τ * ∫ e, a ω e * a' ω e ∂ν := by
  have h := (isLocal_levyL2GridDriversEnl_step D h𝒢₀ hind₀ hτ i).condExp_I_mul_I
    ((jumpIntegrand d ν).toContinuousLinearMap.comp_memLp' ha)
    ((jumpIntegrand d ν).continuous.comp_stronglyMeasurable ham)
    ((jumpIntegrand d ν).toContinuousLinearMap.comp_memLp' ha')
    ((jumpIntegrand d ν).continuous.comp_stronglyMeasurable ham')
  rw [gridJump_eq, gridJump_eq]
  refine h.trans (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Function.comp_apply, LinearIsometry.coe_toContinuousLinearMap, jumpIntegrand_apply,
    WithLp.prod_inner_apply, inner_zero_left, zero_add, L2.inner_def, RCLike.inner_apply,
    conj_trivial]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
  ring

end Dissertation.Aposteriori
