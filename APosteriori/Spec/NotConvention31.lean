/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.Remark32
import MVFBSDEJ.WellPosedness.Spec.Examples

/-!
# The midpoint of the horizon

The singleton `{T/2}` is Lebesgue-null, so almost every time of `[0, T]` differs from `T/2`. On
the uniform grid with an even number `2k ≥ 2` of steps, `T/2` is the node `t_k`.

## Main statements

* `ae_ne_half` — almost every time of `[0, T]` differs from `T/2`.
* `gridPt_two_mul_self` — `T/2` is the node `t_k` of the grid with `2k` steps.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law Matrix

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
        APosteriori.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec

/-! ### A null time -/

section Holds

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} {β₁ β₂ : ℝ}
  {σc : EuclideanSpace ℝ (Fin 1 × Fin d)} {hc : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
  {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- Almost every time of `[0, T]` differs from `T/2`. -/
theorem ae_ne_half : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), t ≠ T / 2 := by
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
    (Real.volume_singleton (a := T / 2)))] with t ht
  exact ht

end Holds

/-! ### The midpoint as a grid node -/

section Fails

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} {β₁ β₂ : ℝ}
  {σc : EuclideanSpace ℝ (Fin 1 × Fin d)} {hc : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
  {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- The node `t_k` of the uniform grid with `2k` steps is `T/2`, for `k ≥ 1`. -/
theorem gridPt_two_mul_self {k : ℕ} (hk : 0 < k) (T : ℝ) : gridPt T (2 * k) k = T / 2 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [gridPt, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

end Fails

end APosteriori.Spec
