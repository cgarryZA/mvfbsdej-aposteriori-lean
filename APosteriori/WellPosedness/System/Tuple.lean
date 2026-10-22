/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import MVFBSDEJ.WellPosedness.Assumptions
import MVFBSDEJ.WellPosedness.System.Tuple

/-!
# The tuple space of the well-posedness paper: further results

Results on the objects of `MVFBSDEJ.WellPosedness.System.Tuple` that this paper uses.

## Main statements

* `System.enorm_euclidean_sq` — `L²(ν.
* `System.inner_fin_one` — the inner product on `ℝ¹` is the product of the coordinates.
* `System.norm_fin_one` — the norm on `ℝ¹` is the absolute value of the coordinate.
* `System.norm_single_sub_single_sq` — distinct standard basis vectors are at squared distance `2`.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace APosteriori.WellPosedness.System
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

variable {E : Type*} [MeasurableSpace E]

section Euclidean

variable {ι : Type*} [Fintype ι]

theorem enorm_euclidean_sq (x : EuclideanSpace ℝ ι) : ‖x‖ₑ ^ 2 = ∑ i, ‖x i‖ₑ ^ 2 := by
  have h := enorm_toLp_sq (ι := ι) (WithLp.ofLp x)
  simp only [WithLp.toLp_ofLp] at h
  rw [h]
  simp [enorm_eq_nnnorm]

/-- The inner product on `ℝ¹` is the product of the coordinates. -/
theorem inner_fin_one (a b : EuclideanSpace ℝ (Fin 1)) : inner ℝ a b = a 0 * b 0 := by
  simp [PiLp.inner_apply, mul_comm]

/-- The norm on `ℝ¹` is the absolute value of the coordinate. -/
theorem norm_fin_one (a : EuclideanSpace ℝ (Fin 1)) : ‖a‖ = |a 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

/-- Distinct standard basis vectors are at squared distance `2`. -/
theorem norm_single_sub_single_sq {d : ℕ} {i k : Fin d} (h : i ≠ k) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))
      - EuclideanSpace.single k 1‖ ^ 2 = 2 := by
  rw [@norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single,
    EuclideanSpace.inner_single_left, PiLp.single_apply, if_neg h]
  norm_num

end Euclidean

/-! ### The `L²(ν)` channel -/

section Marks

variable {ν : Measure E} {ι : Type*} [Fintype ι]

end Marks

/-! ### The tuple of the coordinate processes -/

section Processes

variable {Ω : Type*} {ν : Measure E} {n m d : ℕ}
  {X X' : Fin n → ℝ → Ω → ℝ} {Y Y' : Fin m → ℝ → Ω → ℝ}
  {Z Z' : Fin m → ℝ → Ω → Fin d → ℝ} {U U' : Fin m → ℝ → Ω → E → ℝ}

end Processes

end APosteriori.WellPosedness.System
