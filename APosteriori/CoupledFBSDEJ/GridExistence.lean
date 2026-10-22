/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridStabilityB
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Star.Real

/-!
# The levels of the continuation iteration

Discrete existence by continuation (Lemma A.2, Proposition 3.7) iterates the continuation step
along the levels `min 1 (n κ)` of the homotopy. The levels start at `0`, lie in `[0, 1]`, grow by
at most `κ` per step and equal `1` once `n κ ≥ 1`; the step `κ⋆ = (1 + A)⁻¹` satisfies
`κ⋆² A < 1`.

## Main definitions

* `APosteriori.CoupledFBSDEJ.level` — the level `min 1 (n κ)` of the iteration.

## Main statements

* `level_zero`, `level_nonneg`, `level_le_one`, `level_eq_one` — the range of the levels.
* `level_succ_sub_nonneg`, `level_succ_sub_le` — consecutive levels differ by a number in
  `[0, κ]`.
* `step_sq_mul_lt_one` — `κ⋆² A < 1` for `κ⋆ = (1 + A)⁻¹`.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {N d : ℕ}

/-! ### The iteration of the continuation step: existence (Proposition 3.7) -/

section Existence

/-- The levels `min 1 (n κ)` of the iteration. -/
noncomputable def level (κ : ℝ) (n : ℕ) : ℝ := min 1 (n * κ)

omit [IsProbabilityMeasure μ] in
/-- The continuation starts at level `0`. -/
theorem level_zero (κ : ℝ) : level κ 0 = 0 := by simp [level]

omit [IsProbabilityMeasure μ] in
/-- The levels are nonnegative. -/
theorem level_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) : 0 ≤ level κ n :=
  le_min zero_le_one (by positivity)

omit [IsProbabilityMeasure μ] in
/-- The levels are at most `1`. -/
theorem level_le_one (κ : ℝ) (n : ℕ) : level κ n ≤ 1 := min_le_left _ _

omit [IsProbabilityMeasure μ] in
/-- The levels increase. -/
theorem level_succ_sub_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) : 0 ≤ level κ (n + 1) - level κ n := by
  unfold level
  have : (n : ℝ) * κ ≤ ((n + 1 : ℕ) : ℝ) * κ := by push_cast; nlinarith
  exact sub_nonneg.mpr (min_le_min le_rfl this)

omit [IsProbabilityMeasure μ] in
/-- Successive levels differ by at most `κ`. -/
theorem level_succ_sub_le {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) : level κ (n + 1) - level κ n ≤ κ := by
  unfold level
  push_cast
  rcases le_or_gt 1 ((n : ℝ) * κ) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]; simp only [sub_self]; exact hκ
  · rw [min_eq_right h.le]
    have : min 1 (((n : ℝ) + 1) * κ) ≤ ((n : ℝ) + 1) * κ := min_le_right _ _
    linarith

omit [IsProbabilityMeasure μ] in
/-- The level is `1` once `n κ ≥ 1`. -/
theorem level_eq_one {κ : ℝ} {n : ℕ} (h : 1 ≤ (n : ℝ) * κ) : level κ n = 1 := min_eq_left h

/-- The step `κ⋆ = (1 + A)⁻¹` satisfies `κ⋆² A < 1`. -/
theorem step_sq_mul_lt_one {A : ℝ} (hA : 0 ≤ A) : ((1 + A)⁻¹) ^ 2 * A < 1 := by
  have h : 0 < 1 + A := by linarith
  rw [inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one]
  nlinarith

end Existence

end APosteriori.CoupledFBSDEJ
