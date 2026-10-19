/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.Spec.RemD4Printed
import Dissertation.Aposteriori.BenchmarkContRate

/-!
# The smallest eigenvalue of the scalar dissipation matrix

At `G = 1`, `ā = c̄ = 0.2` and `β₁ = β₂ = β` the smallest eigenvalue of the `2 × 2` dissipation
matrix of Remark D.2 is `λ_min = β + (1 − √2)/10`, and `1.4 < √2 < 1.42`.

## Main statements

* `benchLambdaMin_scalar_beta` — `λ_min = β + (1 − √2)/10`.
* `sqrt_two_bounds` — `1.4 < √2 < 1.42`.
-/

namespace Dissertation.Aposteriori

open Dissertation.Aposteriori.Spec Dissertation.WellPosedness.System

/-- `λ_min = β + (1 − √2)/10` at `G = 1`, `ā = c̄ = 0.2`, `β₁ = β₂ = β`. -/
theorem benchLambdaMin_scalar_beta (β : ℝ) :
    benchLambdaMin (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) β β
      = β + (1 - Real.sqrt 2) / 10 := by
  have hs : sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := sMin_one
  have h2 : Real.sqrt (2 / 25) = Real.sqrt 2 / 5 := by
    rw [Real.sqrt_div' 2 (by norm_num : (0 : ℝ) ≤ 25),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold benchLambdaMin lambdaMin2
  rw [hs, show (β + 1 / 5 - β) ^ 2 + 4 * (-((1 / 5 : ℝ) * Real.sqrt ((1 ^ 2)⁻¹) / 2)) ^ 2
    = 2 / 25 by simp; norm_num, h2]
  ring

/-- `1.4 < √2 < 1.42`. -/
theorem sqrt_two_bounds : (1.4 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.42 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

end Dissertation.Aposteriori
