/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.AppDFloors
import Dissertation.Aposteriori.BenchmarkContRate

/-!
# Remark D.2 of the a-posteriori paper: proofs for the floors and the determinant condition

## Main statements

* `Dissertation.Acceptance.B.rem_direct_benchmark_mono_floors` — `0.95, 1.95, 0.25` are
  two-decimal lower bounds of `λ_min = β + (1 − √2)/10` at `β = 1, 2, 0.3`.
* `Dissertation.Acceptance.B.rem_direct_benchmark_mono_tightens` — the determinant condition
  tightens as `c_G` grows, and `rem_direct_benchmark_mono_tightens_hypotheses` — its hypotheses
  hold at the scalar base setting with `c_G = 1 < c_G' = 2`.
-/

namespace Dissertation.Acceptance.B

open Dissertation.Aposteriori Dissertation.Aposteriori.Spec Dissertation.WellPosedness.System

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

/-- Remark D.2, the computed floors are two-decimal lower bounds of `λ_min`. -/
theorem rem_direct_benchmark_mono_floors : PaperSpec.B.rem_direct_benchmark_mono_floors := by
  obtain ⟨hl, hu⟩ := sqrt_two_bounds
  unfold PaperSpec.B.rem_direct_benchmark_mono_floors
  dsimp only
  rw [benchLambdaMin_scalar_beta, benchLambdaMin_scalar_beta, benchLambdaMin_scalar_beta]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Remark D.2, the determinant condition tightens as `c_G` grows. -/
theorem rem_direct_benchmark_mono_tightens : PaperSpec.B.rem_direct_benchmark_mono_tightens := by
  intro β₁ β₂ abar cbar cG cG'
  refine ⟨fun hle h => lt_of_le_of_lt ?_ h, fun ha hlt => ?_⟩
  · have : abar ^ 2 * cG ≤ abar ^ 2 * cG' := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    linarith
  · have : abar ^ 2 * cG < abar ^ 2 * cG' :=
      mul_lt_mul_of_pos_left hlt (pow_pos (abs_pos.mpr ha) 2 |>.trans_eq (sq_abs abar))
    linarith

/-- **The hypotheses of the tightening statement hold** at the scalar base setting
`β₁ = β₂ = 1`, `ā = c̄ = 0.2`, with `c_G = 1 < c_G' = 2`, where the condition holds at `c_G'`. -/
theorem rem_direct_benchmark_mono_tightens_hypotheses :
    (1 : ℝ) ≤ 2 ∧ (1 / 5 : ℝ) ^ 2 * 2 / 4 < (1 + 1 / 5) * 1 ∧ (1 / 5 : ℝ) ≠ 0 ∧ (1 : ℝ) < 2 := by
  norm_num

end Dissertation.Acceptance.B
