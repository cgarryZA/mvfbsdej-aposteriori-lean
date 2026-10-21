/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppDFloors
import APosteriori.BenchmarkFloors

/-!
# Remark D.2 of the a-posteriori paper: proofs for the floors and the determinant condition

## Main statements

* `APosteriori.Acceptance.rem_direct_benchmark_mono_floors` — `0.95, 1.95, 0.25` are
  two-decimal lower bounds of `λ_min = β + (1 − √2)/10` at `β = 1, 2, 0.3`.
* `APosteriori.Acceptance.rem_direct_benchmark_mono_tightens` — the determinant condition
  tightens as `c_G` grows, and `rem_direct_benchmark_mono_tightens_hypotheses` — its hypotheses
  hold at the scalar base setting with `c_G = 1 < c_G' = 2`.
-/

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori APosteriori.Spec MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

/-- Remark D.2, the computed floors are two-decimal lower bounds of `λ_min`. -/
theorem rem_direct_benchmark_mono_floors : APosteriori.PaperSpec.rem_direct_benchmark_mono_floors :=
    by
  obtain ⟨hl, hu⟩ := sqrt_two_bounds
  unfold APosteriori.PaperSpec.rem_direct_benchmark_mono_floors
  dsimp only
  rw [benchLambdaMin_scalar_beta, benchLambdaMin_scalar_beta, benchLambdaMin_scalar_beta]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Remark D.2, the determinant condition tightens as `c_G` grows. -/
theorem rem_direct_benchmark_mono_tightens :
    APosteriori.PaperSpec.rem_direct_benchmark_mono_tightens := by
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

end APosteriori.Acceptance
