/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8Pinv
import APosteriori.PaperSpec.AppDAdmissibility

/-!
# §6.1.1 of the a-posteriori paper: instances of the projection `G⁺G`

The hypotheses of `APosteriori.PaperSpec.sec8_benchmark_pinv` (the four Penrose equations)
and of the last clause of `APosteriori.PaperSpec.sec8_benchmark_projector` (two states with
the same image under `G`) are met at the `m < n` rank-case matrix `G = (1 1/2)` of §7.1.2, with
distinct nonzero data.

## Main statements

* `APosteriori.Acceptance.sec8_benchmark_pinv_hypotheses` — `H = (4/5, 2/5)ᵀ` satisfies the
  Penrose equations of `G = (1 1/2)`.
* `APosteriori.Acceptance.sec8_benchmark_projector_hypotheses` — the states `(1, −2)` and `0`
  are distinct and have the same image under `G = (1 1/2)`.
-/

open scoped Matrix

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

/-- **The Penrose equations can be met at a nonzero rank-deficient matrix.** For the `m < n`
rank-case matrix `G = (1 1/2)`, the matrix `H = (4/5, 2/5)ᵀ ≠ 0` satisfies `G H G = G`,
`H G H = H`, `(G H)ᵀ = G H` and `(H G)ᵀ = H G`. -/
theorem sec8_benchmark_pinv_hypotheses :
    let G : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1 / 2]
    let H : Matrix (Fin 2) (Fin 1) ℝ := !![4 / 5; 2 / 5]
    H ≠ 0 ∧ G * H * G = G ∧ H * G * H = H ∧ (G * H)ᵀ = G * H ∧ (H * G)ᵀ = H * G := by
  intro G H
  refine ⟨fun h => ?_, ?_, ?_, ?_, ?_⟩
  · have := congrFun (congrFun h 0) 0
    norm_num [H] at this
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> norm_num

/-- **Two distinct states with the same image under `G` exist**: for the `m < n` rank-case
matrix `G = (1 1/2)`, the states `x = (1, −2) ≠ 0` and `y = 0` have `G x = G y`. -/
theorem sec8_benchmark_projector_hypotheses :
    let G : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1 / 2]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
    x ≠ 0 ∧ GX G x = GX G 0 := by
  intro G x
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [x] at this
  · rw [map_zero, GX_toLp]
    ext k
    fin_cases k
    simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end APosteriori.Acceptance
