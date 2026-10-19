/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.AppD
import Dissertation.CoupledFBSDEJ.Dissipation

/-!
# Appendix D of the a-posteriori paper: proofs

## Main statements

* `Dissertation.Acceptance.B.rem_fulllaw_dissipation_schur` — Remark D.3, the Schur reduction.
* `Dissertation.Acceptance.B.rem_fulllaw_dissipation_min_corr` — the smallest eigenvalue is
  `(38 − √17) / 40`, above `0.84`.
* `Dissertation.Acceptance.B.rem_fulllaw_dissipation_spectrum` — the characteristic polynomial is
  `(X − 1)² (X − (38 − √17) / 40) (X − (38 + √17) / 40)`.
-/

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ.Dissipation

/-- The printed matrix is `mat4` with `g = √c_G`. -/
theorem fulllawDissipation_eq_mat4 (β₁ β₂ νE cG lX lY lZ lU : ℝ) :
    PaperSpec.B.fulllawDissipation β₁ β₂ νE cG lX lY lZ lU
      = mat4 β₁ β₂ νE (Real.sqrt cG) lX lY lZ lU := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PaperSpec.B.fulllawDissipation, mat4] <;> ring

/-- The matrix at the parameters of Table 6. -/
theorem fulllawDissipation_table6 :
    PaperSpec.B.fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06
      = mat4 1 1 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50) := by
  rw [fulllawDissipation_eq_mat4, Real.sqrt_one]
  norm_num

/-- Remark D.3, the Schur reduction. -/
theorem rem_fulllaw_dissipation_schur : PaperSpec.B.rem_fulllaw_dissipation_schur := by
  intro β₁ β₂ νE cG lX lY lZ lU hβ₁ hβ₂ hνE hcG
  rw [fulllawDissipation_eq_mat4, mat4_posDef_iff hβ₁ hβ₂ hνE, Real.sq_sqrt hcG, schur2]

/-- The hypotheses of the Schur reduction hold at the parameters of Table 6. -/
theorem rem_fulllaw_dissipation_schur_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 :=
  ⟨one_pos, one_pos, one_pos, zero_le_one⟩

/-- Remark D.3 at the parameters of Table 6, with the exact value. -/
theorem rem_fulllaw_dissipation_min_corr : PaperSpec.B.rem_fulllaw_dissipation_min_corr := by
  refine ⟨?_, ?_⟩
  · rw [fulllawDissipation_table6]
    exact isLeast_spectrum_table6
  · have := table6Min_bounds.1
    unfold table6Min at this
    norm_num
    linarith

/-- Remark D.3 at the parameters of Table 6, the spectrum with multiplicities. -/
theorem rem_fulllaw_dissipation_spectrum : PaperSpec.B.rem_fulllaw_dissipation_spectrum := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hlo : (4.123105622 : ℝ) < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 17 < 4.123105626 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨Polynomial.funext fun t => ?_, ?_, by linarith, by linarith⟩
  · rw [Matrix.eval_charpoly, fulllawDissipation_table6]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, mat4, Matrix.submatrix, Fin.succAbove,
      Matrix.scalar_apply, Matrix.diagonal_apply]
    linear_combination ((t - 1) ^ 2 / 1600) * h17
  · rw [abs_sub_lt_iff]
    constructor <;> linarith

end Dissertation.Acceptance.B
