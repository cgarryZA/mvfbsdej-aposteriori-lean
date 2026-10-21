/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppD
import APosteriori.FullLawDissipation

/-!
# Appendix D of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.rem_fulllaw_dissipation_schur` — Remark D.3, the Schur reduction.
* `APosteriori.Acceptance.rem_fulllaw_dissipation_min_corr` — the smallest eigenvalue is
  `(38 − √17) / 40`, above `0.84`.
* `APosteriori.Acceptance.rem_fulllaw_dissipation_spectrum` — the characteristic polynomial is
  `(X − 1)² (X − (38 − √17) / 40) (X − (38 + √17) / 40)`.
-/

namespace APosteriori.Acceptance
open APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ.Dissipation
open APosteriori (fulllawDissipation_eq_mat4 fulllawDissipation_table6)

/-- Remark D.3, the Schur reduction. -/
theorem rem_fulllaw_dissipation_schur : APosteriori.PaperSpec.rem_fulllaw_dissipation_schur := by
  intro β₁ β₂ νE cG lX lY lZ lU hβ₁ hβ₂ hνE hcG
  rw [fulllawDissipation_eq_mat4, mat4_posDef_iff hβ₁ hβ₂ hνE, Real.sq_sqrt hcG, schur2]

/-- The hypotheses of the Schur reduction hold at the parameters of Table 6. -/
theorem rem_fulllaw_dissipation_schur_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 :=
  ⟨one_pos, one_pos, one_pos, zero_le_one⟩

/-- Remark D.3 at the parameters of Table 6, with the exact value. -/
theorem rem_fulllaw_dissipation_min_corr : APosteriori.PaperSpec.rem_fulllaw_dissipation_min_corr :=
    by
  refine ⟨?_, ?_⟩
  · rw [fulllawDissipation_table6]
    exact isLeast_spectrum_table6
  · have := table6Min_bounds.1
    unfold table6Min at this
    norm_num
    linarith

/-- Remark D.3 at the parameters of Table 6, the spectrum with multiplicities. -/
theorem rem_fulllaw_dissipation_spectrum : APosteriori.PaperSpec.rem_fulllaw_dissipation_spectrum :=
    by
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

end APosteriori.Acceptance
