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

* `APosteriori.Acceptance.rem_fulllaw_dissipation_schur` — Remark D.2, the Schur reduction: the
  `(Z, U)` block is positive definite, and the matrix and its Schur complement are positive
  definite under the same condition.
* `APosteriori.Acceptance.rem_fulllaw_dissipation_min_corr` — the smallest eigenvalue is
  `(38 − √17) / 40`, above `0.84`.
* `APosteriori.Acceptance.rem_fulllaw_dissipation_spectrum` — the characteristic polynomial is
  `(X − 1)² (X − (38 − √17) / 40) (X − (38 + √17) / 40)`.
-/

namespace APosteriori.Acceptance
open APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ.Dissipation
open APosteriori (fulllawDissipation_posDef_iff fulllawDissipation_table6
  posDef_two_iff_sylvester)

/-- Remark D.2, the Schur reduction. -/
theorem rem_fulllaw_dissipation_schur : APosteriori.PaperSpec.rem_fulllaw_dissipation_schur := by
  intro β₁ β₂ νE cG lX lY lZ lU hβ₁ hνE hcG
  simp only [neg_mul]
  refine ⟨?_, ?_, ?_⟩
  · have e : (!![β₁, 0; 0, β₁ * νE] : Matrix (Fin 2) (Fin 2) ℝ)
        = !![β₁, -0 / 2; -0 / 2, β₁ * νE] := by
      simp
    have h : (0 : ℝ) < β₁ * (β₁ * νE) := by positivity
    rw [e, posDef_two_iff_sylvester]
    exact ⟨hβ₁, by simpa using h⟩
  · rw [fulllawDissipation_posDef_iff β₁ β₂ νE cG lX lY lZ lU hβ₁ hνE hcG,
      posDef_two_iff_sylvester, mul_pow, Real.sq_sqrt hcG, schur2]
  · rw [posDef_two_iff_sylvester, mul_pow, Real.sq_sqrt hcG]

/-- The hypotheses of the Schur reduction hold at the parameters of §6.1.2. -/
theorem rem_fulllaw_dissipation_schur_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 :=
  ⟨one_pos, one_pos, zero_le_one⟩

/-- Remark D.2 at the parameters of §6.1.2, with the exact value. -/
theorem rem_fulllaw_dissipation_min_corr : APosteriori.PaperSpec.rem_fulllaw_dissipation_min_corr :=
    by
  refine ⟨?_, ?_⟩
  · rw [fulllawDissipation_table6]
    exact isLeast_spectrum_table6
  · have := table6Min_bounds.1
    unfold table6Min at this
    norm_num
    linarith

/-- Remark D.2 at the parameters of §6.1.2, the spectrum with multiplicities. -/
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
