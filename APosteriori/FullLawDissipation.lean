/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppD
import APosteriori.CoupledFBSDEJ.Dissipation

/-!
# The dissipation matrix of the full-tuple-law benchmark

The dissipation matrix of Remark D.2 is the matrix `CoupledFBSDEJ.Dissipation.mat4` with
`g = √c_G`; its value at the parameters printed in §6.1.2. For `β₁, ν(E) > 0` it is positive
definite exactly when `β₂ > 0` and `β₂ [β₁ − λ_Y − (λ_Z² + λ_U² ν(E)) / (4 β₁)] > λ_X² c_G / 4`,
Sylvester's criterion for its `2 × 2` Schur complement.

## Main statements

* `posDef_two_iff_sylvester` — Sylvester's criterion for a symmetric `2 × 2` matrix.
* `fulllawDissipation_eq_mat4` — the printed matrix is `CoupledFBSDEJ.Dissipation.mat4` with
  `g = √c_G`.
* `fulllawDissipation_posDef_iff` — the positivity criterion of the printed matrix.
* `fulllawDissipation_table6` — the matrix at the parameters printed in §6.1.2.
-/

namespace APosteriori
open APosteriori

open APosteriori.CoupledFBSDEJ.Dissipation

/-- The printed matrix is `mat4` with `g = √c_G`. -/
theorem fulllawDissipation_eq_mat4 (β₁ β₂ νE cG lX lY lZ lU : ℝ) :
    APosteriori.PaperSpec.fulllawDissipation β₁ β₂ νE cG lX lY lZ lU
      = mat4 β₁ β₂ νE (Real.sqrt cG) lX lY lZ lU := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [APosteriori.PaperSpec.fulllawDissipation, mat4] <;> ring

/-- **Sylvester's criterion in dimension two**: the symmetric matrix `[[a, −b/2], [−b/2, c]]` is
positive definite exactly when `a > 0` and `b² / 4 < a c`. -/
theorem posDef_two_iff_sylvester (a b c : ℝ) :
    (!![a, -b / 2; -b / 2, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef ↔ 0 < a ∧ b ^ 2 / 4 < a * c := by
  rw [posDef_two_iff]
  constructor
  · intro h
    have ha : 0 < a := by simpa using h 1 0 (Or.inl one_ne_zero)
    have hv := h b (2 * a) (Or.inr (mul_ne_zero two_ne_zero ha.ne'))
    exact ⟨ha, by nlinarith⟩
  · rintro ⟨ha, hd⟩ x y hxy
    have key : a * (a * x ^ 2 - b * x * y + c * y ^ 2)
        = (a * x - b * y / 2) ^ 2 + (a * c - b ^ 2 / 4) * y ^ 2 := by ring
    have hpos : 0 < (a * x - b * y / 2) ^ 2 + (a * c - b ^ 2 / 4) * y ^ 2 := by
      rcases eq_or_ne y 0 with hy | hy
      · have hx : x ≠ 0 := hxy.resolve_right (not_not.2 hy)
        have : 0 < (a * x) ^ 2 := lt_of_le_of_ne (sq_nonneg _)
          (Ne.symm (pow_ne_zero 2 (mul_ne_zero ha.ne' hx)))
        subst hy
        nlinarith [this]
      · have hy2 : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hy))
        have h1 : 0 < (a * c - b ^ 2 / 4) * y ^ 2 := mul_pos (by linarith) hy2
        have h2 := sq_nonneg (a * x - b * y / 2)
        linarith
    have hmul : 0 < a * (a * x ^ 2 - b * x * y + c * y ^ 2) := by
      rw [key]
      exact hpos
    exact pos_of_mul_pos_right hmul ha.le

/-- **Remark D.2, the Schur reduction.** For `β₁, ν(E) > 0` and `c_G ≥ 0` the dissipation matrix
is positive definite exactly when `β₂ > 0` and
`λ_X² c_G / 4 < β₂ [(β₁ − λ_Y) − (λ_Z² + λ_U² ν(E)) / (4 β₁)]`. -/
theorem fulllawDissipation_posDef_iff (β₁ β₂ νE cG lX lY lZ lU : ℝ) (hβ₁ : 0 < β₁)
    (hνE : 0 < νE) (hcG : 0 ≤ cG) :
    (APosteriori.PaperSpec.fulllawDissipation β₁ β₂ νE cG lX lY lZ lU).PosDef
      ↔ 0 < β₂ ∧ lX ^ 2 * cG / 4 < β₂ * schur2 β₁ νE lY lZ lU := by
  constructor
  · intro h
    have hβ₂ : 0 < β₂ := by
      simpa [APosteriori.PaperSpec.fulllawDissipation] using h.diag_pos (i := 0)
    rw [fulllawDissipation_eq_mat4, mat4_posDef_iff hβ₁ hβ₂ hνE, Real.sq_sqrt hcG] at h
    exact ⟨hβ₂, h⟩
  · rintro ⟨hβ₂, h⟩
    rw [fulllawDissipation_eq_mat4, mat4_posDef_iff hβ₁ hβ₂ hνE, Real.sq_sqrt hcG]
    exact h

/-- The matrix at the parameters printed in §6.1.2. -/
theorem fulllawDissipation_table6 :
    APosteriori.PaperSpec.fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06
      = mat4 1 1 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50) := by
  rw [fulllawDissipation_eq_mat4, Real.sqrt_one]
  norm_num

end APosteriori
