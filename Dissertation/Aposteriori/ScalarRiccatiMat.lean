/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The matrix Riccati step at a scalar coupling

For `1 × 1` matrices and the coupling `G = 1`, the matrix Riccati step
`P ↦ (1 + c P Gᵀ)⁻¹ (P + d G)` of the linear benchmark of the a-posteriori paper, at `P = a • 1`,
is the scalar step `a ↦ (a + d) / (1 + c a)`, and the feedback matrix `(1 + c P Gᵀ)⁻¹ B` is
`(1 + c a)⁻¹ B`, whenever `1 + c a ≠ 0`.

## Main statements

* `inv_one_add_smul_scalar_mul` — `(1 + c (a • 1) 1ᵀ)⁻¹ B = (1 + c a)⁻¹ • B`.
* `riccati_step_scalar` — `(1 + c (a • 1) 1ᵀ)⁻¹ (a • 1 + d • 1) = ((a + d) / (1 + c a)) • 1`.
-/

namespace Dissertation.Aposteriori

/-- `(1 + c (a • 1) 1ᵀ)⁻¹ B = (1 + c a)⁻¹ • B` for `1 × 1` matrices with `1 + c a ≠ 0`. -/
theorem inv_one_add_smul_scalar_mul {a c : ℝ} (h : 1 + c * a ≠ 0)
    (B : Matrix (Fin 1) (Fin 1) ℝ) :
    (1 + c • ((a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose))⁻¹
      * B = (1 + c * a)⁻¹ • B := by
  have hM : (1 : Matrix (Fin 1) (Fin 1) ℝ)
      + c • ((a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)
      = (1 + c * a) • 1 := by
    rw [Matrix.transpose_one, Matrix.mul_one, smul_smul, add_smul, one_smul]
  have hinv : ((1 + c * a)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * ((1 + c * a) • 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ h, one_smul]
  rw [hM, Matrix.inv_eq_left_inv hinv, Matrix.smul_mul, Matrix.one_mul]

/-- **The scalar Riccati step**: `(1 + c (a • 1) 1ᵀ)⁻¹ (a • 1 + d • 1) = ((a + d) / (1 + c a)) • 1`
for `1 × 1` matrices with `1 + c a ≠ 0`. -/
theorem riccati_step_scalar {a c d : ℝ} (h : 1 + c * a ≠ 0) :
    (1 + c • ((a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose))⁻¹
      * (a • 1 + d • 1) = ((a + d) / (1 + c * a)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [inv_one_add_smul_scalar_mul h, ← add_smul, smul_smul, inv_mul_eq_div]

end Dissertation.Aposteriori
