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
`g = √c_G`; its value at the parameters of Table 5.

## Main statements

* `fulllawDissipation_eq_mat4` — the printed matrix is `CoupledFBSDEJ.Dissipation.mat4` with
  `g = √c_G`.
* `fulllawDissipation_table6` — the matrix at the parameters of Table 5.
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

/-- The matrix at the parameters of Table 5. -/
theorem fulllawDissipation_table6 :
    APosteriori.PaperSpec.fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06
      = mat4 1 1 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50) := by
  rw [fulllawDissipation_eq_mat4, Real.sqrt_one]
  norm_num

end APosteriori
