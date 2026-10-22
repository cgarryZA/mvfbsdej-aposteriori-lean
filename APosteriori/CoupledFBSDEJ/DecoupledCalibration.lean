/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridStochasticInputs

/-!
# Powers of `1 + x` and the exponential

For `x ≥ 0` and `n : ℕ`, `(1 + x)ⁿ ≤ exp(n x)`. On a grid of `N` cells of width `τ` this bounds a
discrete Grönwall factor `(1 + G τ)ᴺ` by `exp(G T)` on the horizon `T = N τ`.

## Main statements

* `APosteriori.CoupledFBSDEJ.pow_one_add_le_exp_mul` — `(1 + x)ⁿ ≤ exp(n x)` for `x ≥ 0`.
-/

open MeasureTheory ProbabilityTheory APosteriori.OneStep

namespace APosteriori.CoupledFBSDEJ
open APosteriori

variable {N : ℕ}

section Constants

variable {C L ε τ : ℝ}

/-- A power of `1 + x` at a nonnegative `x` is at most the exponential of the product.
-/
theorem pow_one_add_le_exp_mul {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp (n * x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc (1 + x) ^ n ≤ Real.exp x ^ n := by gcongr
    _ = Real.exp (n * x) := (Real.exp_nat_mul x n).symm

end Constants

end APosteriori.CoupledFBSDEJ
