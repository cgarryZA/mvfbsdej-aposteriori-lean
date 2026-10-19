/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Solving the implicit backward step

In the backward stability recursion the drift term of a step carries the left index, so a step
has the implicit form `eYᵢ ≤ (eYᵢ₊₁ + dataᵢ) + C τ eYᵢ`. Under the mesh condition
`0 ≤ C τ ≤ 1/2` it solves to the explicit step `eYᵢ ≤ (1 + 2 C τ) (eYᵢ₊₁ + dataᵢ)`, of the
`(1 + C' τ)` shape a discrete Grönwall argument takes.

## Main statements

* `Dissertation.CoupledFBSDEJ.BackwardStep.implicit_to_explicit_step` — the explicit form of
  the implicit backward step.
-/

namespace Dissertation.CoupledFBSDEJ.BackwardStep

/-- **Implicit to explicit backward step.** If `0 ≤ eYᵢ`, `0 ≤ C τ ≤ 1/2` and
`eYᵢ ≤ (eYᵢ₊₁ + dataᵢ) + C τ eYᵢ`, then `eYᵢ ≤ (1 + 2 C τ) (eYᵢ₊₁ + dataᵢ)`: the step has the
`(1 + C' τ)` shape of `backward_sup_stability_of_recursion` with `C' = 2 C`. -/
theorem implicit_to_explicit_step (eYi eYnext data Cdrift τ : ℝ)
    (hYi : 0 ≤ eYi) (hsmall : Cdrift * τ ≤ 1 / 2) (hpos : 0 ≤ Cdrift * τ)
    (himp : eYi ≤ (eYnext + data) + Cdrift * τ * eYi) :
    eYi ≤ (1 + 2 * (Cdrift * τ)) * (eYnext + data) := by
  have h1 : (1 - Cdrift * τ) * eYi ≤ eYnext + data := by nlinarith [himp]
  have h2 : (1 + 2 * (Cdrift * τ)) * ((1 - Cdrift * τ) * eYi)
      ≤ (1 + 2 * (Cdrift * τ)) * (eYnext + data) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith [h2, mul_nonneg (mul_nonneg hpos hYi) (by linarith : (0 : ℝ) ≤ 1 - 2 * (Cdrift * τ))]

end Dissertation.CoupledFBSDEJ.BackwardStep
