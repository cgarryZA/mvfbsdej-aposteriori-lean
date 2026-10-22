/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import APosteriori.CoupledFBSDEJ.ImplicitStep

/-!
# The per-step energy identity of the backward step

In a real inner product space `V` (standing for `L²(Ω; ℝ)`), the energy identity of one backward
step is the Pythagorean expansion of `‖δYᵢ₊₁‖²` from three inputs:

* the decomposition `δYᵢ₊₁ = (δYᵢ − τ δfᵢ) + mZ + mU + mM` of the increment into an
  `ℱᵢ`-measurable part and three martingale increments, which combines the scheme relation
  `δYᵢ = Eᵢ[δYᵢ₊₁] + τ δfᵢ` with the predictable representation
  `δYᵢ₊₁ − Eᵢ[δYᵢ₊₁] = mZ + mU + mM`;
* the isometries `‖mZ‖² = τ E|δZ|²`, `‖mU‖² = τ E|δU|²`, `‖mM‖² = E|δM|²`;
* Kunita–Watanabe orthogonality: the three martingale increments are mutually orthogonal and
  orthogonal to `δYᵢ − τ δfᵢ`.

The identity is an equality whose right side still carries the cross term `2 τ ⟨δYᵢ, δf⟩` and the
drift square `τ² ‖δf‖²`. The three inputs enter as hypotheses on elements of `V`.

## Main statements

* `APosteriori.CoupledFBSDEJ.BackwardStep.energy_identity_of_orthogonal_decomposition` — the
  per-step energy identity.
-/

namespace APosteriori.CoupledFBSDEJ.BackwardStep
open APosteriori

/-- **Per-step energy identity from the orthogonal decomposition.** In a real inner product
space, the decomposition of `δYᵢ₊₁`, the isometries and the orthogonality relations give
`‖δYᵢ‖² + τ E|δZ|² + τ E|δU|² + ‖δM‖² = ‖δYᵢ₊₁‖² + 2 τ ⟨δYᵢ, δf⟩ − τ² ‖δf‖²`. -/
theorem energy_identity_of_orthogonal_decomposition
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (dY dYn drift mZ mU mM : V) (τ eZ eU eM : ℝ)
    (hdecomp : dYn = dY - τ • drift + mZ + mU + mM)
    (hIsoZ : ‖mZ‖ ^ 2 = τ * eZ) (hIsoU : ‖mU‖ ^ 2 = τ * eU) (hIsoM : ‖mM‖ ^ 2 = eM)
    (hoZ : inner ℝ (dY - τ • drift) mZ = 0) (hoU : inner ℝ (dY - τ • drift) mU = 0)
    (hoM : inner ℝ (dY - τ • drift) mM = 0)
    (hZU : inner ℝ mZ mU = 0) (hZM : inner ℝ mZ mM = 0) (hUM : inner ℝ mU mM = 0) :
    ‖dY‖ ^ 2 + τ * eZ + τ * eU + eM
      = ‖dYn‖ ^ 2 + 2 * τ * inner ℝ dY drift - τ ^ 2 * ‖drift‖ ^ 2 := by
  have e1 : dYn = (dY - τ • drift) + (mZ + mU + mM) := by rw [hdecomp]; abel
  have o1 : inner ℝ (dY - τ • drift) (mZ + mU + mM) = 0 := by
    rw [inner_add_right, inner_add_right, hoZ, hoU, hoM]; ring
  have o2 : inner ℝ mZ (mU + mM) = 0 := by rw [inner_add_right, hZU, hZM]; ring
  have e2 : ‖mZ + mU + mM‖ ^ 2 = ‖mZ‖ ^ 2 + ‖mU‖ ^ 2 + ‖mM‖ ^ 2 := by
    rw [show mZ + mU + mM = mZ + (mU + mM) from by abel, norm_add_sq_real, o2,
      norm_add_sq_real, hUM]; ring
  have key : ‖dYn‖ ^ 2 = ‖dY - τ • drift‖ ^ 2 + (‖mZ‖ ^ 2 + ‖mU‖ ^ 2 + ‖mM‖ ^ 2) := by
    rw [e1, norm_add_sq_real, o1, e2]; ring
  have nY : ‖dY - τ • drift‖ ^ 2
      = ‖dY‖ ^ 2 - 2 * τ * inner ℝ dY drift + τ ^ 2 * ‖drift‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  rw [key, nY, hIsoZ, hIsoU, hIsoM]; ring

end APosteriori.CoupledFBSDEJ.BackwardStep
