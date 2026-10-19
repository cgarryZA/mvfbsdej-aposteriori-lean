/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.System.Coefficients

/-!
# Perturbed coefficient systems

Corollary 3.6 of the well-posedness paper perturbs a baseline coefficient system
`(b₀, σ₀, h₀, f₀, g)` by interior perturbations `(p_b, p_σ, p_h, p_f)` into

`(b, σ, h, f, g) = (b₀ + p_b, σ₀ + p_σ, h₀ + p_h, f₀ + p_f, g)`,

with the terminal function unchanged. A perturbation is recorded as a coefficient system `p`
whose terminal function is not used.

## Main definitions

* `Coeffs.perturb` — the perturbed system `(b₀ + p_b, σ₀ + p_σ, h₀ + p_h, f₀ + p_f, g)`.

## Main statements

* `Coeffs.perturb_g` — the terminal function of the perturbed system is that of the baseline.
-/

open MeasureTheory Dissertation.Law

namespace Dissertation.WellPosedness.System

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-- The perturbed coefficient system `(b₀ + p_b, σ₀ + p_σ, h₀ + p_h, f₀ + p_f, g)` of the
baseline `C = (b₀, σ₀, h₀, f₀, g)` by the interior coefficients of `p`; the terminal function is
that of the baseline. -/
noncomputable def Coeffs.perturb (C p : Coeffs ν n m d) : Coeffs ν n m d where
  b t θ μ := C.b t θ μ + p.b t θ μ
  σ t θ μ := C.σ t θ μ + p.σ t θ μ
  h t θ μ := C.h t θ μ + p.h t θ μ
  f t θ μ := C.f t θ μ + p.f t θ μ
  g := C.g

/-- The terminal function of the perturbed system is that of the baseline. -/
@[simp]
theorem Coeffs.perturb_g (C p : Coeffs ν n m d) : (C.perturb p).g = C.g :=
  rfl

end Dissertation.WellPosedness.System
