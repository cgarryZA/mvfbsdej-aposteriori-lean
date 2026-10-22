/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.CondExpBridge

/-!
# One-step increments as elements of `L²(Ω)`

The energy method is stated over an abstract real inner-product space `V`; the model is
`V = L²(Ω)`. In `Lp ℝ 2 μ` the inner product of two square-integrable real functions is the
integral of their product, and the squared norm of one is the integral of its square.

## Main statements

* `inner_toLp_toLp`, `norm_toLp_sq` — the `L²` inner product and norm as integrals.
-/

namespace APosteriori.OneStep
open APosteriori

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The `L²` inner product of two real functions is the integral of their product. -/
theorem inner_toLp_toLp {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ ω, f ω * g ω ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hfω hgω
  simp [hfω, hgω, mul_comm]

/-- The squared `L²` norm of a real function is the integral of its square. -/
theorem norm_toLp_sq {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_toLp hf hf]
  simp [pow_two]

end APosteriori.OneStep
