/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridReliability

/-!
# Linear combinations in `L²`

The `L²` class of a finite linear combination of square-integrable functions is the same linear
combination of their `L²` classes.

## Main statements

* `APosteriori.CoupledFBSDEJ.toLp_lin` — `MeasureTheory.MemLp.toLp` of a linear combination is
  the linear combination in `L²`.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {N d : ℕ}

/-! ### Linear combinations in `L²` -/

section LpLin

variable {ι : Type*} [Fintype ι]

omit [IsProbabilityMeasure μ] in
/-- `MemLp.toLp` of a linear combination of functions is the linear combination of their classes. -/
theorem toLp_lin (r : ι → ℝ) (F : ι → Ω → ℝ) (hF : ∀ a, MemLp (F a) 2 μ)
    (h : MemLp (fun ω => ∑ a, r a * F a ω) 2 μ) :
    h.toLp _ = ∑ a, r a • (hF a).toLp (F a) := by
  refine Lp.ext ?_
  have h3 : ∀ᵐ ω ∂μ, ∀ a, ((r a • (hF a).toLp (F a) : Lp ℝ 2 μ) : Ω → ℝ) ω = r a * F a ω := by
    rw [Filter.eventually_all]
    intro a
    filter_upwards [Lp.coeFn_smul (r a) ((hF a).toLp (F a)), (hF a).coeFn_toLp] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [h.coeFn_toLp,
    Lp.coeFn_finset_sum Finset.univ fun a => r a • (hF a).toLp (F a), h3] with ω h1 h2 h3
  rw [h1, h2]
  exact Finset.sum_congr rfl fun a _ => (h3 a).symm

end LpLin

end APosteriori.CoupledFBSDEJ
