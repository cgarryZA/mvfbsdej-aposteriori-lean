/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.ReliabilityRecursions
import APosteriori.CoupledFBSDEJ.EnergyIdentityBridge
import Mathlib.Analysis.InnerProductSpace.Basic
import APosteriori.OneStep.Projection

/-!
# Pythagoras for pairwise orthogonal families

In a real inner product space the squared norm of a finite sum of pairwise orthogonal vectors is
the sum of their squared norms. Applied to orthogonal martingale increments, it makes the energy of
their sum the sum of the energies.

## Main statements

* `APosteriori.CoupledFBSDEJ.norm_sum_sq_of_pairwise_inner_eq_zero` — `‖∑ vᵢ‖² = ∑ ‖vᵢ‖²` for a
  pairwise orthogonal family.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

section Hilbert

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The squared norm of a sum of pairwise orthogonal vectors is the sum of their squared norms. -/
theorem norm_sum_sq_of_pairwise_inner_eq_zero {ι : Type*} (s : Finset ι) (v : ι → V)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (v i) (v j) = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi fun j hj hji => h i hi j hj hji.symm,
    real_inner_self_eq_norm_sq]

end Hilbert

end APosteriori.CoupledFBSDEJ
