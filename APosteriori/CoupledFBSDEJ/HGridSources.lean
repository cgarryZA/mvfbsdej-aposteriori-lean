/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridStabilityClosure

/-!
# The zero perturbation, with Hilbert-valued integrands

Let the integrands take values in a real inner product space `H`, with an `L²` increment step
`Iᵢ` at each node. The zero perturbation data of the perturbed Euler scheme have zero drift,
forward-integrand, driver and terminal defects.

## Main definitions

* `HPerturbation.zero` — the zero perturbation.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-! ### The algebra of perturbations -/

namespace HPerturbation
open APosteriori

variable (D : HGridDrivers μ N H)

/-- The zero perturbation. -/
noncomputable def zero : HPerturbation D where
  χ _ := 0
  γ _ := 0
  φ _ := 0
  ζ := 0
  memLp_χ _ := MemLp.zero
  adapted_χ _ := stronglyMeasurable_const
  memLp_γ _ := MemLp.zero
  adapted_γ _ := stronglyMeasurable_const
  memLp_φ _ := MemLp.zero
  adapted_φ _ := stronglyMeasurable_const
  memLp_ζ := MemLp.zero
  adapted_ζ := stronglyMeasurable_const

end HPerturbation

end APosteriori.CoupledFBSDEJ
