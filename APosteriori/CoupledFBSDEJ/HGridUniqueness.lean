/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridSources

/-!
# The zero perturbation and equal integrands, with Hilbert-valued integrands

Let the integrands take values in a real inner product space `H`, with an `L²` increment step
`Iᵢ` at each node. The drift, integrand, driver and terminal defects of the zero perturbation
vanish in `L²`, so for an exact solution, read as a solution of the scheme perturbed by the zero
perturbation, the data `‖δX₀‖² + ‖ζ‖² + P` of a stability estimate reduce to the initial error
`‖δX₀‖²`.

Two tuples with no integrand energy between them, `∑ τ E‖δZᵢ‖² = 0`, have the same integrands
almost everywhere at every step, as `H`-valued maps, since the mesh is positive.

## Main statements

* `HPerturbation.zero_χv`, `HPerturbation.zero_φv`, `HPerturbation.zero_ζv`,
  `HPerturbation.zero_eγ` — the defects of the zero perturbation.
* `HGridTuple.Z_ae_eq_of_SZU_eq_zero` — equal integrands.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-! ### The zero perturbation -/

namespace HPerturbation
open APosteriori

variable {D : HGridDrivers μ N H}

/-- The drift defects of the zero perturbation vanish in `L²`. -/
theorem zero_χv (i : Fin N) : (zero D).χv i = 0 := by
  refine Lp.ext ?_
  have h1 : ((zero D).χv i : Ω → ℝ) =ᵐ[μ] (zero D).χ i := ((zero D).memLp_χ i).coeFn_toLp
  filter_upwards [h1, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with ω h1 h2
  rw [h1, h2]; rfl

/-- The driver defects of the zero perturbation vanish in `L²`. -/
theorem zero_φv (i : Fin N) : (zero D).φv i = 0 := by
  refine Lp.ext ?_
  have h1 : ((zero D).φv i : Ω → ℝ) =ᵐ[μ] (zero D).φ i := ((zero D).memLp_φ i).coeFn_toLp
  filter_upwards [h1, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with ω h1 h2
  rw [h1, h2]; rfl

/-- The terminal defect of the zero perturbation vanishes in `L²`. -/
theorem zero_ζv : (zero D).ζv = 0 := by
  refine Lp.ext ?_
  have h1 : ((zero D).ζv : Ω → ℝ) =ᵐ[μ] (zero D).ζ := (zero D).memLp_ζ.coeFn_toLp
  filter_upwards [h1, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with ω h1 h2
  rw [h1, h2]; rfl

/-- The integrand defects of the zero perturbation have no energy. -/
theorem zero_eγ (i : Fin N) : (zero D).eγ i = 0 := by
  unfold eγ; simp [zero]

end HPerturbation

namespace HGridTuple
open APosteriori

variable {D : HGridDrivers μ N H}

/-! ### Uniqueness from a stability estimate -/

variable (Θ Θ' : HGridTuple D)

variable {Θ Θ'}

/-- Two tuples with no integrand energy between them have the same integrands at every step,
almost everywhere. -/
theorem Z_ae_eq_of_SZU_eq_zero (hS : Θ.SZU Θ' = 0) (i : Fin N) : Θ.Z i =ᵐ[μ] Θ'.Z i := by
  have hnode : ∀ j, 0 ≤ D.τ * Θ.eδZ Θ' j := fun j => mul_nonneg D.τ_nonneg (Θ.eδZ_nonneg Θ' j)
  have hi : D.τ * Θ.eδZ Θ' i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnode j).mp hS i (Finset.mem_univ i)
  have hZ0 : Θ.eδZ Θ' i = 0 := (mul_eq_zero.mp hi).resolve_left D.τ_pos.ne'
  have hm := (Θ.memLp_Z i).sub (Θ'.memLp_Z i)
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hm.1).mp hm)).mp hZ0
  filter_upwards [hae] with ω hω
  have h1 : ‖Θ.Z i ω - Θ'.Z i ω‖ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hω
  exact sub_eq_zero.mp (norm_eq_zero.mp h1)

end HGridTuple

end APosteriori.CoupledFBSDEJ
