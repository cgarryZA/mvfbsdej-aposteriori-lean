/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecCandSub
import Dissertation.Aposteriori.HVecContinuationStep
import Dissertation.Aposteriori.HVecLinearBaseBound

/-!
# The threshold of the linear generator

Let `G ∈ ℝ^{m×n}` and `β₁, β₂ ≥ 0`. The linear monotone generator
`C_lin = (−β₁ Gᵀ y, −β₁ Gᵀ z, −β₁ Gᵀ u, β₂ G x, G x)` is the level `0` of the homotopy of
Appendix A.3. With the Lipschitz constant `L_lin = max(β₁ ‖G‖, β₂ ‖G‖, ‖G‖)` and the terminal
constant `1`, the threshold of Proposition 3.5 for it is

`τ_lin = wpMesh G L_lin T 1 β₁ β₂`.

For a source `s = (χ, γ, φ, ζ)` of the scheme, the data `E|ζ|² + P` of `s − s` vanish.

## Main definitions

* `linMesh` — the threshold `τ_lin` of Proposition 3.5 for the linear generator.

## Main statements

* `HVecPert.data_sub_self` — the data of `s − s` vanish.
-/

open MeasureTheory Filter Dissertation.Law Dissertation.WellPosedness
  Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec Dissertation.Aposteriori

namespace Dissertation.CoupledFBSDEJ

/-! ### The constants of the linear generator -/

section Constants

variable {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (T β₁ β₂ : ℝ)

/-- The threshold of Proposition 3.5 for the linear generator, with the Lipschitz constant
`10 L_lin²` and the terminal constant `1`. -/
noncomputable def linMesh : ℝ := wpMesh G (linLip G β₁ β₂) T 1 β₁ β₂

end Constants

/-! ### The data of `s − s` -/

namespace HVecPert

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N n m : ℕ} {D : HGridDrivers μ N H}

/-- The data `E|ζ|² + P` of the difference of a source with itself vanish. -/
theorem data_sub_self (s : HVecPert D n m) : (s - s).pζ + (s - s).normSq = 0 := by
  have hζ : (s - s).pζ = 0 := Finset.sum_eq_zero fun c _ => by
    change ‖((s - s).bwd c).memLp_ζ.toLp ((s - s).bwd c).ζ‖ ^ 2 = 0
    rw [Dissertation.OneStep.norm_toLp_sq]
    simp
  have hn : (s - s).normSq = 0 := Finset.sum_eq_zero fun i _ => by
    have hχ : (s - s).pχ i = 0 := Finset.sum_eq_zero fun a _ => by
      change ‖(((s - s).fwd a).memLp_χ i).toLp (((s - s).fwd a).χ i)‖ ^ 2 = 0
      rw [Dissertation.OneStep.norm_toLp_sq]
      simp
    have hγ : (s - s).pγ i = 0 := Finset.sum_eq_zero fun a _ => by
      change ∫ ω, ‖((s - s).fwd a).γ i ω‖ ^ 2 ∂μ = 0
      simp
    have hφ : (s - s).pφ i = 0 := Finset.sum_eq_zero fun c _ => by
      change ‖(((s - s).bwd c).memLp_φ i).toLp (((s - s).bwd c).φ i)‖ ^ 2 = 0
      rw [Dissertation.OneStep.norm_toLp_sq]
      simp
    rw [pnode, hχ, hγ, hφ]
    ring
  rw [hζ, hn, add_zero]

end HVecPert

end Dissertation.CoupledFBSDEJ
