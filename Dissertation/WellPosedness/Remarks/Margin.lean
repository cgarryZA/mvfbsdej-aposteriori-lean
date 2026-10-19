/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.Robustness.JumpMargin
import Dissertation.WellPosedness.System.FullRank

/-!
# The backward bound of Assumption 2.4 on the `Z` and `U` channels

The backward bound of Assumption 2.4, `|y|² ≤ c_G |Gᵀ y|²` for every `y ∈ ℝᵐ`, extends column by
column to `|z|²_F ≤ c_G |Gᵀ z|²_F` on `ℝ^{m×d}` and mark by mark to
`‖u‖²_{L²(ν)} ≤ c_G ‖Gᵀ u‖²_{L²(ν)}` on `L²(ν; ℝᵐ)`.

## Main statements

* `gCoerciveBackward_GZ`, `gCoerciveBackward_GU` — the backward bound of Assumption 2.4 on the
  `Z` and `U` channels.
-/

open MeasureTheory Filter Dissertation.Law
open scoped ENNReal Matrix

namespace Dissertation.WellPosedness.System

/-! ### Assumption 2.4 on the `Z` and `U` channels -/

section Coercive

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {cG : ℝ}

omit [MeasurableSpace E] in
/-- **The backward bound of Assumption 2.4 on `ℝ^{m×d}`**: if `|y|² ≤ c_G |Gᵀ y|²` on `ℝᵐ`, then
`|z|²_F ≤ c_G |Gᵀ z|²_F` for every `z ∈ ℝ^{m×d}`, column by column. -/
theorem gCoerciveBackward_GZ (h : GCoerciveBackward (GX G) cG) :
    GCoerciveBackward (GZ (d := d) G) cG := by
  have hc := (gCoerciveBackward_GX_iff G cG).mp h
  intro z
  have e1 : ‖z‖ ^ 2 = ∑ j : Fin d, (fun k => z (k, j)) ⬝ᵥ (fun k => z (k, j)) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    simp [dotProduct, sq]
  have e2 : ‖ContinuousLinearMap.adjoint (GZ G) z‖ ^ 2
      = ∑ j : Fin d, (Gᵀ *ᵥ fun k => z (k, j)) ⬝ᵥ (Gᵀ *ᵥ fun k => z (k, j)) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := adjoint_GZ_toLp_apply G (WithLp.ofLp z) i j
    rw [WithLp.toLp_ofLp] at this
    rw [this, Real.norm_eq_abs, sq_abs, sq]
  rw [e1, e2]
  exact hc.sum_le Finset.univ _

/-- **The backward bound of Assumption 2.4 on `L²(ν; ℝᵐ)`**: if `|y|² ≤ c_G |Gᵀ y|²` on `ℝᵐ`,
then `‖u‖²_{L²(ν)} ≤ c_G ‖Gᵀ u‖²_{L²(ν)}` for every `u ∈ L²(ν; ℝᵐ)`, mark by mark. -/
theorem gCoerciveBackward_GU (h : GCoerciveBackward (GX G) cG) :
    GCoerciveBackward (GU G ν) cG := by
  intro u
  have hsq : ∀ {k : ℕ} (v : Lp (EuclideanSpace ℝ (Fin k)) 2 ν), ‖v‖ ^ 2 = ∫ e, ‖v e‖ ^ 2 ∂ν :=
    fun v => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
  rw [hsq, hsq, ← integral_const_mul]
  refine integral_mono_ae ((Lp.memLp u).integrable_norm_pow two_ne_zero)
    (((Lp.memLp _).integrable_norm_pow two_ne_zero).const_mul cG) ?_
  filter_upwards [coeFn_adjoint_GU G ν u] with e he
  rw [he, ← adjoint_GX]
  exact h (u e)

end Coercive

end Dissertation.WellPosedness.System
