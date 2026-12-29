/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CellAverage
import APosteriori.Reg

/-!
# Cell defects in coordinates

Conditional cell averages commute with continuous linear maps, so that the cell defect of a process
whose squared norm is the sum of the squared norms of its images under finitely many continuous
linear maps is the sum of the cell defects of the images.

## Main statements

* `cellAvg_clm_ae_eq` — the conditional cell average of `c V` is `c` of that of `V`.
* `cellDefect_eq_sum_clm` — the cell defect in coordinates.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H H' : Type*} [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  [CompleteSpace H'] {ℱ : Filtration ℝ mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ}
  {V : Ω → ℝ → H}

/-- **Conditional cell averages commute with continuous linear maps.** -/
theorem cellAvg_clm_ae_eq (c : H →L[ℝ] H') (hV : StronglyMeasurable (Function.uncurry V))
    {a b : ℝ} (hq : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    cellAvg ℱ P (fun ω s => c (V ω s)) a b =ᵐ[P] fun ω => c (cellAvg ℱ P V a b ω) := by
  have hI : MemLp (fun ω => ∫ s in Set.Icc a b, V ω s) 2 P := memLp_setIntegral_Icc hV hq
  have hi : ∀ᵐ ω ∂P, IntegrableOn (V ω) (Set.Icc a b) := by
    filter_upwards [ae_lt_top (hV.enorm.pow_const 2).lintegral_prod_right' hq.ne] with ω hω
    exact (memLp_two_of_lintegral_enorm_sq_lt_top
      (hV.comp_measurable measurable_prodMk_left).aestronglyMeasurable hω).integrable one_le_two
  have h1 : (fun ω => ∫ s in Set.Icc a b, c (V ω s)) =ᵐ[P]
      fun ω => c (∫ s in Set.Icc a b, V ω s) := by
    filter_upwards [hi] with ω hω
    exact c.integral_comp_comm hω
  filter_upwards [condExp_congr_ae (m := ℱ a) h1,
    c.comp_condExp_comm (m := ℱ a) (hI.integrable one_le_two)] with ω h2 h3
  change (b - a)⁻¹ • (P[fun ω => ∫ s in Set.Icc a b, c (V ω s) | ℱ a]) ω
    = c ((b - a)⁻¹ • (P[fun ω => ∫ s in Set.Icc a b, V ω s | ℱ a]) ω)
  rw [h2, map_smul]
  congr 1
  exact h3.symm

/-- **The cell defect in coordinates.** If `‖x‖² = ∑_i ‖c_i x‖²` for continuous linear maps `c_i`,
the cell defect of `V` is the sum of those of the processes `c_i V`. -/
theorem cellDefect_eq_sum_clm {ι : Type*} [Fintype ι] (c : ι → H →L[ℝ] H')
    (hc : ∀ x, ‖x‖ₑ ^ 2 = ∑ i, ‖c i x‖ₑ ^ 2) (hT : 0 ≤ T)
    (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) (N : ℕ) :
    cellDefect ℱ P T N V = ∑ i, cellDefect ℱ P T N fun ω s => c i (V ω s) := by
  simp only [cellDefect]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hq' := (lintegral_cell_le_horizon hT (Finset.mem_range.mp hl) V).trans_lt hq
  have hcV : ∀ i, StronglyMeasurable (Function.uncurry fun ω s => c i (V ω s)) := fun i =>
    (c i).continuous.comp_stronglyMeasurable hV
  have hm := fun i => measurable_cellDefect_integrand (ℱ := ℱ) (P := P) (hcV i) (gridPt T N l)
    (gridPt T N (l + 1))
  rw [← lintegral_finsetSum _ fun i _ => (hm i).lintegral_prod_right']
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i => cellAvg_clm_ae_eq (ℱ := ℱ) (c i) hV hq'] with ω hω
  have hm' : ∀ i, Measurable fun s => ‖c i (V ω s) - cellAvg ℱ P (fun ω s => c i (V ω s))
      (gridPt T N l) (gridPt T N (l + 1)) ω‖ₑ ^ 2 := fun i => (hm i).comp measurable_prodMk_left
  rw [← lintegral_finsetSum _ fun i _ => hm' i]
  refine lintegral_congr fun s => ?_
  rw [hc]
  exact Finset.sum_congr rfl fun i _ => by rw [hω i, map_sub]

end APosteriori
