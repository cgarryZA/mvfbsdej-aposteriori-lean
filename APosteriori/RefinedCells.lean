/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CellPythagoras
import APosteriori.Reg

/-!
# The cell defect against a piecewise constant process on a refined grid

Let the uniform grid with `N₀` steps be refined by the uniform grid with `N₀ k` steps, and let
`A_i ∈ L²`, `i < N₀ k`, be measurable at the fine node `t_i`. Comparing a process `V` on the coarse
cell `j` with `A_{jk}` gives, for `δ > 0`,

`∑_j 𝔼 ∫ ‖V_s − V̌_j‖² ds ≤ (1 + δ⁻¹) ∑_i 𝔼 ∫ ‖V_s − A_i‖² ds
  + (1 + δ) ∑_j ∑_{l < k} (T / (N₀ k)) 𝔼 ‖A_{jk+l} − A_{jk}‖²`,

the first sum on the right over the fine cells.

## Main statements

* `enorm_sub_sq_le_young` — `‖a − c‖² ≤ (1 + δ⁻¹) ‖a − b‖² + (1 + δ) ‖b − c‖²`.
* `setLIntegral_coarse_cell` — a coarse cell is the union of its fine cells.
* `cellDefect_le_refined` — the bound of the cell defect.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

/-- Young's inequality for the squared norm of a difference. -/
theorem enorm_sub_sq_le_young {H : Type*} [NormedAddCommGroup H] {δ : ℝ} (hδ : 0 < δ)
    (a b c : H) : ‖a - c‖ₑ ^ 2
      ≤ ENNReal.ofReal (1 + δ⁻¹) * ‖a - b‖ₑ ^ 2 + ENNReal.ofReal (1 + δ) * ‖b - c‖ₑ ^ 2 := by
  have h1 : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := norm_sub_le_norm_sub_add_norm_sub a b c
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_)
  set x := ‖a - b‖
  set y := ‖b - c‖
  have h2 : (1 + δ⁻¹) * x ^ 2 + (1 + δ) * y ^ 2 - (x + y) ^ 2 = δ⁻¹ * (x - δ * y) ^ 2 := by
    field_simp
    ring
  have h3 : 0 ≤ δ⁻¹ * (x - δ * y) ^ 2 := by positivity
  linarith

/-- The lower integral over consecutive intervals. -/
theorem sum_setLIntegral_Icc_monotone {t : ℕ → ℝ} (ht : Monotone t) (f : ℝ → ℝ≥0∞) (k : ℕ) :
    ∑ l ∈ Finset.range k, ∫⁻ s in Set.Icc (t l) (t (l + 1)), f s
      = ∫⁻ s in Set.Icc (t 0) (t k), f s := by
  have hIco : ∀ a b : ℝ, ∫⁻ s in Set.Icc a b, f s = ∫⁻ s in Set.Ico a b, f s := fun a b =>
    (setLIntegral_congr Ico_ae_eq_Icc).symm
  simp_rw [hIco]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← lintegral_union measurableSet_Ico Set.Ico_disjoint_Ico_same,
      Set.Ico_union_Ico_eq_Ico (ht (Nat.zero_le k)) (ht (Nat.le_succ k))]

/-- The nodes of the coarse grid are nodes of the fine grid. -/
theorem gridPt_mul (T : ℝ) (N₀ : ℕ) {k : ℕ} (hk : k ≠ 0) (j : ℕ) :
    gridPt T (N₀ * k) (j * k) = gridPt T N₀ j := by
  have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  simp only [gridPt, Nat.cast_mul]
  rw [mul_assoc, ← div_div, mul_div_cancel₀ _ this]

/-- A coarse cell is the union of its fine cells. -/
theorem setLIntegral_coarse_cell {T : ℝ} (hT : 0 ≤ T) (N₀ : ℕ) {k : ℕ} (hk : k ≠ 0) (j : ℕ)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in Set.Icc (gridPt T N₀ j) (gridPt T N₀ (j + 1)), f s
      = ∑ l ∈ Finset.range k, ∫⁻ s in Set.Icc (gridPt T (N₀ * k) (j * k + l))
          (gridPt T (N₀ * k) (j * k + l + 1)), f s := by
  have h := sum_setLIntegral_Icc_monotone (t := fun l => gridPt T (N₀ * k) (j * k + l))
    (fun a b hab => gridPt_mono hT _ (Nat.add_le_add_left hab _)) f k
  simp only [← Nat.add_assoc, Nat.add_zero] at h
  rw [h, show j * k + k = (j + 1) * k by ring, gridPt_mul T N₀ hk, gridPt_mul T N₀ hk]

/-- A sum over the fine cells is the sum over the coarse cells of the sums over their fine
cells. -/
theorem sum_range_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N₀ k : ℕ) :
    ∑ j ∈ Finset.range N₀, ∑ l ∈ Finset.range k, f (j * k + l)
      = ∑ i ∈ Finset.range (N₀ * k), f i := by
  induction N₀ with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, add_mul, one_mul, Finset.sum_range_add]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℝ mΩ} {P : Measure Ω}
  [IsFiniteMeasure P] {T : ℝ} {V : Ω → ℝ → H}

/-- **The cell defect on the coarse grid** against `A_i` held on the cells of the fine grid. -/
theorem cellDefect_le_refined (hT : 0 ≤ T) (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) {N₀ k : ℕ} (hk : k ≠ 0)
    {A : ℕ → Ω → H} (hA : ∀ i < N₀ * k, StronglyMeasurable[ℱ (gridPt T (N₀ * k) i)] (A i))
    (hA2 : ∀ i < N₀ * k, MemLp (A i) 2 P) {δ : ℝ} (hδ : 0 < δ) :
    cellDefect ℱ P T N₀ V
      ≤ ENNReal.ofReal (1 + δ⁻¹) * ∑ i ∈ Finset.range (N₀ * k),
          ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T (N₀ * k) i) (gridPt T (N₀ * k) (i + 1)),
            ‖V ω s - A i ω‖ₑ ^ 2 ∂volume ∂P
        + ENNReal.ofReal (1 + δ) * ∑ j ∈ Finset.range N₀, ∑ l ∈ Finset.range k,
          ENNReal.ofReal (T / (N₀ * k : ℕ)) * ∫⁻ ω, ‖A (j * k + l) ω - A (j * k) ω‖ₑ ^ 2 ∂P := by
  have hidx : ∀ j ∈ Finset.range N₀, ∀ l ∈ Finset.range k, j * k + l < N₀ * k :=
    fun j hj l hl => by
      calc j * k + l < j * k + k := Nat.add_lt_add_left (Finset.mem_range.1 hl) _
        _ = (j + 1) * k := by ring
        _ ≤ N₀ * k := Nat.mul_le_mul_right k (Finset.mem_range.1 hj)
  have hfine : ∀ j ∈ Finset.range N₀, ∀ l ∈ Finset.range k,
      ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T (N₀ * k) (j * k + l)) (gridPt T (N₀ * k) (j * k + l + 1)),
          ‖V ω s - A (j * k) ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal (1 + δ⁻¹) * ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T (N₀ * k) (j * k + l))
            (gridPt T (N₀ * k) (j * k + l + 1)), ‖V ω s - A (j * k + l) ω‖ₑ ^ 2 ∂volume ∂P
          + ENNReal.ofReal (1 + δ) * (ENNReal.ofReal (T / (N₀ * k : ℕ))
            * ∫⁻ ω, ‖A (j * k + l) ω - A (j * k) ω‖ₑ ^ 2 ∂P) := by
    intro j hj l hl
    have hi := hidx j hj l hl
    have hm : AEMeasurable (fun ω => ‖A (j * k + l) ω - A (j * k) ω‖ₑ ^ 2) P :=
      ((hA2 _ hi).1.sub (hA2 _ ((Nat.le_add_right _ _).trans_lt hi)).1).enorm.pow_const 2
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_right' _ ((hm.const_mul _).const_mul _)]
    refine lintegral_mono fun ω => ?_
    refine (lintegral_mono fun s => enorm_sub_sq_le_young hδ (V ω s) (A (j * k + l) ω)
      (A (j * k) ω)).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_const, volume_Icc_gridPt, mul_assoc]
    exact le_of_eq (congrArg _ (congrArg _ (mul_comm _ _)))
  have hcoarse : ∀ j ∈ Finset.range N₀,
      ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N₀ j) (gridPt T N₀ (j + 1)),
          ‖V ω s - cellAvg ℱ P V (gridPt T N₀ j) (gridPt T N₀ (j + 1)) ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ∑ l ∈ Finset.range k, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T (N₀ * k) (j * k + l))
            (gridPt T (N₀ * k) (j * k + l + 1)), ‖V ω s - A (j * k) ω‖ₑ ^ 2 ∂volume ∂P := by
    intro j hj
    have hi : j * k < N₀ * k := hidx j hj 0 (Finset.mem_range.2 (Nat.pos_of_ne_zero hk))
    have hAm := hA _ hi
    rw [gridPt_mul T N₀ hk] at hAm
    refine (lintegral_cell_sq_le (ℱ := ℱ) hV
      ((lintegral_cell_le_horizon hT (Finset.mem_range.1 hj) V).trans_lt hq)
      hAm.aestronglyMeasurable (hA2 _ hi)).trans (le_of_eq ?_)
    simp only [setLIntegral_coarse_cell hT N₀ hk j]
    refine lintegral_finsetSum' _ fun l _ => ?_
    have h1 : Measurable fun p : Ω × ℝ => ‖V p.1 p.2 - A (j * k) p.1‖ₑ ^ 2 :=
      ((hV.sub ((hAm.mono (ℱ.le _)).comp_measurable measurable_fst)).enorm).pow_const 2
    exact h1.lintegral_prod_right'.aemeasurable
  refine (Finset.sum_le_sum fun j hj => (hcoarse j hj).trans
    (Finset.sum_le_sum (hfine j hj))).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_range_mul (fun i => ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T (N₀ * k) i)
    (gridPt T (N₀ * k) (i + 1)), ‖V ω s - A i ω‖ₑ ^ 2 ∂volume ∂P)]

end APosteriori
