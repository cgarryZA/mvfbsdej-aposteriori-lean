/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.EnlGridDefect
import Dissertation.Aposteriori.Grid
import Dissertation.Aposteriori.TupleCoords

/-!
# The drift defect and the channel norms in coordinates

Two elementary facts behind the bound of the estimator of the grid sampling.

* **The drift defect.** On the uniform grid `tⱼ = j T / N`, for a path `b` integrable on
  `[0, T]` and node values `b̌ⱼ`,
  `|∫_0^{t_k} b_s ds − ∑_{j < k} τ b̌ⱼ|² ≤ T ∑_j ∫_{tⱼ}^{tⱼ₊₁} |b_s − b̌ⱼ|² ds`:
  the defect is the sum over the cells of `∫_{tⱼ}^{tⱼ₊₁} (b_s − b̌ⱼ) ds`, each bounded by the
  Cauchy–Schwarz inequality, and the `k ≤ N` cells have total length `k τ ≤ T`.
* **The jump channel in coordinates.** For `G, H ∈ L²(ν; ℝ^ι)` and a representative `F` of `G`,
  `∑_k ∫_E |F_k(e) − H_k(e)|² ν(de) = ‖G − H‖²_{L²(ν; ℝ^ι)}`, with `H_k` the coordinates of `H`.

## Main statements

* `integral_Icc_eq_sum_Ioc` — the integral over `[0, tₙ]` is the sum of those over the cells.
* `enorm_integral_sub_cum_le` — the drift defect.
* `enorm_euclidean_sq` — `‖x‖² = ∑ᵢ |xᵢ|²` in `ℝ^ι`.
* `sum_lintegral_sub_lpCoord_eq` — the jump channel in coordinates.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ Dissertation.WellPosedness.System

/-! ### The drift defect -/

/-- **The integral over `[0, tₙ]` is the sum of the integrals over the cells** `(tᵢ, tᵢ₊₁]`,
`i < n`, for monotone nodes with `t₀ = 0` and a function integrable on `[0, tₙ]`. -/
theorem integral_Icc_eq_sum_Ioc {tt : ℕ → ℝ} (htt : Monotone tt) (htt0 : tt 0 = 0) {f : ℝ → ℝ}
    (n : ℕ) (hf : IntegrableOn f (Set.Icc 0 (tt n))) :
    ∫ s in Set.Icc 0 (tt n), f s
      = ∑ i ∈ Finset.range n, ∫ s in Set.Ioc (tt i) (tt (i + 1)), f s := by
  induction n with
  | zero =>
    rw [htt0, Set.Icc_self, Finset.sum_range_zero]
    exact setIntegral_measure_zero _ Real.volume_singleton
  | succ n ih =>
    have h0 : 0 ≤ tt n := htt0 ▸ htt (Nat.zero_le n)
    have hle : tt n ≤ tt (n + 1) := htt (Nat.le_succ n)
    have hdisj : Disjoint (Set.Icc 0 (tt n)) (Set.Ioc (tt n) (tt (n + 1))) :=
      Set.disjoint_left.mpr fun x hx hx' => (not_lt.mpr hx.2) hx'.1
    rw [← Set.Icc_union_Ioc_eq_Icc h0 hle] at hf ⊢
    rw [setIntegral_union hdisj measurableSet_Ioc (hf.mono_set Set.subset_union_left)
      (hf.mono_set Set.subset_union_right), ih (hf.mono_set Set.subset_union_left),
      Finset.sum_range_succ]

/-- **The drift defect.** On the uniform grid `tⱼ = j T / N`, `T ≥ 0`, for a path `b` integrable
on `[0, T]`, node values `b̌ⱼ` and every node `k`,
`|∫_0^{t_k} b_s ds − ∑_{j < k} τ b̌ⱼ|² ≤ T ∑_j ∫_{tⱼ}^{tⱼ₊₁} |b_s − b̌ⱼ|² ds`, `τ = T / N`. -/
theorem enorm_integral_sub_cum_le {T : ℝ} {N : ℕ} (hT : 0 ≤ T) {b : ℝ → ℝ}
    (hb : IntegrableOn b (Set.Icc 0 T)) (bc : Fin N → ℝ) (k : Fin (N + 1)) :
    ‖(∫ s in Set.Icc 0 (gridPt T N k), b s) - cum (fun j => T / N * bc j) k‖ₑ ^ 2
      ≤ ENNReal.ofReal T * ∑ j : Fin N, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
          ‖b s - bc j‖ₑ ^ 2 := by
  classical
  set bc' : ℕ → ℝ := fun i => if h : i < N then bc ⟨i, h⟩ else 0 with hbc'
  have hbc'_eq : ∀ j : Fin N, bc' j = bc j := fun j => by simp [hbc', j.isLt]
  have hk : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
  have htt : Monotone (gridPt T N) := fun i j hij => gridPt_mono hT N hij
  have hcum : cum (fun j => T / N * bc j) k = ∑ i ∈ Finset.range k, T / N * bc' i :=
    cum_eq_sum_range (fun j => by rw [hbc'_eq j]) k
  have hbk : IntegrableOn b (Set.Icc 0 (gridPt T N k)) :=
    hb.mono_set (Set.Icc_subset_Icc le_rfl (gridPt_le hT hk))
  have hcell : ∀ i ∈ Finset.range k, IntegrableOn b (Set.Ioc (gridPt T N i) (gridPt T N (i + 1))) :=
    fun i hi => hb.mono_set fun s hs => ⟨(gridPt_nonneg hT N i).trans hs.1.le,
      hs.2.trans (gridPt_le hT (Nat.succ_le_of_lt ((Finset.mem_range.mp hi).trans_le hk)))⟩
  have hvol : ∀ i, volume (Set.Ioc (gridPt T N i) (gridPt T N (i + 1))) = ENNReal.ofReal (T / N) :=
    fun i => by rw [Real.volume_Ioc, gridPt_succ_sub]
  have hsplit : (∫ s in Set.Icc 0 (gridPt T N k), b s) - cum (fun j => T / N * bc j) k
      = ∑ i ∈ Finset.range k,
          ∫ s in Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), (b s - bc' i) := by
    rw [hcum, integral_Icc_eq_sum_Ioc htt (gridPt_zero T N) k hbk, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_sub (hcell i hi) (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)),
      setIntegral_const, smul_eq_mul, measureReal_def, hvol, ENNReal.toReal_ofReal
        (div_nonneg hT (Nat.cast_nonneg N))]
  have hcs : ∀ i ∈ Finset.range k,
      ‖∫ s in Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), (b s - bc' i)‖ₑ ^ 2
        ≤ ENNReal.ofReal (T / N) * ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
          ‖b s - bc' i‖ₑ ^ 2 := fun i hi => by
    have h := enorm_setIntegral_sq_le (μ := volume) (f := fun s => b s - bc' i)
      (Set.Ioc (gridPt T N i) (gridPt T N (i + 1)))
      ((hcell i hi).sub (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
        ).aestronglyMeasurable
    rw [hvol] at h
    exact h.trans (mul_le_mul' le_rfl (lintegral_mono_set Set.Ioc_subset_Icc_self))
  have hkτ : (k : ℝ≥0∞) * ENNReal.ofReal (T / N) ≤ ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (k : ℝ) * (T / N) = gridPt T N k := rfl
      _ ≤ T := gridPt_le hT hk
  rw [hsplit]
  calc ‖∑ i ∈ Finset.range k, ∫ s in Set.Ioc (gridPt T N i) (gridPt T N (i + 1)),
        (b s - bc' i)‖ₑ ^ 2
      ≤ (Finset.range k).card * ∑ i ∈ Finset.range k,
          ‖∫ s in Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), (b s - bc' i)‖ₑ ^ 2 :=
        (pow_le_pow_left' (enorm_sum_le _ _) 2).trans (sq_finsetSum_le_card_mul _ _)
    _ ≤ (k : ℝ≥0∞) * ∑ i ∈ Finset.range k, ENNReal.ofReal (T / N)
          * ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖b s - bc' i‖ₑ ^ 2 := by
        rw [Finset.card_range]
        gcongr with i hi
        exact hcs i hi
    _ = (k : ℝ≥0∞) * ENNReal.ofReal (T / N) * ∑ i ∈ Finset.range k,
          ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖b s - bc' i‖ₑ ^ 2 := by
        rw [mul_assoc, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal T * ∑ i ∈ Finset.range N,
          ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖b s - bc' i‖ₑ ^ 2 :=
        mul_le_mul' hkτ (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hk))
    _ = _ := by
        rw [← Fin.sum_univ_eq_sum_range]
        simp only [hbc'_eq]

/-! ### Channel norms in coordinates -/

/-- `‖x‖² = ∑ᵢ |xᵢ|²` in `ℝ^ι`, in `[0, ∞]`. -/
theorem enorm_euclidean_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ₑ ^ 2 = ∑ i, ‖x i‖ₑ ^ 2 := by
  have h := enorm_toLp_sq (ι := ι) (WithLp.ofLp x)
  simp only [WithLp.toLp_ofLp] at h
  rw [h]
  simp [enorm_eq_nnnorm]

/-- **The jump channel in coordinates.** For `G, H ∈ L²(ν; ℝ^ι)` and a representative `F` of `G`,
`∑_k ∫_E |F_k(e) − H_k(e)|² ν(de) = ‖G − H‖²_{L²(ν; ℝ^ι)}`, `H_k` the coordinates of `H`. -/
theorem sum_lintegral_sub_lpCoord_eq {E : Type*} [MeasurableSpace E] {ν : Measure E} {ι : Type*}
    [Fintype ι] {F : E → ι → ℝ} {G H : Lp (EuclideanSpace ℝ ι) 2 ν}
    (hFG : (fun e => (WithLp.toLp 2 (F e) : EuclideanSpace ℝ ι)) =ᵐ[ν] G) :
    ∑ k, ∫⁻ e, ‖F e k - lpCoord ν k H e‖ₑ ^ 2 ∂ν = ‖G - H‖ₑ ^ 2 := by
  have hk : ∀ k, (fun e => ‖F e k - lpCoord ν k H e‖ₑ ^ 2)
      =ᵐ[ν] fun e => ‖(G e - H e) k‖ₑ ^ 2 := fun k => by
    filter_upwards [hFG, coeFn_lpCoord k H] with e h1 h2
    rw [h2, PiLp.sub_apply, ← h1]
  have hm : ∀ k, AEMeasurable (fun e => ‖(G e - H e) k‖ₑ ^ 2) ν := fun k =>
    (((EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable G).sub (Lp.aestronglyMeasurable H))).enorm).pow_const 2
  rw [Finset.sum_congr rfl fun k _ => lintegral_congr_ae (hk k),
    ← lintegral_finsetSum' _ fun k _ => hm k,
    enorm_sq_Lp_eq (G - H) (Lp.coeFn_sub G H)]
  refine lintegral_congr fun e => ?_
  rw [Pi.sub_apply, enorm_euclidean_sq]

end Dissertation.Aposteriori
