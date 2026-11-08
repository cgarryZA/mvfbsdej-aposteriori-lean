/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.MacroSettings
import APosteriori.CoupledFBSDEJ.Dissipation

/-!
# The smallest singular values of the vector rank cases: proofs

For `G = (1, 0.5)` and `G = (1, 0.5)ᵀ` the Gram matrix of `s_min(G)` is the `1 × 1` matrix
`(1.25)`, whose only eigenvalue is its trace. For `G = [[1, 0.3], [0.2, 1]]` it is
`GᵀG = [[1.04, 0.5], [0.5, 1.09]]`, whose eigenvalues `λ₀, λ₁` have sum `2.13` and product
`0.8836`; with `s = √1.0025`, `r = (2.13 − s) / 2` is a root of `x² − 2.13 x + 0.8836`, so
`(λ₀ − r)(λ₁ − r) = 0`, and `GᵀG − r I` is positive semidefinite, so `r` is the least eigenvalue.
Moreover `r = (s − 1/4)²`, so `s_min(G) = s − 1/4`.

## Main statements

* `APosteriori.Acceptance.macros_settings_smin` — the singular values of the three coupling
  matrices.
-/

open Matrix

namespace APosteriori.Acceptance
open APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.System

/-- The least eigenvalue of a `1 × 1` Hermitian matrix is its entry. -/
theorem iInf_eigenvalues_fin_one {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A.IsHermitian) :
    ⨅ i, hA.eigenvalues i = A 0 0 := by
  have h := hA.trace_eq_sum_eigenvalues
  simp only [Matrix.trace_fin_one, Fin.sum_univ_one, RCLike.ofReal_real_eq_id, id] at h
  rw [ciInf_unique, h]
  rfl

/-- The square of the smallest singular value of `(1, 0.5)` and of `(1, 0.5)ᵀ` is `1.25`. -/
theorem sMin_sq_wide_tall :
    sMin (!![1, 0.5] : Matrix (Fin 1) (Fin 2) ℝ) ^ 2 = 1.25
      ∧ sMin (!![1; 0.5] : Matrix (Fin 2) (Fin 1) ℝ) ^ 2 = 1.25 := by
  constructor
  · rw [sMin_sq_of_ge _ (by norm_num), iInf_eigenvalues_fin_one]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · rw [sMin_sq_of_le _ (by norm_num), iInf_eigenvalues_fin_one]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

/-- The square of the smallest singular value of `[[1, 0.3], [0.2, 1]]` is `(2.13 − √1.0025) / 2`.
-/
theorem sMin_sq_square :
    sMin (!![1, 0.3; 0.2, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = (2.13 - √1.0025) / 2 := by
  set G : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0.3; 0.2, 1] with hG
  have hS : Gᴴ * G = !![(1.04 : ℝ), 0.5; 0.5, 1.09] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hG, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hA := isHermitian_conjTranspose_mul_self G
  set s := √(1.0025 : ℝ) with hs_def
  have hs2 : s ^ 2 = 1.0025 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 < s := by
    rw [hs_def, Real.lt_sqrt (by norm_num)]
    norm_num
  rw [sMin_sq_of_le G le_rfl]
  apply le_antisymm
  · have htr : hA.eigenvalues 0 + hA.eigenvalues 1 = 2.13 := by
      have h := hA.trace_eq_sum_eigenvalues
      simp only [Fin.sum_univ_two, RCLike.ofReal_real_eq_id, id] at h
      rw [← h, hS, Matrix.trace_fin_two_of]
      norm_num
    have hdet : hA.eigenvalues 0 * hA.eigenvalues 1 = 0.8836 := by
      have h := hA.det_eq_prod_eigenvalues
      simp only [Fin.prod_univ_two, RCLike.ofReal_real_eq_id, id] at h
      rw [← h, hS, Matrix.det_fin_two_of]
      norm_num
    have hprod : (hA.eigenvalues 0 - (2.13 - s) / 2) * (hA.eigenvalues 1 - (2.13 - s) / 2)
        = 0 := by
      linear_combination hdet - (2.13 - s) / 2 * htr + (1 / 4) * hs2
    have hb := (Set.finite_range fun i => hA.eigenvalues i).bddBelow
    rcases mul_eq_zero.mp hprod with h | h
    · exact (ciInf_le hb 0).trans (by linarith)
    · exact (ciInf_le hb 1).trans (by linarith)
  · refine Dissipation.le_iInf_eigenvalues_of_forall hA fun w => ?_
    rw [hS]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    have ha : 0 < s / 2 - 1 / 40 := by linarith
    have key : (s / 2 - 1 / 40) * ((s / 2 - 1 / 40) * w 0 ^ 2 + w 0 * w 1
        + (s / 2 + 1 / 40) * w 1 ^ 2) = ((s / 2 - 1 / 40) * w 0 + w 1 / 2) ^ 2 := by
      linear_combination (w 1 ^ 2 / 4) * hs2
    have hQ : 0 ≤ (s / 2 - 1 / 40) * w 0 ^ 2 + w 0 * w 1 + (s / 2 + 1 / 40) * w 1 ^ 2 := by
      by_contra hc
      nlinarith [sq_nonneg ((s / 2 - 1 / 40) * w 0 + w 1 / 2)]
    nlinarith [hQ]

/-- `results-macros.tex` lines 15–31, the smallest singular values of the coupling matrices of the
vector rank cases. -/
theorem macros_settings_smin : APosteriori.PaperSpec.macros_settings_smin := by
  unfold APosteriori.PaperSpec.macros_settings_smin
  intro Gwide Gsquare Gtall
  obtain ⟨hW, hT⟩ := sMin_sq_wide_tall
  have hS := sMin_sq_square
  have hsqrt : √(1.25 : ℝ) = √5 / 2 := by
    rw [show (1.25 : ℝ) = 5 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num)]
  have h5 : 2.2360 < √(5 : ℝ) ∧ √(5 : ℝ) < 2.2361 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsMin : ∀ {k l : ℕ} (G : Matrix (Fin k) (Fin l) ℝ), sMin G ^ 2 = 1.25 → sMin G = √1.25 :=
    fun G h => by rw [← h, Real.sqrt_sq (sMin_nonneg G)]
  have hround : |√(1.25 : ℝ) - 1.118| ≤ 0.0005 := by
    rw [hsqrt, abs_le]
    constructor <;> linarith [h5.1, h5.2]
  set s := √(1.0025 : ℝ) with hs_def
  have hs2 : s ^ 2 = 1.0025 := Real.sq_sqrt (by norm_num)
  have hlo : 1.0012492 < s := by
    rw [hs_def, Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : s < 1.0012493 := by
    rw [hs_def, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq : sMin Gsquare = s - 1 / 4 := by
    have h0 : 0 ≤ s - 1 / 4 := by linarith
    have e : sMin Gsquare ^ 2 = (s - 1 / 4) ^ 2 := by
      rw [hS]
      nlinarith
    exact (pow_left_inj₀ (sMin_nonneg Gsquare) h0 two_ne_zero).mp e
  refine ⟨⟨hW, hsMin Gwide hW, (hsMin Gwide hW).symm ▸ hround, by rw [hW]; norm_num⟩,
    ⟨hS, ?_, ?_, ?_⟩, ⟨hT, hsMin Gtall hT, (hsMin Gtall hT).symm ▸ hround, by rw [hT]; norm_num⟩⟩
  · rw [hsq, abs_le]
    constructor <;> linarith
  · rw [hS, abs_le]
    constructor <;> linarith
  · rw [hS, abs_le]
    have hr0 : 0 < (2.13 - s) / 2 := by linarith
    constructor
    · rw [le_sub_iff_add_le, le_inv_comm₀ (by norm_num) hr0]
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    · rw [sub_le_iff_le_add, inv_le_comm₀ hr0 (by norm_num)]
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith

end APosteriori.Acceptance
