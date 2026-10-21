/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.DiscreteGronwall
import APosteriori.CoupledFBSDEJ.ImplicitStep
import Mathlib.Algebra.BigOperators.Fin

/-!
# Uniform discrete-Grönwall stability over a grid

Forward and backward uniform stability for energy sequences indexed by the grid nodes: from a
per-step recursion `e_{i+1} ≤ (1 + Cτ) e_i + Cτ r_i` (or its backward form), the maximum over the
`N + 1` nodes is bounded by the boundary energy plus the cumulative right-hand side.

## Main statements

* `forward_sup_stability`, `backward_sup_stability_of_recursion` — the forward and the backward
  uniform stability.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

/-- **Uniform forward stability** for an energy sequence `eX_k = E‖δX_k‖²` on the nodes: from the
per-step recursion `hrec`, the maximum over the `N + 1` nodes is bounded by the initial energy
plus the cumulative right-hand side, `max_k eX_k ≤ (1 + Cτ)^N (eX_0 + ∑_i Cτ rhs_i)`; this is the
form of the forward part of the true discrete error `Dπ` of Definition 3.10. -/
theorem forward_sup_stability {N : ℕ} (eX : Fin (N + 1) → ℝ) (rhs : Fin N → ℝ) (C τ : ℝ)
    (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hrhs : ∀ i, 0 ≤ rhs i) (hnn : ∀ k, 0 ≤ eX k)
    (hrec : ∀ i : Fin N, eX i.succ ≤ (1 + C * τ) * eX i.castSucc + C * τ * rhs i) :
    Finset.univ.sup' Finset.univ_nonempty eX
      ≤ (1 + C * τ) ^ N * (eX 0 + ∑ i : Fin N, C * τ * rhs i) := by
  classical
  set eXn : ℕ → ℝ := fun j => eX ⟨min j N, by omega⟩ with heXn
  set rhsn : ℕ → ℝ := fun j => if h : j < N then rhs ⟨j, h⟩ else 0 with hrhsn_def
  have hval : ∀ j (hj : j ≤ N), eXn j = eX ⟨j, by omega⟩ := by
    intro j hj; simp only [heXn]; congr 1; exact Fin.ext (min_eq_left hj)
  have hrhsn : ∀ j, 0 ≤ rhsn j := by
    intro j; simp only [hrhsn_def]; split
    · exact hrhs _
    · exact le_refl 0
  have hX0n : 0 ≤ eXn 0 := by rw [hval 0 (by omega)]; exact hnn _
  have hrecn : ∀ j, eXn (j + 1) ≤ (1 + C * τ) * eXn j + C * τ * rhsn j := by
    intro j
    by_cases hj : j < N
    · rw [hval (j + 1) (by omega), hval j (by omega)]
      have hr := hrec ⟨j, hj⟩
      have e1 : (⟨j, hj⟩ : Fin N).succ = (⟨j + 1, by omega⟩ : Fin (N + 1)) := by
        apply Fin.ext; simp [Fin.succ]
      have e2 : (⟨j, hj⟩ : Fin N).castSucc = (⟨j, by omega⟩ : Fin (N + 1)) := by
        apply Fin.ext; simp [Fin.castSucc, Fin.castAdd, Fin.castLE]
      rw [e1, e2] at hr
      simp only [hrhsn_def, dif_pos hj]
      exact hr
    · have hmin1 : min (j + 1) N = N := by omega
      have hminj : min j N = N := by omega
      simp only [heXn, hmin1, hminj]
      simp only [hrhsn_def, dif_neg hj]
      nlinarith [hnn (⟨N, by omega⟩ : Fin (N + 1)), mul_nonneg (mul_nonneg hC hτ)
        (hnn (⟨N, by omega⟩ : Fin (N + 1)))]
  have hsum : (∑ i ∈ Finset.range N, C * τ * rhsn i) = ∑ i : Fin N, C * τ * rhs i := by
    rw [Finset.sum_range fun i => C * τ * rhsn i]
    apply Finset.sum_congr rfl
    intro i _; simp only [hrhsn_def, dif_pos i.isLt]
  apply Finset.sup'_le
  intro k _
  have hk := forward_estimate_uniform eXn rhsn C τ hC hτ hrhsn hX0n hrecn N k.val (by omega)
  rw [hval k.val (by omega), hval 0 (by omega), hsum] at hk
  simpa using hk

/-- **Uniform backward stability** for an energy sequence `eY_k = E‖δY_k‖²` on the nodes: from the
per-step recursion `hrec`, the maximum over the `N + 1` nodes is bounded by the terminal energy
plus the cumulative right-hand side, `max_k eY_k ≤ (1 + Cτ)^N (eY_N + ∑_i Cτ rhs_i)`; this is the
form of the backward part of the true discrete error `Dπ` of Definition 3.10. -/
theorem backward_sup_stability_of_recursion {N : ℕ} (eY : Fin (N + 1) → ℝ) (rhs : Fin N → ℝ)
    (C τ : ℝ)
    (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hrhs : ∀ i, 0 ≤ rhs i) (hnn : ∀ k, 0 ≤ eY k)
    (hrec : ∀ i : Fin N, eY i.castSucc ≤ (1 + C * τ) * eY i.succ + C * τ * rhs i) :
    Finset.univ.sup' Finset.univ_nonempty eY
      ≤ (1 + C * τ) ^ N * (eY (Fin.last N) + ∑ i : Fin N, C * τ * rhs i) := by
  classical
  set aN : ℕ → ℝ := fun j => eY ⟨min j N, by omega⟩ with haN
  set bN : ℕ → ℝ := fun j => if h : j < N then C * τ * rhs ⟨j, h⟩ else 0 with hbN
  have hval : ∀ j (hj : j ≤ N), aN j = eY ⟨j, by omega⟩ := by
    intro j hj; simp only [haN]; congr 1; exact Fin.ext (min_eq_left hj)
  have hbnn : ∀ j, 0 ≤ bN j := by
    intro j; simp only [hbN]; split
    · exact mul_nonneg (mul_nonneg hC hτ) (hrhs _)
    · exact le_refl 0
  have hann : ∀ j, 0 ≤ aN j := fun j => hnn _
  have hstep : ∀ j, aN j ≤ (1 + C * τ) * aN (j + 1) + bN j := by
    intro j
    by_cases hj : j < N
    · rw [hval j (by omega), hval (j + 1) (by omega)]
      have hr := hrec ⟨j, hj⟩
      have e1 : (⟨j, hj⟩ : Fin N).castSucc = (⟨j, by omega⟩ : Fin (N + 1)) := by
        apply Fin.ext; simp [Fin.castSucc, Fin.castAdd, Fin.castLE]
      have e2 : (⟨j, hj⟩ : Fin N).succ = (⟨j + 1, by omega⟩ : Fin (N + 1)) := by
        apply Fin.ext; simp [Fin.succ]
      rw [e1, e2] at hr
      simp only [hbN, dif_pos hj]
      exact hr
    · have hmin1 : min (j + 1) N = N := by omega
      have hminj : min j N = N := by omega
      simp only [haN, hmin1, hminj, hbN, dif_neg hj]
      nlinarith [hnn (⟨N, by omega⟩ : Fin (N + 1)), mul_nonneg (mul_nonneg hC hτ)
        (hnn (⟨N, by omega⟩ : Fin (N + 1)))]
  have hsum : (∑ i ∈ Finset.range N, bN i) = ∑ i : Fin N, C * τ * rhs i := by
    rw [Finset.sum_range fun i => bN i]
    exact Finset.sum_congr rfl fun i _ => by simp only [hbN, dif_pos i.isLt]
  apply Finset.sup'_le
  intro k _
  have hk := backward_estimate_uniform aN bN (C * τ) (mul_nonneg hC hτ) hann hbnn N hstep k.val
    (by omega)
  rw [hval k.val (by omega), hsum] at hk
  have hlast : aN N = eY (Fin.last N) := by rw [hval N (by omega)]; rfl
  rw [hlast] at hk
  exact hk

end APosteriori.CoupledFBSDEJ
