/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridTuple

/-!
# Residual energies against an exact solution, with Hilbert-valued integrands

For a candidate grid tuple with integrands in a real inner product space `H` against an exact
solution of the Euler scheme over the same drivers, the residual identities write the cumulative
residual paths through the errors, the drift sums, the increment sums `∑ⱼ Iⱼ δsⱼ`, `∑ⱼ Iⱼ δZⱼ`
and the martingale error. The increment sums are cumulative sums of node martingale differences,
so their energies are at most the sums of the per-node energies `τ E‖δsⱼ‖²`, `τ E‖δZⱼ‖²`, and
Cauchy–Schwarz bounds the drift sums. These are the residual bounds behind efficiency
(Theorem 4.1(i)).

## Main statements

* `HGridTuple.sum_mul_le_of_le`, `HGridTuple.norm_cum_smul_sq_le` — mesh sums and Cauchy–Schwarz
  on a cumulative drift.
* `HGridTuple.norm_cum_dsIncr_sq_le`, `HGridTuple.norm_cum_dzIncr_sq_le` — the energies of the
  increment sums.
* `HGridTuple.norm_CX_sq_le_raw`, `HGridTuple.norm_CY_sq_le_raw`, `HGridTuple.norm_rYT_sq_le_raw`
  — the residual energies against an exact solution.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

namespace HGridTuple
open APosteriori

variable {D : HGridDrivers μ N H} (Θ Θπ : HGridTuple D)

/-- Sums over the nodes of a bounded family against the mesh: `∑ⱼ τ Fⱼ ≤ N τ c`. -/
theorem sum_mul_le_of_le (F : Fin N → ℝ) {c : ℝ} (hF : ∀ j, F j ≤ c) :
    ∑ j, D.τ * F j ≤ (N : ℝ) * D.τ * c := by
  calc ∑ j, D.τ * F j ≤ ∑ _j : Fin N, D.τ * c :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hF j) D.τ_nonneg
    _ = (N : ℝ) * D.τ * c := by simp [Finset.sum_const, mul_assoc]

/-- Cauchy–Schwarz on a cumulative drift: `‖∑_{j<i} τ vⱼ‖² ≤ N τ ∑ⱼ τ ‖vⱼ‖²`. -/
theorem norm_cum_smul_sq_le (v : Fin N → Lp ℝ 2 μ) (i : Fin (N + 1)) :
    ‖cum (fun j => D.τ • v j) i‖ ^ 2 ≤ (N : ℝ) * D.τ * ∑ j, D.τ * ‖v j‖ ^ 2 := by
  have hτ := D.τ_nonneg
  have hnn : ∀ j, 0 ≤ D.τ * (D.τ * ‖v j‖ ^ 2) := fun j =>
    mul_nonneg hτ (mul_nonneg hτ (sq_nonneg _))
  have h1 := norm_cum_sq_le_card_mul (fun j => D.τ • v j) i
  have h2 : cum (fun j => ‖D.τ • v j‖ ^ 2) i = cum (fun j => D.τ * (D.τ * ‖v j‖ ^ 2)) i := by
    unfold cum
    exact Finset.sum_congr rfl fun j _ => by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have h3 : cum (fun j => D.τ * (D.τ * ‖v j‖ ^ 2)) i ≤ ∑ j, D.τ * (D.τ * ‖v j‖ ^ 2) :=
    cum_le_sum hnn i
  have h4 : ((i : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have h5 : 0 ≤ cum (fun j => D.τ * (D.τ * ‖v j‖ ^ 2)) i := cum_nonneg hnn i
  have h6 : ∑ j, D.τ * (D.τ * ‖v j‖ ^ 2) = D.τ * ∑ j, D.τ * ‖v j‖ ^ 2 := by rw [Finset.mul_sum]
  calc ‖cum (fun j => D.τ • v j) i‖ ^ 2 ≤ (i : ℕ) * cum (fun j => ‖D.τ • v j‖ ^ 2) i := h1
    _ = (i : ℕ) * cum (fun j => D.τ * (D.τ * ‖v j‖ ^ 2)) i := by rw [h2]
    _ ≤ (N : ℝ) * cum (fun j => D.τ * (D.τ * ‖v j‖ ^ 2)) i := mul_le_mul_of_nonneg_right h4 h5
    _ ≤ (N : ℝ) * ∑ j, D.τ * (D.τ * ‖v j‖ ^ 2) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = (N : ℝ) * D.τ * ∑ j, D.τ * ‖v j‖ ^ 2 := by rw [h6, mul_assoc]

/-- The cumulative forward-increment error has energy at most `∑ⱼ τ E‖δsⱼ‖²`. -/
theorem norm_cum_dsIncr_sq_le (i : Fin (N + 1)) :
    ‖cum (Θ.dsIncr Θπ) i‖ ^ 2 ≤ ∑ j, D.τ * Θ.eδs Θπ j := by
  rw [(Θ.isNodeMartingaleDifference_dsIncr Θπ).norm_cum_sq D.mono]
  refine (cum_le_sum (fun _ => sq_nonneg _) i).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun j _ => Θ.norm_dsIncr_sq Θπ j

/-- The cumulative backward-increment error has energy at most `∑ⱼ τ E‖δZⱼ‖²`. -/
theorem norm_cum_dzIncr_sq_le (i : Fin (N + 1)) :
    ‖cum (Θ.dzIncr Θπ) i‖ ^ 2 ≤ ∑ j, D.τ * Θ.eδZ Θπ j := by
  rw [(Θ.isNodeMartingaleDifference_dzIncr Θπ).norm_cum_sq D.mono]
  refine (cum_le_sum (fun _ => sq_nonneg _) i).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun j _ => Θ.norm_dzIncr_sq Θπ j

/-- The terminal residual against an exact solution: `‖rʸ_T‖² ≤ 2 (‖δY_N‖² + ‖δg‖²)`. -/
theorem norm_rYT_sq_le_raw (hπ : Θπ.IsScheme) :
    ‖Θ.rYT‖ ^ 2 ≤ 2 * (‖Θ.dY Θπ (Fin.last N)‖ ^ 2 + ‖Θ.dg Θπ‖ ^ 2) := by
  have heq : Θ.rYT = Θ.dY Θπ (Fin.last N) - Θ.dg Θπ + Θπ.rYT := by
    simp only [rYT, dY, dg]; abel
  rw [heq, hπ.rYT_eq_zero, add_zero]
  exact norm_sub_sq_le_two (Θ.dY Θπ (Fin.last N)) (Θ.dg Θπ)

/-- The cumulative forward residual against an exact solution, through the error energies and
the coefficient differences: `‖Cˣᵢ‖² ≤ 4 (‖δXᵢ₊₁‖² + ‖δX₀‖² + T ∑ⱼ τ ‖δbⱼ‖² + ∑ⱼ τ E‖δsⱼ‖²)`. -/
theorem norm_CX_sq_le_raw (hπ : Θπ.IsScheme) (i : Fin N) :
    ‖Θ.CX i‖ ^ 2 ≤ 4 * (‖Θ.dX Θπ i.succ‖ ^ 2 + ‖Θ.dX Θπ 0‖ ^ 2
      + (N : ℝ) * D.τ * ∑ j, D.τ * ‖Θ.db Θπ j‖ ^ 2 + ∑ j, D.τ * Θ.eδs Θπ j) := by
  rw [Θ.CX_eq Θπ hπ i, cum_add, sub_add_eq_sub_sub]
  have h4 := norm_sub_sub_sub_sq_le (Θ.dX Θπ i.succ) (Θ.dX Θπ 0)
    (cum (fun j => D.τ • Θ.db Θπ j) i.succ) (cum (Θ.dsIncr Θπ) i.succ)
  have hc1 := norm_cum_smul_sq_le (D := D) (Θ.db Θπ) i.succ
  have hc2 := Θ.norm_cum_dsIncr_sq_le Θπ i.succ
  linarith

/-- The cumulative backward residual against an exact solution, through the error energies and
the driver differences:
`‖Cʸᵢ‖² ≤ 4 (‖δYᵢ₊₁‖² + ‖δY₀‖² + 2 (T ∑ⱼ τ ‖δfⱼ‖² + ∑ⱼ τ E‖δZⱼ‖²) + ‖δM_N‖²)`. -/
theorem norm_CY_sq_le_raw [IsProbabilityMeasure μ] (hπ : Θπ.IsScheme) (i : Fin N) :
    ‖Θ.CY i‖ ^ 2 ≤ 4 * (‖Θ.dY Θπ i.succ‖ ^ 2 + ‖Θ.dY Θπ 0‖ ^ 2
      + 2 * ((N : ℝ) * D.τ * ∑ j, D.τ * ‖Θ.df Θπ j‖ ^ 2 + ∑ j, D.τ * Θ.eδZ Θπ j)
      + ‖Θ.dM Θπ (Fin.last N)‖ ^ 2) := by
  rw [Θ.CY_eq Θπ hπ i, cum_sub]
  have h4 := norm_sub_add_sub_sq_le (Θ.dY Θπ i.succ) (Θ.dY Θπ 0)
    (cum (fun j => D.τ • Θ.df Θπ j) i.succ - cum (Θ.dzIncr Θπ) i.succ) (Θ.dM Θπ i.succ)
  have h5 := norm_sub_sq_le_two (cum (fun j => D.τ • Θ.df Θπ j) i.succ)
    (cum (Θ.dzIncr Θπ) i.succ)
  have hc1 := norm_cum_smul_sq_le (D := D) (Θ.df Θπ) i.succ
  have hc2 := Θ.norm_cum_dzIncr_sq_le Θπ i.succ
  have hMi := Θ.norm_dM_sq_le Θπ i.succ
  linarith

end HGridTuple

end APosteriori.CoupledFBSDEJ
