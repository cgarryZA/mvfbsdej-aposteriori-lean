/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridVectorReliabilityAux

/-!
# Reliability from a stability estimate in the vector model with Hilbert-valued integrands

Let `H = HB × HJ` with the `L²` product norm — at a Lévy driver `H = ℝᵈ × L²(ν)`, with Brownian
integrands in `ℝᵈ` and jump integrands in `L²(ν)` — with an `L²` increment step `Iᵢ` at each
node, and let `G ∈ ℝ^{m×n}` be the coupling matrix. For a vector candidate `Θ`, an exact vector
solution `Θπ` and coefficient values `c` along the scheme-following tuple `Θ̄` of `Θ`, the true
discrete error `Dπ` of the a-posteriori record is the error
`max E|δXₖ|² + max E|δYₖ|² + ∑ τ (E|δZᵢ|²_F + E‖δUᵢ‖²_{L²(ν)}) + E|δM_N|²` of the candidate, and
the a posteriori estimator `Eπ` is `E|rˣ₀|² + E|rʸ_T|² + max E|Cˣ|² + max E|Cʸ|²`.

Reliability (Theorem 4.1(ii)) reduces to a stability estimate of `Θπ` against `Θ̄`, which solves the
scheme perturbed by the coefficient defects of the candidate: under the vector Lipschitz bounds
with constant `L` of the candidate against `Θ̄`, a stability estimate with constant `C ≥ 0` along
that pair gives `Dπ ≤ (4 + 2 C (9 + 4L + 6LT)) Eπ`, `T = N τ`.

## Main statements

* `HVecTuple.Dpi_eq`, `HVecTuple.Epi_eq`, `HVecTuple.Dpi_nonneg`, `HVecTuple.Epi_nonneg` — the
  a-posteriori record through the aggregates of the vector tuple.
* `HVecTuple.reliability_of_stability` — the reliability bound from a stability estimate along
  the scheme-following tuple.
-/

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N : ℕ}

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {HB HJ : Type*} [NormedAddCommGroup HB] [InnerProductSpace ℝ HB]
  [NormedAddCommGroup HJ] [InnerProductSpace ℝ HJ] {D : HGridDrivers μ N (WithLp 2 (HB × HJ))}
  {n m : ℕ} (Θ Θπ : HVecTuple D n m) (c : HVecCoeffData D n m)

/-! ### The a-posteriori record through the aggregates -/

section Record

/-- The true discrete error is the error `max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² +
E|δM_N|²` of the vector candidate against the exact vector solution. -/
theorem Dpi_eq :
    (Θ.apostOf Θπ).Dpi = Θ.Xmax Θπ + Θ.Ymax Θπ + Θ.SZU Θπ + Θ.eMN Θπ := by
  change Θ.Xmax Θπ + Θ.Ymax Θπ + (∑ i, D.τ * (Θ.eZ Θπ i + Θ.eU Θπ i)) + Θ.eMN Θπ = _
  simp only [eZ_add_eU]
  rfl

/-- `Dπ ≥ 0`. -/
theorem Dpi_nonneg : 0 ≤ (Θ.apostOf Θπ).Dpi := (Θ.le_Dpi Θπ).2.2.2.2

variable [NeZero N]

/-- The a posteriori estimator is `E|rˣ₀|² + E|rʸ_T|² + max E|Cˣ|² + max E|Cʸ|²`. -/
theorem Epi_eq :
    (Θ.apostOf Θπ).Epi = ∑ a, ‖(Θ.fwdTuple a).rX0 (Θπ.fwdTuple a)‖ ^ 2
      + ∑ c', ‖(Θ.bwdTuple c').rYT‖ ^ 2 + Θ.cX + Θ.cY :=
  rfl

/-- `Eπ ≥ 0`. -/
theorem Epi_nonneg : 0 ≤ (Θ.apostOf Θπ).Epi := by
  rw [Epi_eq]
  have h1 : 0 ≤ ∑ a, ‖(Θ.fwdTuple a).rX0 (Θπ.fwdTuple a)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ c', ‖(Θ.bwdTuple c').rYT‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [Θ.cX_nonneg, Θ.cY_nonneg]

/-- The reliability bound from a stability estimate of the exact vector solution against the
scheme-following tuple: if
`max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|² ≤ C (E|δX₀|² + E|ζ|² + P)` along
that pair, `C ≥ 0`, then `Dπ ≤ (4 + 2 C (9 + 4L + 6LT)) Eπ`, `T = N τ`. -/
theorem reliability_of_stability {L : ℝ} (hL : 0 ≤ L) (hLipC : Θ.LipschitzDiff (Θ.aux c) L)
    {C : ℝ} (hC : 0 ≤ C)
    (hstab : Θπ.Xmax (Θ.aux c) + Θπ.Ymax (Θ.aux c) + Θπ.SZU (Θ.aux c) + Θπ.eMN (Θ.aux c)
      ≤ C * Θπ.dataSq (Θ.aux c) (Θ.auxPert c)) :
    (Θ.apostOf Θπ).Dpi
      ≤ (4 + 2 * C * (9 + 4 * L + 6 * L * ((N : ℝ) * D.τ))) * (Θ.apostOf Θπ).Epi := by
  rw [Dpi_eq, Epi_eq]
  exact Θ.error_le_of_stability Θπ c hL hLipC hC hstab

end Record

end HVecTuple

end APosteriori.CoupledFBSDEJ
