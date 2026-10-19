/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.FullTupleReference
import Dissertation.Aposteriori.Spec.FullTuple

/-!
# The scalar Riccati recursion of the full-tuple-law benchmark

The scalar Riccati recursion `A_N = 1`, `Aᵢ = (A_{i+1} + τ β₂) / (1 + τ β₁ A_{i+1})` stays
positive for `τ, β₁, β₂ ≥ 0`.

## Main definitions

* `fullRicRec` — the recursion.

## Main statements

* `fullRicRec_pos` — its iterates are positive.
-/

open MeasureTheory ProbabilityTheory Filter

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ LevyStochCalc.Driver

/-! ### The Table 6 instance -/

/-- The scalar Riccati recursion `A_N = 1`, `Aᵢ = (A_{i+1} + τ β₂) / (1 + τ β₁ A_{i+1})`. -/
noncomputable def fullRicRec (τ β₁ β₂ : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  Fin.reverseInduction 1 fun _ a => (a + τ * β₂) / (1 + τ * β₁ * a)

theorem fullRicRec_pos {τ β₁ β₂ : ℝ} (hτ : 0 ≤ τ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {N : ℕ}
    (k : Fin (N + 1)) : 0 < fullRicRec τ β₁ β₂ N k := by
  induction k using Fin.reverseInduction with
  | last =>
    rw [fullRicRec, Fin.reverseInduction_last]
    exact one_pos
  | cast i ih =>
    rw [fullRicRec, Fin.reverseInduction_castSucc]
    rw [fullRicRec] at ih
    exact div_pos (by positivity) (by positivity)

end Dissertation.Aposteriori
