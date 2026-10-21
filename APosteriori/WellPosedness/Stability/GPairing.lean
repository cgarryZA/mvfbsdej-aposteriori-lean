/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.Stability.SampleEnergy
import MVFBSDEJ.WellPosedness.Stability.GPairing

/-!
# `G`-pairings: Young's inequality and integrability on the window: further results

Results on the objects of `MVFBSDEJ.WellPosedness.Stability.GPairing` that this paper uses.

## Main statements

* `Stability.gPairing_le` — a further result.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ENNReal

namespace APosteriori.WellPosedness.Stability
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.Stability APosteriori.WellPosedness.Stability

open LevyStochCalc.BSDEJ.Solves LevyStochCalc MVFBSDEJ.WellPosedness.BrownianPoisson

universe u v w

/-! ### Young's inequality for `G`-pairings -/

section Algebra

variable {n m : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {gG η : ℝ}

theorem gPairing_le {d : ℕ}
    (hGn : ∀ x : Fin n → ℝ, (G *ᵥ x) ⬝ᵥ (G *ᵥ x) ≤ gG ^ 2 * (x ⬝ᵥ x)) (hη : 0 < η)
    (b : Fin n → ℝ) (s : Fin n → Fin d → ℝ) (f : Fin m → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ)
    (z : Fin m → Fin d → ℝ) {J JW JQ : ℝ} (hJ : J ≤ η * JW + gG ^ 2 / (4 * η) * JQ) :
    b ⬝ᵥ (Gᵀ *ᵥ y) + ∑ j, (fun i => s i j) ⬝ᵥ (Gᵀ *ᵥ fun k => z k j) - f ⬝ᵥ (G *ᵥ x) + J
      ≤ η * (x ⬝ᵥ x + y ⬝ᵥ y + ∑ k, z k ⬝ᵥ z k + JW)
        + gG ^ 2 / (4 * η) * (b ⬝ᵥ b + ∑ i, s i ⬝ᵥ s i + JQ + f ⬝ᵥ f) := by
  have h1 : b ⬝ᵥ (Gᵀ *ᵥ y) ≤ η * (y ⬝ᵥ y) + gG ^ 2 / (4 * η) * (b ⬝ᵥ b) := by
    rw [dotProduct_transpose_mulVec]
    exact mulVec_dotProduct_le hGn hη b y
  have h2 : ∑ j, (fun i => s i j) ⬝ᵥ (Gᵀ *ᵥ fun k => z k j)
      ≤ η * ∑ k, z k ⬝ᵥ z k + gG ^ 2 / (4 * η) * ∑ i, s i ⬝ᵥ s i := by
    rw [← sum_col_dotProduct_self z, ← sum_col_dotProduct_self (m := n) s, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [dotProduct_transpose_mulVec]
    exact mulVec_dotProduct_le hGn hη _ _
  have h3 := neg_dotProduct_mulVec_le hGn hη f x
  nlinarith

end Algebra

/-! ### Pairings of square-integrable coordinates -/

section Pairing

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end Pairing

/-! ### The window and the marked window -/

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} {ν : Measure E} [SigmaFinite ν] {T : ℝ}

end APosteriori.WellPosedness.Stability
