/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecDefect
/-!
# Positivity of the reliability constant

For `G` of full rank with `m, n ≥ 1` and nonnegative `L, T, α, β₂`, the reliability constant
`C_rel = constRelOfRank G L T α β₁ β₂` of Theorem 4.1(ii) is positive.

## Main statements

* `constRelOfRank_pos` — the reliability constant is positive.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver MVFBSDEJ.Law
    APosteriori.Law MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
            MVFBSDEJ.WellPosedness.Enlarged APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-- The reliability constant is positive. -/
theorem constRelOfRank_pos {n m : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {L T α β₁ β₂ : ℝ}
    (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0) (hL : 0 ≤ L) (hT : 0 ≤ T) (hα : 0 ≤ α)
    (hβ₂ : 0 ≤ β₂) : 0 < constRelOfRank G L T α β₁ β₂ := by
  have := constOfRank_nonneg (β₁ := β₁) hG hm hn hL hT hα hβ₂
  unfold constRelOfRank
  positivity

end APosteriori.CoupledFBSDEJ
