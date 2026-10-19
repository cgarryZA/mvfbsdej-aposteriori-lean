/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.Examples.MeanFieldWP

/-!
# Instances of the hypotheses of the statements of the well-posedness paper

For a statement with hypotheses, an instance the manuscript intends at which the hypotheses hold.

## Main statements

* `Dissertation.Acceptance.A.ass_G_hypotheses` — the hypotheses of the bounds of Assumption 2.4,
  at `m = n = 1` and `G = 1`.
-/

open MeasureTheory ProbabilityTheory

namespace Dissertation.Acceptance.A

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Existence
  Dissertation.WellPosedness.Enlarged Dissertation.WellPosedness.Stability LevyStochCalc

/-- The system of Example 5.1(i) with `n = d = 1`, `ν = δ₀` on `ℝ`, `β₁ = β₂ = β`, `σ_c = 0` and
`h_c = 0`. -/
local notation "sys " β:max =>
  affineCoeffs (ν := Measure.dirac (0 : ℝ)) (n := 1) (d := 1) β β 0 0

/-- The feedback perturbation `p_b = ε y`, `p_σ = ε z`, `p_h = ε u`, `p_f = 0` with `ε = 1/2`, as
the system of Example 5.1(i) with constants `(−1/2, 0)`. -/
local notation "feedback" =>
  affineCoeffs (ν := Measure.dirac (0 : ℝ)) (n := 1) (d := 1) (-(1 / 2)) 0 0 0

/-- **The hypotheses of the bounds of Assumption 2.4 hold** at `m = n = 1`, `G = 1`, which has
full rank. -/
theorem ass_G_hypotheses : 0 < (1 : ℕ) ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1 :=
  ⟨one_pos, rank_one_eq_min⟩

/-- The block `ℝ × ℝ × ℝ^{1×1} × ℝ` of the pointwise values `(x, y, z, u(e))` at `n = m = d = 1`. -/
local notation "Blk" => EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  × EuclideanSpace ℝ (Fin 1 × Fin 1) × EuclideanSpace ℝ (Fin 1)

end Dissertation.Acceptance.A
