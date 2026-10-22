/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridVectorReliabilityMesh

/-!
# The efficiency constant

The efficiency estimate of Theorem 4.1(i), for coefficients with the Lipschitz constant `L` of
Assumption 2.3, holds with the constant `C_eff = effConst (10 L²) T`, the efficiency constant of the
squared Lipschitz bounds with constant `10 L²` on the horizon `T`. In closed form

`effConst K T = 31 + K (24 T² + 20 T + 6)`,   `effConst (10 L²) T = 31 + L² (240 T² + 200 T + 60)`,

so for `L, T ≥ 0`

`C_eff ≤ 240 (1 + T)² (1 + L)²`,

the bound `C_eff ≲ (1 + T)² (1 + L)²` of Theorem 4.1(i).

## Main statements

* `GridTuple.effConst_ten_sq` — the closed form at `K = 10 L²`.
* `GridTuple.effConst_ten_sq_le` — `C_eff ≤ 240 (1 + T)² (1 + L)²`.
-/

open Filter Topology

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace GridTuple
open MVFBSDEJ APosteriori

/-- The efficiency constant at the squared Lipschitz constant `10 L²`:
`C_eff = 31 + L² (240 T² + 200 T + 60)`. -/
theorem effConst_ten_sq (L T : ℝ) :
    effConst (10 * L ^ 2) T = 31 + L ^ 2 * (240 * T ^ 2 + 200 * T + 60) := by
  unfold effConst
  ring

/-- **The efficiency constant of Theorem 4.1(i)**: for `L, T ≥ 0`,
`C_eff = effConst (10 L²) T ≤ 240 (1 + T)² (1 + L)²`. -/
theorem effConst_ten_sq_le {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) :
    effConst (10 * L ^ 2) T ≤ 240 * (1 + T) ^ 2 * (1 + L) ^ 2 := by
  have h : 240 * (1 + T) ^ 2 * (1 + L) ^ 2 - effConst (10 * L ^ 2) T
      = 209 + 480 * T + 240 * T ^ 2 + 480 * L * (1 + T) ^ 2 + L ^ 2 * (280 * T + 180) := by
    rw [effConst_ten_sq]
    ring
  have h0 : 0 ≤ 209 + 480 * T + 240 * T ^ 2 + 480 * L * (1 + T) ^ 2 + L ^ 2 * (280 * T + 180) := by
    positivity
  linarith

end GridTuple

end APosteriori.CoupledFBSDEJ
