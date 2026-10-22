/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecEnlTheorems

/-!
# The Lipschitz constant of the linear generator

The linear generator `C_lin = (−β₁ Gᵀ y, −β₁ Gᵀ z, −β₁ Gᵀ u, β₂ G x, G x)` of the continuation of
Appendix A.3 is Lipschitz at the nodes and in the terminal bound of Assumption 2.3 with the
constant `L_lin = max(β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`.

## Main definitions

* `linLip` — the Lipschitz constant `L_lin = max(β₁ ‖G‖, β₂ ‖G‖, ‖G‖)` of the linear generator.
-/

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver MVFBSDEJ.Law
    APosteriori.Law MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
            MVFBSDEJ.WellPosedness.Enlarged APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

variable {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ)

/-- The Lipschitz constant `L_lin = max(β₁ ‖G‖, β₂ ‖G‖, ‖G‖)` of the linear generator at the
nodes and in the terminal bound of Assumption 2.3. -/
noncomputable def linLip : ℝ := max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖

end APosteriori.CoupledFBSDEJ
