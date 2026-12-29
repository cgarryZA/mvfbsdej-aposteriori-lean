/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NonlinearTerminalFullRate
import APosteriori.PaperSpec.NonlinearTerminalFullRate

/-!
# First-order path regularity with a nonlinear terminal condition: proof

The hypotheses are those of `nonlinear_terminal_jump_rate`, so the instance of
`nonlinear_terminal_jump_rate_hypotheses` satisfies them.

## Main statements

* `APosteriori.Acceptance.nonlinear_terminal_rate` — `Reg(τ) ≤ C τ`, with the constant
  `nlTermRegConst`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

universe u v w

/-- `Reg(τ)` of the scalar system with a nondecreasing Lipschitz terminal map is at most `C τ`,
for `C = (|σ₀|² + ‖h₀‖²) / (4 κ²) + 6 (T + d² + 1) M` and
`M = (1 + κ⁻²) (|σ₀|² + ‖h₀‖²) + κ⁻² sup_{t ≤ T} 𝔼|X_t|² + κ² sup_{t ≤ T} 𝔼|Y_t|²`. -/
theorem nonlinear_terminal_rate :
    APosteriori.PaperSpec.nonlinear_terminal_rate.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ d P _ D h𝒢₀ hind₀ T hT κ hκ g K hgm hgL σ₀ h₀ ξ₀ X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  exact ⟨nlTermRegConst P T κ σ₀ h₀ X Y, h.nlTermRegConst_ne_top,
    fun N => h.reg_nlTerm_le hT hκ hgm hgL.continuous N⟩

end APosteriori.Acceptance
