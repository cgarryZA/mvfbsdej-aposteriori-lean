/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Data.Real.Basic
import Mathlib.Order.MinMax

/-!
# Appendix A.1 of the a-posteriori paper: the coercivity floor of the stability proof

Statement and equation numbers refer to the a-posteriori paper at `0f005307`. After the rank
closure of Appendix A.1 the proof of Proposition 3.5 sets the coercivity floor `μ⋆` by the rank
case of `G ∈ ℝ^{m×n}`: `β₁` when `n > m`, `min{α, β₂}` when `m > n` and `max{β₁, min{α, β₂}}`
when `n = m`, running the estimate through the branch with the larger available floor; the floor
`min{α, β₂}` is that of Case B, which the rank closure defines with `α, β₂ > 0`.

## Main definitions

* `APosteriori.PaperSpec.app_rank_floor` — under the sign and rank conditions of
  Assumption 2.5 the floor `μ⋆` is positive in every rank case, and `α > 0` wherever the floor
  `min{α, β₂}` is the one in use.
-/

namespace APosteriori.PaperSpec
open APosteriori APosteriori.PaperSpec

/-- Appendix A.1, the coercivity floor `μ⋆` of the proof of Proposition 3.5. For constants with
the sign and rank conditions of Assumption 2.5 (`α, β₁, β₂ ≥ 0`, `α + β₁ > 0`, `β₁ + β₂ > 0`,
`β₁ > 0` if `m < n` and `α, β₂ > 0` if `m > n`), the floor
`μ⋆ = β₁` (`n > m`), `min{α, β₂}` (`m > n`), `max{β₁, min{α, β₂}}` (`n = m`) is positive, and
`α > 0` wherever the floor `min{α, β₂}` is the one in use: when `m > n`, and when `n = m` and
`min{α, β₂}` is at least `β₁`. -/
def app_rank_floor : Prop :=
  ∀ (n m : ℕ) (α β₁ β₂ : ℝ), 0 ≤ α → 0 ≤ β₁ → 0 ≤ β₂ → 0 < α + β₁ → 0 < β₁ + β₂ →
    (m < n → 0 < β₁) → (n < m → 0 < α ∧ 0 < β₂) →
    0 < (if m < n then β₁ else if n < m then min α β₂ else max β₁ (min α β₂)) ∧
      (n < m → 0 < α) ∧ (n = m → β₁ ≤ min α β₂ → 0 < α)

end APosteriori.PaperSpec
