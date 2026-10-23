/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.System.Operators

/-!
# Appendix A.1 of the a-posteriori paper: the rank cases of the stability proof

Statement and equation numbers refer to the a-posteriori paper at `8d96ee2b`. The rank closure of
the proof of Proposition 3.5 names two cases for a coupling `G ∈ ℝ^{m×n}` of full rank and the
constants `α, β₁, β₂` of Assumption 2.5: Case A, `n ≥ m` with `β₁ > 0` and `Gᵀ` injective, and
Case B, `m ≥ n` with `α, β₂ > 0` and `G` injective.

## Main definitions

* `APosteriori.PaperSpec.app_rank_cases` — `Gᵀ` is injective when `n > m` and `G` when
  `m > n`, and Case A or Case B holds in every rank regime, in particular when `n = m`.
-/

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System

/-- Appendix A.1, the rank cases of the proof of Proposition 3.5. For `m, n ≥ 1`, a matrix
`G ∈ ℝ^{m×n}` of full rank and constants with the sign and rank conditions of Assumption 2.5
(`α, β₁, β₂ ≥ 0`, `α + β₁ > 0`, `β₁ + β₂ > 0`, `β₁ > 0` if `m < n` and `α, β₂ > 0` if `m > n`):
`Gᵀ` is injective when `n > m` and `G` is injective when `m > n`, and Case A (`n ≥ m`, `β₁ > 0`,
`Gᵀ` injective) or Case B (`m ≥ n`, `α, β₂ > 0`, `G` injective) holds; when `n = m` this is the
dichotomy of the rank closure of Appendix A.1. -/
def app_rank_cases : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n → ∀ G : Matrix (Fin m) (Fin n) ℝ, G.rank = min m n →
    ∀ α β₁ β₂ : ℝ, 0 ≤ α → 0 ≤ β₁ → 0 ≤ β₂ → 0 < α + β₁ → 0 < β₁ + β₂ →
    (m < n → 0 < β₁) → (n < m → 0 < α ∧ 0 < β₂) →
    (m < n → Function.Injective (ContinuousLinearMap.adjoint (GX G))) ∧
    (n < m → Function.Injective (GX G)) ∧
    ((m ≤ n ∧ 0 < β₁ ∧ Function.Injective (ContinuousLinearMap.adjoint (GX G))) ∨
      (n ≤ m ∧ 0 < α ∧ 0 < β₂ ∧ Function.Injective (GX G)))

end APosteriori.PaperSpec
