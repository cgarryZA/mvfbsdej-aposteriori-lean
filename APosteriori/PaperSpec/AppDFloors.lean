/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.RemD4Printed

/-!
# Remark D.1 of the a-posteriori paper: the computed floors and the determinant condition

Statement and equation numbers refer to the a-posteriori paper at `0f005307`. The `2 × 2`
dissipation matrix of the linear benchmark is `[[β₂ + c̄, −ā√c_G/2], [−ā√c_G/2, β₁]]`, its smallest
eigenvalue `λ_min` is `benchLambdaMin`, and it is positive definite exactly under the determinant
condition `(β₂ + c̄) β₁ > ā² c_G / 4`. The scalar settings are `G = 1` (so `c_G = 1`),
`ā = c̄ = 0.2` and `β₁ = β₂ = β ∈ {1, 2, 0.3}`.

## Main definitions

* `APosteriori.PaperSpec.rem_direct_benchmark_mono_floors` — the printed floors
  `0.95, 1.95, 0.25` as two-decimal lower bounds of `λ_min`.
-/

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.Spec

/-- Remark D.1, the computed floors ("For the scalar settings `β₁ = β₂ = 1, 2, 0.3` (at
`c_G = ν(E) = 1`) the computed floors are `0.95, 1.95, 0.25`"), a computed floor being a
two-decimal lower bound: at `G = 1`, `ā = c̄ = 0.2`, the smallest eigenvalue `λ(β)` of the
dissipation matrix with `β₁ = β₂ = β` satisfies `0.95 ≤ λ(1) < 0.96`, `1.95 ≤ λ(2) < 1.96` and
`0.25 ≤ λ(0.3) < 0.26`. -/
def rem_direct_benchmark_mono_floors : Prop :=
  let lam := fun β : ℝ => benchLambdaMin (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) β β
  (0.95 ≤ lam 1 ∧ lam 1 < 0.96) ∧ (1.95 ≤ lam 2 ∧ lam 2 < 1.96)
    ∧ (0.25 ≤ lam (3 / 10) ∧ lam (3 / 10) < 0.26)

end APosteriori.PaperSpec
