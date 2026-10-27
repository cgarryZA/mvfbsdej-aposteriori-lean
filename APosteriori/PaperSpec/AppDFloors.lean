/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.RemD4Printed

/-!
# Remark D.1 of the a-posteriori paper: the computed floors and the determinant condition

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`. The `2 × 2`
dissipation matrix of the linear benchmark is `M = [[β₂ + c̄, −|ā|√c_G/2], [−|ā|√c_G/2, β₁]]`, its
smallest eigenvalue `λ_min` is `benchLambdaMin`, and by Sylvester's criterion it is positive
definite exactly when `β₂ + c̄ > 0` and `(β₂ + c̄) β₁ > ā² c_G / 4`. The scalar settings are
`G = 1` (so `c_G = 1`), `ā = c̄ = 0.2` and `β₁ = β₂ = β ∈ {1, 2, 0.3}`.

## Main definitions

* `APosteriori.PaperSpec.rem_direct_benchmark_mono_floors` — the printed floors
  `0.95, 1.95, 0.25` as two-decimal lower bounds of `λ_min`.
-/

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.Spec

/-- Remark D.1, the floors ("For `β₁ = β₂ = 1, 2, 0.3` at `c_G = ν(E) = 1`, the eigenvalue floors
`λ_min(M)` are `0.95, 1.95, 0.25`"), a floor being a two-decimal lower bound: at `G = 1`,
`ā = c̄ = 0.2`, the smallest eigenvalue `λ(β)` of the dissipation matrix with `β₁ = β₂ = β`
satisfies `0.95 ≤ λ(1) < 0.96`, `1.95 ≤ λ(2) < 1.96` and `0.25 ≤ λ(0.3) < 0.26`. -/
def rem_direct_benchmark_mono_floors : Prop :=
  let lam := fun β : ℝ => benchLambdaMin (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) β β
  (0.95 ≤ lam 1 ∧ lam 1 < 0.96) ∧ (1.95 ≤ lam 2 ∧ lam 2 < 1.96)
    ∧ (0.25 ≤ lam (3 / 10) ∧ lam (3 / 10) < 0.26)

end APosteriori.PaperSpec
