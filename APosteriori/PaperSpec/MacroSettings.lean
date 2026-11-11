/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.System.FullRank

/-!
# The smallest singular values of the vector rank cases

Statement and equation numbers refer to the a-posteriori paper at `aef0a71f`. The vector rank cases
of §6.1.1 take the coupling matrices `G = (1, 0.5)` for `(n, m) = (2, 1)`,
`G = [[1, 0.3], [0.2, 1]]` for `(n, m) = (2, 2)` and `G = (1, 0.5)ᵀ` for `(n, m) = (1, 2)`, and
the generated macros of `results-macros.tex` (lines 15–31) record `s_min(G)`, `s_min(G)²` and
`c_G = s_min(G)⁻²` for each, to the printed digits. The smallest singular value is
`MVFBSDEJ.WellPosedness.System.sMin`. A value printed with `k` decimals is read as the value
rounded to `k` decimals: it lies within half a unit of the `k`-th decimal of the exact value.

## Main definitions

* `APosteriori.PaperSpec.macros_settings_smin` — `s_min(G)`, `s_min(G)²` and `c_G` of the three
  coupling matrices.
-/

namespace APosteriori.PaperSpec
open MVFBSDEJ.WellPosedness.System

/-- `results-macros.tex` lines 15–31, the smallest singular values of the coupling matrices of the
vector rank cases. For `G = (1, 0.5)` and for `G = (1, 0.5)ᵀ`: `s_min(G)² = 1.25`,
`s_min(G) = √1.25`, which is `1.118` to three decimals, and `c_G = s_min(G)⁻² = 0.8`. For
`G = [[1, 0.3], [0.2, 1]]`: `s_min(G)² = (2.13 − √1.0025) / 2`, and `s_min(G)`, `s_min(G)²`
and `c_G` are `0.75125`, `0.56438` and `1.7719` to five, five and four decimals. -/
def macros_settings_smin : Prop :=
  let Gwide : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0.5]
  let Gsquare : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0.3; 0.2, 1]
  let Gtall : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0.5]
  (sMin Gwide ^ 2 = 1.25 ∧ sMin Gwide = √1.25 ∧ |sMin Gwide - 1.118| ≤ 0.0005
    ∧ (sMin Gwide ^ 2)⁻¹ = 0.8)
  ∧ (sMin Gsquare ^ 2 = (2.13 - √1.0025) / 2 ∧ |sMin Gsquare - 0.75125| ≤ 0.000005
    ∧ |sMin Gsquare ^ 2 - 0.56438| ≤ 0.000005 ∧ |(sMin Gsquare ^ 2)⁻¹ - 1.7719| ≤ 0.00005)
  ∧ (sMin Gtall ^ 2 = 1.25 ∧ sMin Gtall = √1.25 ∧ |sMin Gtall - 1.118| ≤ 0.0005
    ∧ (sMin Gtall ^ 2)⁻¹ = 0.8)

end APosteriori.PaperSpec
