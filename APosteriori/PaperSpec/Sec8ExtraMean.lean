/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Benchmark

/-!
# §6.1.1 of the a-posteriori paper: the coupling commutes with the mean

Section and equation numbers refer to the a-posteriori paper at `aef0a71f`.

## Main definitions

* `APosteriori.PaperSpec.sec8_benchmark_mean_commute` — `G 𝔼X = 𝔼[G X]`.
-/

open MeasureTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

universe u

/-- §6.1.1, the mean of the coupled state ("The mean-field terms depend on the law only through
`G 𝔼X = 𝔼[GX]`"). For a coupling `G ∈ ℝ^{m×n}` and an integrable state `X : Ω → ℝⁿ` on a
measure space, `G (∫ X dP) = ∫ G X dP`. -/
def sec8_benchmark_mean_commute : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin n)), Integrable X P →
    GX G (∫ ω, X ω ∂P) = ∫ ω, GX G (X ω) ∂P

end APosteriori.PaperSpec
