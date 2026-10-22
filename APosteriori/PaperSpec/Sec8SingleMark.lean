/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Function.L2Space

/-!
# §8.1.4 of the a-posteriori paper: no off-profile error with a single mark

Statement and equation numbers refer to the a-posteriori paper at `7bff188a`. The benchmarks of
§8.1.1–§8.1.3 carry a single jump mark `e₀` of intensity mass `ν(E)`, so `ν = ν(E) δ_{e₀}`. An
off-profile error of the jump integrand is a direction of `L²(ν)` orthogonal to the exact profile.

## Main definitions

* `APosteriori.PaperSpec.sec8_contmark_single_mark` — with a single mark every jump integrand
  is a multiple of a nonzero profile, and an error orthogonal to the profile is zero.
-/

open MeasureTheory

namespace APosteriori.PaperSpec
open APosteriori APosteriori.PaperSpec

universe v

/-- §8.1.4, off-profile errors with a single mark ("The benchmarks above carry a single jump mark,
so `U_i` has one degree of freedom per step", and an off-profile error "is a pure mark-shape error
and cannot arise in a single-mark model"). For a single mark `e₀` of finite intensity mass `c`,
`ν = c δ_{e₀}`, and a nonzero profile `χ ∈ L²(ν)`: every element of `L²(ν)` is a multiple of `χ`,
and every `δ ∈ L²(ν)` orthogonal to `χ` is zero. -/
def sec8_contmark_single_mark : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] (e₀ : E) (c : ENNReal), c ≠ ⊤ →
    ∀ χ : Lp ℝ 2 (c • Measure.dirac e₀), χ ≠ 0 →
      (∀ g : Lp ℝ 2 (c • Measure.dirac e₀), ∃ r : ℝ, g = r • χ)
      ∧ ∀ δ : Lp ℝ 2 (c • Measure.dirac e₀), inner ℝ δ χ = 0 → δ = 0

end APosteriori.PaperSpec
