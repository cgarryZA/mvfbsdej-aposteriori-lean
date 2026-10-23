/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Function.L2Space

/-!
# §6.1.4 of the a-posteriori paper: no off-profile error with one integrand degree of freedom

Statement and equation numbers refer to the a-posteriori paper at `8d96ee2b`. The jump integrand
of one step lies in `L²(ν)`, and its degrees of freedom are the dimension of `L²(ν)`. An
off-profile error of the jump integrand is a direction of `L²(ν)` orthogonal to the profile. The
benchmarks of §6.1.1–§6.1.3 carry a single jump mark `e₀` of intensity mass `ν(E)`, so
`ν = ν(E) δ_{e₀}`.

## Main definitions

* `APosteriori.PaperSpec.sec8_contmark_single_mark` — when `L²(ν)` has dimension at most one,
  every jump integrand is a multiple of a nonzero profile and an error orthogonal to the profile
  is zero; a single mark gives dimension at most one.
-/

open MeasureTheory

namespace APosteriori.PaperSpec
open APosteriori APosteriori.PaperSpec

universe v

/-- §6.1.4 and Table 6, off-profile errors need more than one integrand degree of freedom ("An
off-profile mark-shape perturbation requires more than one integrand degree of freedom"; "The
benchmarks above carry a single jump mark, so `U_i` has one degree of freedom per step"; an
off-profile error "is a pure mark-shape error and cannot arise in a single-mark model"). For every
measure `ν` on a measurable space `E` with `dim L²(ν) ≤ 1` and every nonzero profile
`χ ∈ L²(ν)`: every element of `L²(ν)` is a multiple of `χ`, and every `δ ∈ L²(ν)` orthogonal to
`χ` is zero. A single mark `e₀` of intensity mass `c`, `ν = c δ_{e₀}`, has `dim L²(ν) ≤ 1`. -/
def sec8_contmark_single_mark : Prop :=
  (∀ {E : Type v} [MeasurableSpace E] (ν : Measure E), Module.rank ℝ (Lp ℝ 2 ν) ≤ 1 →
    ∀ χ : Lp ℝ 2 ν, χ ≠ 0 →
      (∀ g : Lp ℝ 2 ν, ∃ r : ℝ, g = r • χ) ∧ ∀ δ : Lp ℝ 2 ν, inner ℝ δ χ = 0 → δ = 0)
  ∧ ∀ {E : Type v} [MeasurableSpace E] (e₀ : E) (c : ENNReal),
    Module.rank ℝ (Lp ℝ 2 (c • Measure.dirac e₀)) ≤ 1

end APosteriori.PaperSpec
