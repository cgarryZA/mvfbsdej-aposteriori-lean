/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.Existence.CoeffBorelW2
import MVFBSDEJ.WellPosedness.Existence.OriginBound
import MVFBSDEJ.WellPosedness.System.DiagonalLipschitzH
import MVFBSDEJ.WellPosedness.System.PaperWeakS2
import MVFBSDEJ.WellPosedness.Existence.PaperAdmissible
import APosteriori.WellPosedness.System.Tuple
import APosteriori.WellPosedness.Stability.Sub
import APosteriori.WellPosedness.Stability.ForcingYoung
import APosteriori.Law.Triangle

/-!
# The integrals of (1.1) along a tuple of `ℍ²_weak` exist: further results

Results on the objects of `MVFBSDEJ.WellPosedness.Existence.PaperAdmissible` that this paper uses.

## Main statements

* `PaperWeakTuple.exists_paperAdmissible_of_diagonalLipschitzH` — a further result.
* `PaperWeakTuple.exists_paperAdmissible_of_coeffBorelW2` — the integrals of (1.1) along a tuple of
  `ℍ²_weak` exist, under (2.3).
-/

open MeasureTheory Filter Topology MVFBSDEJ.Law APosteriori.Law
open scoped NNReal ENNReal

namespace APosteriori.WellPosedness.System
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

open MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.WellPosedness.Stability
    APosteriori.WellPosedness.Stability
  MVFBSDEJ.WellPosedness.Existence LevyStochCalc.BSDEJ.Solves LevyStochCalc

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {T L : ℝ} {C : Coeffs ν n m d} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}

namespace PaperWeakTuple
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.System.PaperWeakTuple APosteriori.WellPosedness.System.PaperWeakTuple

variable (hΘ : PaperWeakTuple ℱ P ν T X Y Z U)
include hΘ

theorem
    _root_.MVFBSDEJ.WellPosedness.System.PaperWeakTuple.exists_paperAdmissible_of_diagonalLipschitzH
        (hT : 0 ≤ T)
    (hreg : CoeffRegular ℱ P T C) (horig : CoeffOrigin T C) (hL : DiagonalLipschitzH ℱ P T L C) :
    ∃ γ : Fin n → ℝ → Ω → E → ℝ, PaperAdmissible ℱ P T C X Y Z U γ :=
  hΘ.exists_paperAdmissible hT hreg horig hL.diagonalLipschitz

/-- **The integrals of (1.1) along a tuple of `ℍ²_weak` exist, under (2.3).** For `T ≥ 0`,
coefficients jointly Borel measurable on `[0, T] × H × P₂(H)` with the Hilbert-norm `W₂` on
`P₂(H)`, (2.3), satisfying Assumption 2.2 and Assumption 2.3 along the diagonal with the
Hilbert-norm `W₂`, and `Θ ∈ ℍ²_weak`, there is a representative `γ` of the jump coefficient with
which the integrals of (1.1) along `Θ` exist and `γ` represents `h(s, Θ⁻_s, ·, μ⁻_s)` in `L²(ν)`
at almost every time, almost surely. -/
theorem _root_.MVFBSDEJ.WellPosedness.System.PaperWeakTuple.exists_paperAdmissible_of_coeffBorelW2
    (hT : 0 ≤ T) (hmeas : CoeffBorelW2 T C)
    (horig : CoeffOrigin T C) (hL : DiagonalLipschitzH ℱ P T L C) :
    ∃ γ : Fin n → ℝ → Ω → E → ℝ, PaperAdmissible ℱ P T C X Y Z U γ :=
  hΘ.exists_paperAdmissible_of_diagonalLipschitzH hT (hmeas.toCoeffBorel.coeffRegular ℱ P) horig
    hL

end PaperWeakTuple

end APosteriori.WellPosedness.System
