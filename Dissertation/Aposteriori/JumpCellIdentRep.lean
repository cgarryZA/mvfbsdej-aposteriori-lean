/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.JumpCellIdent
import Dissertation.Aposteriori.LpJointRepresentative

/-!
# The representative of a random mark profile is a cell mark

Every strongly `m`-measurable random mark profile `a : Ω → L²(ν)` has a representative `u`, given
by `lpRep`, measurable for `m ⊗ 𝓔` and with `u(ω, ·) = a ω` `ν`-almost everywhere for every `ω`.
When `a` is square integrable, `u` is a cell mark for `m`.

## Main statements

* `isCellMark_lpRep` — the representative of a square-integrable random mark profile is a cell
  mark.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Dissertation.Aposteriori

open LevyStochCalc LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated
  Dissertation.CoupledFBSDEJ Dissertation.OneStep

universe u v w

section Representative

variable {Ω : Type u} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} {ν : Measure E}

/-- **The representative of a square-integrable random mark profile is a cell mark.** For a
square-integrable, strongly `m`-measurable `a : Ω → L²(ν)`, its representative `u` given by
`lpRep` is measurable for `m ⊗ 𝓔` and `𝔼 ∫_E u² dν = 𝔼 ‖a‖² < ∞`. -/
theorem isCellMark_lpRep {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P) (ham : StronglyMeasurable[m] a) :
    IsCellMark m P ν (lpRep ham) :=
  isCellMark_of_ae_eq (measurable_uncurry_lpRep ham) ha
    (ae_of_all _ fun ω => (lpRep_ae_eq ham ω).symm)

end Representative

end Dissertation.Aposteriori
