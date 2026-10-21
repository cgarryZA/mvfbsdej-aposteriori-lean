/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.Spec.Bridge22
import APosteriori.WellPosedness.Spec.Bridge25
import MVFBSDEJ.WellPosedness.Robustness.Regular
import MVFBSDEJ.WellPosedness.Robustness.JumpMargin
import MVFBSDEJ.WellPosedness.Examples.FullLawBeyond
import MVFBSDEJ.WellPosedness.Examples.MeanField
import MVFBSDEJ.WellPosedness.Existence.AffineExample
import APosteriori.WellPosedness.Existence.GlobalEnl
import MVFBSDEJ.WellPosedness.System.PaperUniquenessInt
import LevyStochCalc.Driver.GaussianInitial
import APosteriori.WellPosedness.System.Example

/-!
# The interior bound of Assumption 2.3 at deterministic inputs

A deterministic input `Θ = θ` has the Dirac mass `δ_θ` as its law, and the Hilbert-norm `W₂`
distance of `δ_θ` and `δ_θ'` is `|θ − θ'|_H`. Read at two deterministic inputs, the interior half
of Assumption 2.3 at a time `t` is therefore the pointwise bound
`|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)} + |θ − θ'|_H)`.

## Main statements

* `LipInteriorAt.forall_dirac` — the interior bound of Assumption 2.3 at a fixed time, at
  deterministic inputs.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law Matrix

namespace APosteriori.WellPosedness.Spec
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
    APosteriori.WellPosedness.Existence

/-! ### Assumption 2.3 at deterministic inputs -/

section Fails

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T L : ℝ}

/-- **The interior bound of Assumption 2.3 at a time `t`, at deterministic inputs**: for all
points `θ, θ'` of `H` with Dirac laws,
`|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)} + |θ − θ'|_H)`,
the coefficients evaluated at `t`. -/
theorem _root_.MVFBSDEJ.WellPosedness.Spec.LipInteriorAt.forall_dirac {C : Coeffs ν n m d} {t : ℝ}
    (h : LipInteriorAt ℱ P t L C)
    (θ θ' : TupleH ν n m d) :
    ‖C.b t θ (P2.dirac θ) - C.b t θ' (P2.dirac θ')‖
        + ‖C.σ t θ (P2.dirac θ) - C.σ t θ' (P2.dirac θ')‖
        + ‖C.h t θ (P2.dirac θ) - C.h t θ' (P2.dirac θ')‖
        + ‖C.f t θ (P2.dirac θ) - C.f t θ' (P2.dirac θ')‖
      ≤ L * (‖θ.1 - θ'.1‖ + ‖θ.2.1 - θ'.2.1‖ + ‖θ.2.2.1 - θ'.2.2.1‖
        + ‖θ.2.2.2 - θ'.2.2.2‖ + ‖toL2 (θ - θ')‖) := by
  obtain ⟨ω, hω⟩ := (h (fun _ => θ, lawP2 P fun _ => θ)
    (mk_mem_diagonalInputs stronglyMeasurable_const (memLp_const θ))
    (fun _ => θ', lawP2 P fun _ => θ')
    (mk_mem_diagonalInputs stronglyMeasurable_const (memLp_const θ'))).exists
  simpa only [lawP2_const, w2H_dirac_dirac] using hω

end Fails

end APosteriori.WellPosedness.Spec
