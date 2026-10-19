/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.Robustness.Perturb
import Dissertation.WellPosedness.Existence.CoeffBorelW2
import Dissertation.WellPosedness.Existence.OriginBound
import Dissertation.WellPosedness.System.DiagonalLipschitzH

/-!
# Assumption 2.2 and the measurability (2.3) of a perturbed system

In Corollary 3.6 of the well-posedness paper the perturbed system is
`(b₀ + p_b, σ₀ + p_σ, h₀ + p_h, f₀ + p_f, g)`. Its origin values are the sums of those of the
baseline and of the perturbation, so it satisfies Assumption 2.2 when both do. The cut-off of a sum
of coefficients is the sum of the cut-offs, so the joint Borel measurability (2.3) with the
Hilbert-norm `W₂` on `P₂(H)`, `CoeffBorelW2`, of the baseline and of the perturbation gives that
of the perturbed system.

## Main statements

* `coeffOrigin_perturb` — Assumption 2.2 for the perturbed system.
* `CoeffBorelW2.perturb` — (2.3) for the perturbed system.
-/

open MeasureTheory Filter Dissertation.Law
open scoped ENNReal

namespace Dissertation.WellPosedness.System

open Dissertation.WellPosedness.Existence

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {C p : Coeffs ν n m d}

/-! ### Assumption 2.2 -/

/-- **Assumption 2.2 for the perturbed system**: its origin values are the sums of those of the
baseline and of the perturbation, square integrable in time when both are. -/
theorem coeffOrigin_perturb {T : ℝ} (hC : CoeffOrigin T C) (hp : CoeffOrigin T p) :
    CoeffOrigin T (C.perturb p) where
  b_memLp := hC.b_memLp.add hp.b_memLp
  σ_memLp := hC.σ_memLp.add hp.σ_memLp
  h_memLp := hC.h_memLp.add hp.h_memLp
  f_memLp := hC.f_memLp.add hp.f_memLp

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
  {T L L' L₀ Lₚ : ℝ}

/-! ### (2.3) -/

variable {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ₀ γp : Fin n → ℝ → Ω → E → ℝ}

/-- The sum of two maps measurable into the Borel σ-algebra of a space with measurable addition is
measurable. -/
private theorem measurable_borel_add {α W : Type*} {mα : MeasurableSpace α} [TopologicalSpace W]
    [MeasurableSpace W] [BorelSpace W] [Add W] [MeasurableAdd₂ W] {f g : α → W}
    (hf : Measurable[mα, borel W] f) (hg : Measurable[mα, borel W] g) :
    Measurable[mα, borel W] fun a => f a + g a := by
  rw [← BorelSpace.measurable_eq (α := W)] at hf hg ⊢
  exact hf.add hg

/-- **(2.3) with the Hilbert-norm `W₂` for the perturbed system**, from (2.3) for the baseline and
for the perturbation. -/
theorem _root_.Dissertation.WellPosedness.Existence.CoeffBorelW2.perturb {T : ℝ}
    (hC : CoeffBorelW2 T C) (hp : CoeffBorelW2 T p) : CoeffBorelW2 T (C.perturb p) where
  b_meas := measurable_borel_add hC.b_meas hp.b_meas
  σ_meas := measurable_borel_add hC.σ_meas hp.σ_meas
  h_meas := measurable_borel_add hC.h_meas hp.h_meas
  f_meas := measurable_borel_add hC.f_meas hp.f_meas

end Dissertation.WellPosedness.System
