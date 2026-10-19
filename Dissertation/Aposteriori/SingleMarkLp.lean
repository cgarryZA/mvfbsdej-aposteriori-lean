/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Function.L2Space

/-!
# `L²` of a single mark

Every element of `L²(c δ_{e₀})` is almost everywhere equal to a constant.

## Main statements

* `ae_eq_const_of_smul_dirac` — the elements of `L²(c δ_{e₀})` are constants.
-/

open MeasureTheory Filter

namespace Dissertation.Aposteriori

universe v

/-- Every element of `L²(c δ_{e₀})` is almost everywhere equal to a constant. -/
theorem ae_eq_const_of_smul_dirac {E : Type v} [MeasurableSpace E] (e₀ : E) (c : ENNReal)
    (f : Lp ℝ 2 (c • Measure.dirac e₀)) :
    ∃ a : ℝ, (f : E → ℝ) =ᵐ[c • Measure.dirac e₀] fun _ => a := by
  have hf := Lp.aestronglyMeasurable f
  refine ⟨hf.mk f e₀, hf.ae_eq_mk.trans ?_⟩
  have hm : MeasurableSet {x | hf.mk f x = hf.mk f e₀} :=
    hf.stronglyMeasurable_mk.measurable (measurableSet_singleton _)
  exact Measure.ae_smul_measure ((ae_dirac_iff hm).mpr rfl) c

end Dissertation.Aposteriori
