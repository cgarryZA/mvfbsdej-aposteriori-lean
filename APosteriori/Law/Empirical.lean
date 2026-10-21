/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.Law.P2

/-!
# Empirical laws

The empirical law `(1/B) ∑_b δ_{x_b}` of `B ≥ 1` points of a normed space, as a law of finite
second moment.

## Main definitions

* `MVFBSDEJ.Law.P2.empirical` — the empirical law of `B ≥ 1` points.

## Main statements

* `APosteriori.Law.lintegral_empiricalMeasure` — integrating against the empirical measure is
  averaging over the points.
-/

open MeasureTheory
open scoped ENNReal

namespace APosteriori.Law
open MVFBSDEJ APosteriori MVFBSDEJ.Law APosteriori.Law

variable {E : Type*} [MeasurableSpace E] {B : ℕ}

/-- The empirical measure `(1/B) ∑_b δ_{x_b}` of `B` points. -/
noncomputable def empiricalMeasure (x : Fin B → E) : Measure E :=
  (B : ℝ≥0∞)⁻¹ • ∑ b, Measure.dirac (x b)

/-- Integrating a function against the empirical measure is averaging its values at the
points. -/
theorem lintegral_empiricalMeasure (x : Fin B → E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂empiricalMeasure x = (B : ℝ≥0∞)⁻¹ * ∑ b, f (x b) := by
  rw [empiricalMeasure, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac' _ hf, smul_eq_mul]

theorem isProbabilityMeasure_empiricalMeasure [NeZero B] (x : Fin B → E) :
    IsProbabilityMeasure (empiricalMeasure x) := by
  constructor
  rw [empiricalMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne B) (ENNReal.natCast_ne_top B)

variable [NormedAddCommGroup E] [OpensMeasurableSpace E] [NeZero B]

/-- **The empirical law** `(1/B) ∑_b δ_{x_b}` of `B ≥ 1` points, of finite second moment. -/
noncomputable def _root_.MVFBSDEJ.Law.P2.empirical (x : Fin B → E) : P2 E where
  law := empiricalMeasure x
  isProbabilityMeasure := isProbabilityMeasure_empiricalMeasure x
  secondMoment_ne_top := by
    rw [secondMoment, lintegral_empiricalMeasure x (f := fun y => ENNReal.ofReal (‖y‖ ^ 2))
      (continuous_norm.pow 2).measurable.ennreal_ofReal]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast NeZero.ne B))
      (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)

end APosteriori.Law
