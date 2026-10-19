/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8SingleMark

/-!
# §8.1.4 of the a-posteriori paper: proofs for a single mark

## Main statements

* `Dissertation.Acceptance.B.ae_eq_const_of_smul_dirac` — every element of `L²(c δ_{e₀})` is almost
  everywhere constant.
* `Dissertation.Acceptance.B.sec8_contmark_single_mark` — with a single mark every jump integrand
  is a multiple of a nonzero profile, and an error orthogonal to the profile is zero.
* `Dissertation.Acceptance.B.sec8_contmark_single_mark_hypotheses` — its hypotheses hold at a mark
  of unit mass, with the constant profile `1`.
-/

open MeasureTheory Filter

namespace Dissertation.Acceptance.B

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

/-- §8.1.4, off-profile errors with a single mark. -/
theorem sec8_contmark_single_mark : PaperSpec.B.sec8_contmark_single_mark.{v} := by
  intro E _ e₀ c _ χ hχ
  obtain ⟨b, hb⟩ := ae_eq_const_of_smul_dirac e₀ c χ
  have hb0 : b ≠ 0 := by
    rintro rfl
    refine hχ (Lp.eq_zero_iff_ae_eq_zero.mpr ?_)
    filter_upwards [hb] with x hx
    simpa using hx
  have hmult : ∀ g : Lp ℝ 2 (c • Measure.dirac e₀), ∃ r : ℝ, g = r • χ := by
    intro g
    obtain ⟨a, ha⟩ := ae_eq_const_of_smul_dirac e₀ c g
    refine ⟨a / b, Lp.ext ?_⟩
    filter_upwards [ha, hb, Lp.coeFn_smul (a / b) χ] with x h1 h2 h3
    rw [h3, Pi.smul_apply, h2, h1, smul_eq_mul, div_mul_cancel₀ a hb0]
  refine ⟨hmult, fun δ hδ => ?_⟩
  obtain ⟨r, rfl⟩ := hmult δ
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hδ
  have hn : ‖χ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hχ)
  rw [(mul_eq_zero.mp hδ).resolve_right hn, zero_smul]

/-- **The hypotheses of the single-mark statement hold**: a mark `0 ∈ ℝ` of unit mass carries the
nonzero constant profile `1`. -/
theorem sec8_contmark_single_mark_hypotheses :
    (1 : ENNReal) ≠ ⊤ ∧ ∃ χ : Lp ℝ 2 ((1 : ENNReal) • Measure.dirac (0 : ℝ)), χ ≠ 0 := by
  have hs : ((1 : ENNReal) • Measure.dirac (0 : ℝ)) {0} ≠ ⊤ := by simp
  refine ⟨ENNReal.one_ne_top, indicatorConstLp 2 (measurableSet_singleton 0) hs (1 : ℝ), ?_⟩
  rw [← norm_ne_zero_iff, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp [Measure.real]

end Dissertation.Acceptance.B
