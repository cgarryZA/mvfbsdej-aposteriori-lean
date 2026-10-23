/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8SingleMark
import APosteriori.SingleMarkLp

/-!
# §6.1.4 of the a-posteriori paper: proofs for one integrand degree of freedom

## Main statements

* `APosteriori.Acceptance.sec8_contmark_single_mark` — when `L²(ν)` has dimension at most one,
  every jump integrand is a multiple of a nonzero profile and an error orthogonal to the profile is
  zero; a single mark gives dimension at most one.
* `APosteriori.Acceptance.sec8_contmark_single_mark_hypotheses` — its hypotheses hold at a mark of
  unit mass, with the constant profile `1`.
-/

open MeasureTheory Filter

namespace APosteriori.Acceptance
open APosteriori APosteriori.Acceptance

open APosteriori (ae_eq_const_of_smul_dirac)

universe v

/-- In a real vector space of dimension at most one, every vector is a multiple of a nonzero
vector. -/
theorem exists_eq_smul_of_rank_le_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hV : Module.rank ℝ V ≤ 1) {χ : V} (hχ : χ ≠ 0) (g : V) : ∃ r : ℝ, g = r • χ := by
  obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp hV
  obtain ⟨s, rfl⟩ := hv₀ χ
  obtain ⟨t, rfl⟩ := hv₀ g
  have hs : s ≠ 0 := by
    rintro rfl
    exact hχ (zero_smul ℝ v₀)
  exact ⟨t / s, by rw [smul_smul, div_mul_cancel₀ t hs]⟩

/-- **A single mark gives `dim L²(ν) ≤ 1`**: every element of `L²(c δ_{e₀})` is a multiple of any
nonzero one. -/
theorem rank_Lp_smul_dirac_le_one {E : Type v} [MeasurableSpace E] (e₀ : E) (c : ENNReal) :
    Module.rank ℝ (Lp ℝ 2 (c • Measure.dirac e₀)) ≤ 1 := by
  refine rank_le_one_iff.mpr ?_
  by_cases h : ∃ χ : Lp ℝ 2 (c • Measure.dirac e₀), χ ≠ 0
  · obtain ⟨χ, hχ⟩ := h
    obtain ⟨b, hb⟩ := ae_eq_const_of_smul_dirac e₀ c χ
    have hb0 : b ≠ 0 := by
      rintro rfl
      refine hχ (Lp.eq_zero_iff_ae_eq_zero.mpr ?_)
      filter_upwards [hb] with x hx
      simpa using hx
    refine ⟨χ, fun g => ?_⟩
    obtain ⟨a, ha⟩ := ae_eq_const_of_smul_dirac e₀ c g
    refine ⟨a / b, Lp.ext ?_⟩
    filter_upwards [ha, hb, Lp.coeFn_smul (a / b) χ] with x h1 h2 h3
    rw [h3, Pi.smul_apply, h2, h1, smul_eq_mul, div_mul_cancel₀ a hb0]
  · simp only [ne_eq, not_exists, not_not] at h
    exact ⟨0, fun g => ⟨1, by rw [h g, smul_zero]⟩⟩

/-- §6.1.4 and Table 6, off-profile errors need more than one integrand degree of freedom. -/
theorem sec8_contmark_single_mark : APosteriori.PaperSpec.sec8_contmark_single_mark.{v} := by
  refine ⟨fun {E} _ ν hν χ hχ => ?_, fun {E} _ e₀ c => rank_Lp_smul_dirac_le_one e₀ c⟩
  have hmult := exists_eq_smul_of_rank_le_one hν hχ
  refine ⟨hmult, fun δ hδ => ?_⟩
  obtain ⟨r, rfl⟩ := hmult δ
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hδ
  have hn : ‖χ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hχ)
  rw [(mul_eq_zero.mp hδ).resolve_right hn, zero_smul]

/-- **The hypotheses of the off-profile statement hold at a single mark**: for a mark `0 ∈ ℝ` of
unit mass, `L²(ν)` has dimension at most one and carries the nonzero constant profile `1`. -/
theorem sec8_contmark_single_mark_hypotheses :
    Module.rank ℝ (Lp ℝ 2 ((1 : ENNReal) • Measure.dirac (0 : ℝ))) ≤ 1
      ∧ ∃ χ : Lp ℝ 2 ((1 : ENNReal) • Measure.dirac (0 : ℝ)), χ ≠ 0 := by
  have hs : ((1 : ENNReal) • Measure.dirac (0 : ℝ)) {0} ≠ ⊤ := by simp
  refine ⟨rank_Lp_smul_dirac_le_one 0 1,
    indicatorConstLp 2 (measurableSet_singleton 0) hs (1 : ℝ), ?_⟩
  rw [← norm_ne_zero_iff, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp [Measure.real]

end APosteriori.Acceptance
