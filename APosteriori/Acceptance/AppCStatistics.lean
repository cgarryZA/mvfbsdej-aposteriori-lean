/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppCStatistics

/-!
# The statistics of the law plug-in, Appendix C: proofs

## Main statements

* `APosteriori.Acceptance.rem_lawplugin_sample_split` — under sample splitting, conditioning
  on the first sample integrates out the second.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.Law APosteriori.Law

universe u v

/-- Appendix C, conditioning on an independent first sample integrates out the second. -/
theorem rem_lawplugin_sample_split : APosteriori.PaperSpec.rem_lawplugin_sample_split.{u, v} := by
  intro Θ _ Q _ Ξ _ P _ F hFm hFi
  have hm : MeasurableSpace.comap Prod.fst inferInstance
      ≤ (inferInstance : MeasurableSpace (Θ × Ξ)) := measurable_fst.comap_le
  have hG : StronglyMeasurable fun θ => ∫ x, F θ x ∂P :=
    hFm.stronglyMeasurable.integral_prod_right
  have hGi : Integrable (fun θ => ∫ x, F θ x ∂P) Q := hFi.integral_prod_left
  have hmap : (Q.prod P).map Prod.fst = Q := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hgi : Integrable (fun p : Θ × Ξ => ∫ x, F p.1 x ∂P) (Q.prod P) := by
    rw [← hmap] at hGi
    exact hGi.comp_measurable measurable_fst
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hFi (fun s _ _ => hgi.integrableOn)
    (fun s hs _ => ?_) ?_).symm
  · obtain ⟨B, hB, rfl⟩ := hs
    rw [← Set.prod_univ, setIntegral_prod _ hgi.integrableOn,
      setIntegral_prod _ hFi.integrableOn]
    simp only [Measure.restrict_univ, integral_const, probReal_univ, one_smul,
      Function.uncurry_apply_pair]
  · exact (hG.comp_measurable (comap_measurable Prod.fst)).aestronglyMeasurable

/-- **The hypotheses hold for a product loss of two Gaussian samples.** For `Q = P = N(0, 1)`
and `F(θ, x) = θ x`, `F` is jointly measurable and integrable for the product law. -/
theorem rem_lawplugin_sample_split_hypotheses :
    Measurable (Function.uncurry fun θ x : ℝ => θ * x)
      ∧ Integrable (Function.uncurry fun θ x : ℝ => θ * x)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  exact ⟨measurable_fst.mul measurable_snd, hi.mul_prod hi⟩

end APosteriori.Acceptance
