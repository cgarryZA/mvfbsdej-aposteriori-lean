/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.AppCStatistics

/-!
# The statistics of the law plug-in, Appendix C: proofs

## Main statements

* `Dissertation.Acceptance.B.rem_lawplugin_sample_split` — under sample splitting, conditioning
  on the first sample integrates out the second.
* `Dissertation.Acceptance.B.rem_lawplugin_no_dimension_free_rate` — a bounded second moment gives
  no rate for the `W₂` distance of empirical laws that is uniform in the dimension.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Dissertation.Acceptance.B

open Dissertation.Law

universe u v

/-- Appendix C, conditioning on an independent first sample integrates out the second. -/
theorem rem_lawplugin_sample_split : PaperSpec.B.rem_lawplugin_sample_split.{u, v} := by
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

/-- Distinct standard basis vectors are at squared distance `2`. -/
theorem norm_single_sub_single_sq {d : ℕ} {i k : Fin d} (h : i ≠ k) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))
      - EuclideanSpace.single k 1‖ ^ 2 = 2 := by
  rw [@norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single,
    EuclideanSpace.inner_single_left, PiLp.single_apply, if_neg h]
  norm_num

/-- Appendix C, no dimension-free rate from a second-moment bound alone. -/
theorem rem_lawplugin_no_dimension_free_rate :
    PaperSpec.B.rem_lawplugin_no_dimension_free_rate := by
  intro N _
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  haveI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  set e : Fin (2 * N) → EuclideanSpace ℝ (Fin (2 * N)) := fun i => EuclideanSpace.single i 1
  refine ⟨2 * N, P2.empirical e, ?_, fun x => ?_⟩
  · -- the second moment is one
    change ∫ y, ‖y‖ ^ 2 ∂empiricalMeasure e ≤ 1
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => sq_nonneg ‖y‖)
      (by fun_prop), lintegral_empiricalMeasure e (f := fun y => ENNReal.ofReal (‖y‖ ^ 2))
      (by fun_prop)]
    simp only [e, PiLp.norm_single, norm_one, one_pow, ENNReal.ofReal_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne (2 * N)) (ENNReal.natCast_ne_top _),
      ENNReal.toReal_one]
  -- every coupling with an `N`-point law costs at least `1/4`
  set φ : EuclideanSpace ℝ (Fin (2 * N)) → ℝ≥0∞ := fun y =>
    ⨅ j, ENNReal.ofReal (‖y - x j‖ ^ 2) with hφ
  have hφm : Measurable φ := Measurable.iInf fun j => by fun_prop
  have hsum : (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤ ∑ i, φ (e i) := by
    classical
    set A := Finset.univ.filter fun i => ∃ j, ‖e i - x j‖ ^ 2 < 1 / 2
    have hA : A.card ≤ N := by
      have hinj : Set.InjOn (fun i => if h : ∃ j, ‖e i - x j‖ ^ 2 < 1 / 2 then h.choose else 0)
          A := by
        intro i hi k hk hik
        simp only [A, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi hk
        simp only [dif_pos hi, dif_pos hk] at hik
        by_contra hne
        have h1 := hi.choose_spec
        have h2 := hk.choose_spec
        rw [hik] at h1
        have htri : ‖e i - e k‖ ≤ ‖e i - x hk.choose‖ + ‖e k - x hk.choose‖ := by
          calc ‖e i - e k‖ = ‖(e i - x hk.choose) - (e k - x hk.choose)‖ := by
                congr 1; abel
            _ ≤ _ := norm_sub_le _ _
        have h2' : ‖e i - e k‖ ^ 2 = 2 := norm_single_sub_single_sq hne
        have h3 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖e i - x hk.choose‖ - ‖e k - x hk.choose‖)]
      have h := Finset.card_le_card_of_injOn _ (fun i _ => Finset.mem_univ _) hinj
      simpa using h
    have hc : N ≤ (Finset.univ \ A).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    calc (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2)
        ≤ ((Finset.univ \ A).card : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := by
          gcongr
      _ = ∑ i ∈ Finset.univ \ A, ENNReal.ofReal (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ \ A, φ (e i) := Finset.sum_le_sum fun i hi => by
          simp only [A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
            not_exists, not_lt] at hi
          exact le_iInf fun j => ENNReal.ofReal_le_ofReal (hi j)
      _ ≤ ∑ i, φ (e i) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcost : ∀ γ, IsCoupling (empiricalMeasure e) (empiricalMeasure x) γ →
      ENNReal.ofReal (1 / 4) ≤ transportCostSq γ := by
    intro γ hγ
    have hsupp : ∀ᵐ p ∂γ, p.2 ∈ Set.range x := by
      have hmeas : MeasurableSet (Set.range x) := (Set.finite_range x).measurableSet
      rw [ae_iff, show {p : _ × _ | ¬p.2 ∈ Set.range x} = Prod.snd ⁻¹' (Set.range x)ᶜ from rfl,
        ← Measure.snd_apply hmeas.compl, hγ.2]
      simp [empiricalMeasure]
    calc ENNReal.ofReal (1 / 4)
        ≤ ((2 * N : ℕ) : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * ENNReal.ofReal (1 / 2)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos
            (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (2 * N)))),
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          push_cast
          field_simp
          ring
      _ ≤ ((2 * N : ℕ) : ℝ≥0∞)⁻¹ * ∑ i, φ (e i) := by gcongr
      _ = ∫⁻ y, φ y ∂empiricalMeasure e := (lintegral_empiricalMeasure e hφm).symm
      _ = ∫⁻ p, φ p.1 ∂γ := by
          rw [← hγ.1, Measure.fst, lintegral_map hφm measurable_fst]
      _ ≤ transportCostSq γ := by
          refine lintegral_mono_ae (hsupp.mono fun p hp => ?_)
          obtain ⟨j, hj⟩ := hp
          rw [← hj]
          exact iInf_le _ j
  have hw : ENNReal.ofReal (1 / 4) ≤ w2sq (empiricalMeasure e) (empiricalMeasure x) :=
    le_iInf₂ fun γ hγ => hcost γ hγ
  haveI := isProbabilityMeasure_empiricalMeasure e
  haveI := isProbabilityMeasure_empiricalMeasure x
  have hne : w2sq (empiricalMeasure e) (empiricalMeasure x) ≠ ⊤ :=
    w2sq_ne_top_of_secondMoment_ne_top (P2.empirical e).secondMoment_ne_top
      (P2.empirical x).secondMoment_ne_top
  have hr := (ENNReal.ofReal_le_iff_le_toReal hne).mp hw
  change 1 / 2 ≤ Real.sqrt (w2sq (empiricalMeasure e) (empiricalMeasure x)).toReal
  calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ _ := Real.sqrt_le_sqrt hr

/-- **The hypothesis of `rem_lawplugin_no_dimension_free_rate` can be met**: `N = 1`. -/
theorem rem_lawplugin_no_dimension_free_rate_hypotheses : NeZero (1 : ℕ) :=
  inferInstance

end Dissertation.Acceptance.B
