/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Acceptance.Sec8NIG
import APosteriori.NIGMoments
import APosteriori.PaperSpec.Sec9SecondMoments

/-!
# The second moments of the sampled NIG increments of §7.1.6: proofs

The inverse-Gaussian law with parameters `(α, a)` has mean `a/α`: the weight
`v · a (2πv³)^{−1/2}` is a multiple of the half `α/(2√v)` of the substitution weight that
integrates to one. With `ξ` standard Gaussian and independent of `V`, the cell increment `√V ξ`
therefore has mean zero and second moment `a/α`, and a sum `∑ⱼ cⱼ √Vⱼ ξⱼ` over independent cells
has the cross moments `τ ∑ⱼ cⱼ c'ⱼ δ/α` of the compensated profiles.

## Main statements

* `APosteriori.Acceptance.sec9_nig_second_moments` — the clause of §7.1.6.
* `APosteriori.Acceptance.sec9_nig_second_moments_hypotheses` — its hypotheses hold.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.PaperSpec
open APosteriori (integral_count_prod isProbabilityMeasure_nigMixMeasure
  nigCell_moments)

/-- §7.1.6: the sampled NIG increments `∑ⱼ cⱼ √Vⱼ ξⱼ` have mean zero and the cross moment of the
compensated increments of the profiles over a cell of length `τ`. -/
theorem sec9_nig_second_moments : APosteriori.PaperSpec.sec9_nig_second_moments := by
  intro α δ τ hα hδ hτ J c c'
  dsimp only
  have ha : 0 < δ * τ := mul_pos hδ hτ
  haveI := isProbabilityMeasure_nigMixMeasure hα ha
  obtain ⟨hmem, hmean, hsq⟩ := nigCell_moments hα ha
  set μ := (nigMixMeasure α (δ * τ)).prod (gaussianReal 0 1) with hμ
  set f : ℝ × ℝ → ℝ := fun q => Real.sqrt q.1 * q.2 with hf
  have hfm : Measurable f := by fun_prop
  set S := Measure.pi fun _ : Fin J => μ with hS
  have hmarg : ∀ g : ℝ × ℝ → ℝ, Measurable g → ∀ j : Fin J,
      ∫ p, g (p j) ∂S = ∫ q, g q ∂μ := fun g hg j => by
    have h1 := integral_map (μ := S) (measurable_pi_apply j).aemeasurable
      (hg.aestronglyMeasurable (μ := S.map (Function.eval j)))
    rw [(measurePreserving_eval (fun _ : Fin J => μ) j).map_eq] at h1
    exact h1.symm
  have hX : ∀ j : Fin J, MemLp (fun p : Fin J → ℝ × ℝ => f (p j)) 2 S := fun j =>
    hmem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin J => μ) j)
  have hind := iIndepFun_pi (μ := fun _ : Fin J => μ) (X := fun _ => f)
    fun _ => hfm.aemeasurable
  have hcross : ∀ j k : Fin J, ∫ p, f (p j) * f (p k) ∂S = if j = k then δ * τ / α else 0 :=
    fun j k => by
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, ← hsq, ← hmarg (fun q => f q ^ 2) (hfm.pow_const 2) j]
        exact integral_congr_ae (Eventually.of_forall fun p => by simp [sq])
      · rw [if_neg hjk, (hind.indepFun hjk).integral_fun_mul_eq_mul_integral
          (hfm.comp (measurable_pi_apply j)).aestronglyMeasurable
          (hfm.comp (measurable_pi_apply k)).aestronglyMeasurable]
        change (∫ p, f (p j) ∂S) * (∫ p, f (p k) ∂S) = 0
        rw [hmarg f hfm j, hmean, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [integral_finsetSum _ fun j _ => ((hX j).integrable one_le_two).const_mul (c j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul]
    change c j * ∫ p, f (p j) ∂S = 0
    rw [hmarg f hfm j, hmean, mul_zero]
  · have hexp : ∀ p : Fin J → ℝ × ℝ,
        (∑ j, c j * (Real.sqrt (p j).1 * (p j).2)) * ∑ j, c' j * (Real.sqrt (p j).1 * (p j).2)
        = ∑ j, ∑ k, c j * c' k * (f (p j) * f (p k)) := fun p => by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        simp only [hf]
        ring
    simp_rw [hexp]
    have hjk : ∀ j k : Fin J,
        Integrable (fun p : Fin J → ℝ × ℝ => c j * c' k * (f (p j) * f (p k))) S :=
      fun j k => ((hX j).integrable_mul (hX k)).const_mul _
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hjk j k]
    simp_rw [integral_finsetSum _ fun k _ => hjk _ k, integral_const_mul, hcross]
    obtain ⟨hσ, -, -, -, -⟩ := sec8_nig_moments α δ hα hδ
    haveI := hσ
    obtain ⟨hi, h1⟩ := integral_sq_nigMeasure hα hδ
    have hmq : Measurable fun q : Fin J × ℝ => c q.1 * q.2 * (c' q.1 * q.2) :=
      (((measurable_of_finite c).comp measurable_fst).mul measurable_snd).mul
        (((measurable_of_finite c').comp measurable_fst).mul measurable_snd)
    rw [integral_count_prod (fun j => (hi.const_mul (c j * c' j)).congr
      (Eventually.of_forall fun e => by ring)) hmq.aestronglyMeasurable]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun e : ℝ => c j * e * (c' j * e)) = fun e => c j * c' j * e ^ 2 by
      funext e; ring, integral_const_mul, h1]
    ring

/-- The hypotheses `α, δ, τ > 0` of §7.1.6 hold at `α = δ = τ = 1`. -/
theorem sec9_nig_second_moments_hypotheses : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 :=
  ⟨one_pos, one_pos, one_pos⟩

end APosteriori.Acceptance
