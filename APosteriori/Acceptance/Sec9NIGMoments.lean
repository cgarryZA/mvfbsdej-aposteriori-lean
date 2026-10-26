/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Acceptance.Sec8NIG
import APosteriori.NIGMoments
import APosteriori.PaperSpec.Sec9SecondMoments
import APosteriori.CellCondMoments

/-!
# The second moments of the sampled NIG increments of §7.1.5: proofs

The inverse-Gaussian law with parameters `(α, a)` has mean `a/α`: the weight
`v · a (2πv³)^{−1/2}` is a multiple of the half `α/(2√v)` of the substitution weight that
integrates to one. With `ξ` standard Gaussian and independent of `V`, the cell increment `√V ξ`
therefore has mean zero and second moment `a/α`, and the increments `Rⱼ = √Vⱼ ξⱼ` of independent
types have the cross moments `δ_{jk} δτ/α`. A draw independent of the node σ-algebra jointly with
the Brownian increment `W` has these moments conditionally, `E[W Rⱼ | m] = E[Rⱼ] E[W | m] = 0`, and
node-measurable square-integrable coefficients pull out of the conditional expectations.

## Main statements

* `APosteriori.Acceptance.sec9_nig_second_moments` — the clause of §7.1.5.
* `APosteriori.Acceptance.sec9_nig_second_moments_hypotheses` — its hypotheses hold on a product
  space carrying the draw of a cell, the Brownian increment and an independent past.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.PaperSpec
open APosteriori (integral_count_prod isProbabilityMeasure_nigMixMeasure
  nigCell_moments)

universe u

/-- The increments `Rⱼ = √Vⱼ ξⱼ` of a draw `Q = (Vⱼ, ξⱼ)ⱼ` with the law of the NIG sampler over a
cell of length `τ` are square integrable and centred, with cross moments `δ_{jk} δτ/α`. -/
theorem nigDraw_moments {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {α δ τ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hτ : 0 < τ) {J : ℕ} {Q : Ω → Fin J → ℝ × ℝ} (hQm : Measurable Q)
    (hlaw : P.map Q
      = Measure.pi (fun _ : Fin J => (nigMixMeasure α (δ * τ)).prod (gaussianReal 0 1)))
    (j k : Fin J) :
    MemLp (fun ω => Real.sqrt (Q ω j).1 * (Q ω j).2) 2 P
      ∧ ∫ ω, Real.sqrt (Q ω j).1 * (Q ω j).2 ∂P = 0
      ∧ ∫ ω, Real.sqrt (Q ω j).1 * (Q ω j).2 * (Real.sqrt (Q ω k).1 * (Q ω k).2) ∂P
        = if j = k then δ * τ / α else 0 := by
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
  have hiid := iIndepFun_pi (μ := fun _ : Fin J => μ) (X := fun _ => f)
    fun _ => hfm.aemeasurable
  have hcross : ∀ j k : Fin J, ∫ p, f (p j) * f (p k) ∂S = if j = k then δ * τ / α else 0 :=
    fun j k => by
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, ← hsq, ← hmarg (fun q => f q ^ 2) (hfm.pow_const 2) j]
        exact integral_congr_ae (Eventually.of_forall fun p => by simp [sq])
      · rw [if_neg hjk, (hiid.indepFun hjk).integral_fun_mul_eq_mul_integral
          (hfm.comp (measurable_pi_apply j)).aestronglyMeasurable
          (hfm.comp (measurable_pi_apply k)).aestronglyMeasurable]
        change (∫ p, f (p j) ∂S) * (∫ p, f (p k) ∂S) = 0
        rw [hmarg f hfm j, hmean, zero_mul]
  have hmp : MeasurePreserving Q P S := ⟨hQm, hlaw⟩
  have hT : ∀ g : (Fin J → ℝ × ℝ) → ℝ, Measurable g → ∫ ω, g (Q ω) ∂P = ∫ p, g p ∂S :=
    fun g hg => by rw [← hlaw, integral_map hQm.aemeasurable hg.aestronglyMeasurable]
  refine ⟨(hX j).comp_measurePreserving hmp, ?_, ?_⟩
  · rw [hT (fun p => f (p j)) (hfm.comp (measurable_pi_apply j)), hmarg f hfm j, hmean]
  · rw [hT (fun p => f (p j) * f (p k))
      ((hfm.comp (measurable_pi_apply j)).mul (hfm.comp (measurable_pi_apply k))), hcross j k]

/-- `∫ (aⱼ e)(bⱼ e) d(count ⊗ ν_NIG(α, δ)) = (δ/α) ∑ⱼ aⱼ bⱼ`. -/
theorem integral_count_prod_nig_mul {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {J : ℕ}
    (a b : Fin J → ℝ) :
    ∫ q : Fin J × ℝ, (a q.1 * q.2) * (b q.1 * q.2)
        ∂((Measure.count : Measure (Fin J)).prod (nigMeasure α δ))
      = δ / α * ∑ j, a j * b j := by
  obtain ⟨hσ, -, -, -, -⟩ := sec8_nig_moments α δ hα hδ
  haveI := hσ
  obtain ⟨hi, h1⟩ := integral_sq_nigMeasure hα hδ
  have hmq : Measurable fun q : Fin J × ℝ => a q.1 * q.2 * (b q.1 * q.2) :=
    (((measurable_of_finite a).comp measurable_fst).mul measurable_snd).mul
      (((measurable_of_finite b).comp measurable_fst).mul measurable_snd)
  rw [integral_count_prod (fun j => (hi.const_mul (a j * b j)).congr
    (Eventually.of_forall fun e => by ring)) hmq.aestronglyMeasurable, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (fun e : ℝ => a j * e * (b j * e)) = fun e => a j * b j * e ^ 2 by funext e; ring,
    integral_const_mul, h1]
  ring

/-- §7.1.5: the sampled NIG increments `∑ⱼ cⱼ √Vⱼ ξⱼ` of a cell independent of the node σ-algebra
jointly with the Brownian increment are conditionally centred, conditionally orthogonal to the
Brownian increment, and have the conditional cross moment of the compensated increments of the
profiles over a cell of length `τ`. -/
theorem sec9_nig_second_moments : APosteriori.PaperSpec.sec9_nig_second_moments.{u} := by
  intro Ω mΩ P _ α δ τ hα hδ hτ J Q W hQm hlaw hW hWm m hm hind c c' hc hc' hcE hc'E
  set R : Fin J → Ω → ℝ := fun j ω => Real.sqrt (Q ω j).1 * (Q ω j).2 with hR
  have hmo := fun j k => nigDraw_moments (P := P) hα hδ hτ hQm hlaw j k
  have hQc : Measurable[MeasurableSpace.comap Q inferInstance] Q :=
    Measurable.of_comap_le le_rfl
  have hRm : ∀ j, Measurable[MeasurableSpace.comap Q inferInstance] (R j) := fun j => by
    have h1 : Measurable fun p : Fin J → ℝ × ℝ => Real.sqrt (p j).1 * (p j).2 := by fun_prop
    exact h1.comp hQc
  have hmom := fun j k => condMoments_of_indep (P := P) (S := R) hQm.comap_le hm hRm
    (fun j => (hmo j j).1) hW hWm hind j k
  set K : Matrix (Fin J) (Fin J) ℝ := Matrix.of fun j k => if j = k then δ * τ / α else 0
    with hK
  have h0 : ∀ j, P[R j | m] =ᵐ[P] 0 := fun j => by
    filter_upwards [(hmom j j).1] with ω h
    rw [h, (hmo j j).2.1, Pi.zero_apply]
  have hWS : ∀ j, P[fun ω => W ω * R j ω | m] =ᵐ[P] 0 := fun j => by
    filter_upwards [(hmom j j).2.2] with ω h
    rw [h, (hmo j j).2.1, zero_mul, Pi.zero_apply]
  have hSS : ∀ j k, P[fun ω => R j ω * R k ω | m] =ᵐ[P] fun _ => K j k := fun j k => by
    filter_upwards [(hmom j k).2.1] with ω h
    rw [h, (hmo j k).2.2, hK, Matrix.of_apply]
  have hcoef : ∀ {a : Fin J → Ω → ℝ}, (∀ j, StronglyMeasurable[m] (a j)) →
      Integrable (fun ω => ∫ q : Fin J × ℝ, (a q.1 ω * q.2) ^ 2
        ∂((Measure.count : Measure (Fin J)).prod (nigMeasure α δ))) P → ∀ j, MemLp (a j) 2 P :=
    fun {a} ha haE j => by
      have hs : Integrable (fun ω => ∑ j, a j ω ^ 2) P := by
        refine (haE.const_mul (α / δ)).congr (Eventually.of_forall fun ω => ?_)
        simp only [sq, integral_count_prod_nig_mul hα hδ (fun j => a j ω) (fun j => a j ω)]
        field_simp
      have hm' : AEStronglyMeasurable[mΩ] (a j) P := ((ha j).mono hm).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq hm']
      refine hs.mono' (hm'.pow 2) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (f := fun j => a j ω ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ j)
  obtain ⟨e1, e2, e3⟩ := condExp_sum_of_condMoments (fun j => (hmo j j).1) hW hm h0 hWS hSS hc
    hc' (hcoef hc hcE) (hcoef hc' hc'E)
  refine ⟨e1, e2, ?_⟩
  filter_upwards [e3] with ω h
  have hI := integral_count_prod_nig_mul hα hδ (fun j => c j ω) (fun j => c' j ω)
  rw [h, hI, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hK, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- **The hypotheses of §7.1.5 hold on a product space.** At `α = δ = τ = 1` and `J = 4`, on the
product of the law of the draw `(Vⱼ, ξⱼ)ⱼ` of a cell with two standard Gaussian coordinates, the
first standing for the Brownian increment `W` and the second for the past generating the node
σ-algebra `m`: the draw is measurable with the sampler's law, `W` is square integrable and
measurable, `m` is a sub-σ-algebra, and the draw is independent of `m` jointly with `W`. -/
theorem sec9_nig_second_moments_hypotheses :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Q : Ω → Fin 4 → ℝ × ℝ) (W : Ω → ℝ),
      Measurable Q
      ∧ P.map Q = Measure.pi (fun _ : Fin 4 =>
          (nigMixMeasure 1 (1 * 1)).prod (gaussianReal 0 1))
      ∧ MemLp W 2 P ∧ Measurable W
      ∧ ∃ m : MeasurableSpace Ω, m ≤ mΩ
        ∧ Indep (MeasurableSpace.comap Q inferInstance)
          (m ⊔ MeasurableSpace.comap W inferInstance) P
        ∧ m ≠ ⊥ := by
  have h1 : (0 : ℝ) < 1 * 1 := by norm_num
  haveI := isProbabilityMeasure_nigMixMeasure one_pos h1
  set S := Measure.pi fun _ : Fin 4 => (nigMixMeasure 1 (1 * 1)).prod (gaussianReal 0 1)
  set G := (gaussianReal 0 1).prod (gaussianReal 0 1)
  refine ⟨(Fin 4 → ℝ × ℝ) × (ℝ × ℝ), inferInstance, S.prod G, inferInstance, Prod.fst,
    fun ω => ω.2.1, measurable_fst, ?_, ?_, by fun_prop,
    MeasurableSpace.comap (fun ω => ω.2.2) inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · have hmp : MeasurePreserving (fun ω : (Fin 4 → ℝ × ℝ) × (ℝ × ℝ) => ω.2.1) (S.prod G)
        (gaussianReal 0 1) := by
      refine ⟨by fun_prop, ?_⟩
      rw [show (fun ω : (Fin 4 → ℝ × ℝ) × (ℝ × ℝ) => ω.2.1) = Prod.fst ∘ Prod.snd from rfl,
        ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul, Measure.map_fst_prod, measure_univ, one_smul]
    exact (memLp_id_gaussianReal 2).comp_measurePreserving hmp
  · exact (measurable_snd.comp measurable_snd).comap_le
  · have hind := indepFun_prod (μ := S) (ν := G) (X := id) (Y := id) measurable_id measurable_id
    refine indep_of_indep_of_le_right hind ?_
    refine sup_le ?_ ?_
    · rw [show (fun ω : (Fin 4 → ℝ × ℝ) × (ℝ × ℝ) => ω.2.2) = Prod.snd ∘ Prod.snd from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le
    · rw [show (fun ω : (Fin 4 → ℝ × ℝ) × (ℝ × ℝ) => ω.2.1) = Prod.fst ∘ Prod.snd from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
  · intro hbot
    have hs : MeasurableSet[MeasurableSpace.comap
        (fun ω : (Fin 4 → ℝ × ℝ) × (ℝ × ℝ) => ω.2.2) inferInstance]
        ((fun ω : (Fin 4 → ℝ × ℝ) × (ℝ × ℝ) => ω.2.2) ⁻¹' Set.Ioi 0) :=
      ⟨Set.Ioi 0, measurableSet_Ioi, rfl⟩
    rw [hbot, MeasurableSpace.measurableSet_bot_iff] at hs
    rcases hs with h | h
    · have hp : ((fun _ => 0, (0, 1)) : (Fin 4 → ℝ × ℝ) × (ℝ × ℝ))
          ∈ (fun ω : (Fin 4 → ℝ × ℝ) × (ℝ × ℝ) => ω.2.2) ⁻¹' Set.Ioi 0 := by
        simp
      rw [h] at hp
      exact hp
    · have hp : ((fun _ => 0, (0, -1)) : (Fin 4 → ℝ × ℝ) × (ℝ × ℝ))
          ∈ (fun ω : (Fin 4 → ℝ × ℝ) × (ℝ × ℝ) => ω.2.2) ⁻¹' Set.Ioi 0 := by
        rw [h]
        trivial
      norm_num at hp

end APosteriori.Acceptance
