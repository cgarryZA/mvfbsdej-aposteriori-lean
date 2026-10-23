/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8InfMark

/-!
# §6.1.5 of the a-posteriori paper: the completion with the printed independences

The printed independences of the Gaussian increments of the completion, across cells, of `ΔW`
and of the simulated marks, leave them free to be measurable at the nodes: the initial σ-algebra,
independent of the driver, may carry them. Take a Lévy driver with mark measure
`ν(de) = e⁻² de` on `(0, 1]` and form the product of its probability space with `(ℝ⁴)²⁰` under
`N(0, τ Σ(η))^{⊗20}`, `τ = 1/20`, `η = 10⁻³`; let the Gaussian increments `G₀, …, G₁₉` be the
coordinates of the second factor and the initial σ-algebra be `𝒢₀ = σ(G₀)`. The `Gᵢ` are
independent across cells and jointly of the driver, and `𝒢₀` is independent of the driver, but
on the first cell `ℱ₀ ⊇ σ(G₀)`, so the completed increment `L₀ + (G₀)₀` of the integrand `q₀`
has the conditional mean `E[L₀ + (G₀)₀ | ℱ₀] = (G₀)₀`, whose second moment is
`τ Σ(η)₀₀ = τ η > 0`.

## Main statements

* `APosteriori.Acceptance.not_sec8_infmark_completion_printed` — the completion with the printed
  independences is false.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori

open APosteriori.CoupledFBSDEJ LevyStochCalc.Driver MVFBSDEJ.WellPosedness.Enlarged

/-- **The Gaussian completion with the printed independences is false.** At `Λ = 1`,
`η = 10⁻³` and the grid of `N = 20` steps on `[0, 1]`, over a Lévy driver read off the first
factor of a product whose second factor carries twenty independent `N(0, τ Σ(η))` vectors
`G₀, …, G₁₉`, with the initial σ-algebra `σ(G₀)`: the `Gᵢ` are independent across cells and of
the driver, but on the first cell, for the integrand `q₀`, the conditional mean
`E[L₀ + (G₀)₀ | ℱ₀] = (G₀)₀` of the completed increment is not zero. -/
theorem not_sec8_infmark_completion_printed :
    ¬ APosteriori.PaperSpec.sec8_infmark_completion_printed.{0, 0} := by
  intro h
  obtain ⟨Ω₁, _, P₁, _, ⟨D₁⟩⟩ := LevyDriver.exists.{0, 0} 1 ℝ (nuInf 1)
  have hC : (((1 : ℝ) / (20 : ℕ)) • markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4).PosSemidef :=
    (posSemidef_markGram 1 _ 4).smul (by norm_num)
  obtain ⟨Q, hQ⟩ : ∃ Q : Measure (EuclideanSpace ℝ (Fin 4)), Q = multivariateGaussian 0
      (((1 : ℝ) / (20 : ℕ)) • markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4) := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure Q := by
    rw [hQ]
    infer_instance
  set D := D₁.comap (measurePreserving_fst (μ := P₁) (ν := Measure.pi fun _ : Fin 20 => Q))
  have mpG : ∀ k : Fin 20, MeasurePreserving
      (fun ω : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) => ω.2 k)
      (P₁.prod (Measure.pi fun _ : Fin 20 => Q)) Q := fun k =>
    (measurePreserving_eval (fun _ : Fin 20 => Q) k).comp measurePreserving_snd
  have hGsnd : ∀ k : Fin 20, MeasurableSpace.comap
      (fun ω : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) => ω.2 k) inferInstance
      ≤ MeasurableSpace.comap Prod.snd inferInstance := fun k =>
    ((measurable_pi_apply k).comp (comap_measurable Prod.snd)).comap_le
  have hdrv : (⨆ t, D.filtration t)
      ≤ MeasurableSpace.comap (Prod.fst : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) → Ω₁)
        inferInstance :=
    (LevyDriver.iSup_filtration_comap D₁ _).le.trans
      (MeasurableSpace.comap_mono (iSup_le fun t => D₁.filtration.le t))
  have hprod := (indep_comap_fst_comap_snd (P₁ := P₁)
    (P₂ := Measure.pi fun _ : Fin 20 => Q)).symm
  have hGD : Indep (⨆ k : Fin 20, MeasurableSpace.comap
      (fun ω : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) => ω.2 k) inferInstance)
      (⨆ t, D.filtration t) (P₁.prod (Measure.pi fun _ : Fin 20 => Q)) :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right hprod hdrv) (iSup_le hGsnd)
  have h𝒢₀ := (mpG 0).measurable.comap_le
  have hind₀ : Indep (MeasurableSpace.comap
      (fun ω : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) => ω.2 0) inferInstance)
      (⨆ t, D.filtration t) (P₁.prod (Measure.pi fun _ : Fin 20 => Q)) :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right hprod hdrv) (hGsnd 0)
  have hindG : iIndepFun (fun (k : Fin 20) (ω : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4))) =>
      ω.2 k) (P₁.prod (Measure.pi fun _ : Fin 20 => Q)) := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun k => (mpG k).measurable.aemeasurable).2 ?_
    refine (Measure.map_snd_prod.trans ?_).trans
      (congrArg Measure.pi (funext fun k => (mpG k).map_eq)).symm
    rw [measure_univ, one_smul]
  have hτ : (0 : ℝ) < 1 / (20 : ℕ) := by norm_num
  have hE : Integrable
      (fun _ : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) =>
        ∫ e, (∑ j : Fin 4, (if j = 0 then (1 : ℝ) else 0) * weightedFeature j e) ^ 2 ∂nuInf 1)
      (P₁.prod (Measure.pi fun _ : Fin 20 => Q)) := integrable_const _
  -- the conclusion fails on the first cell for the integrand `q₀`
  obtain ⟨h1, -, -⟩ := h _ 1 one_pos (P₁.prod (Measure.pi fun _ : Fin 20 => Q)) D h𝒢₀ hind₀ 1
    20 hτ (1 / 1000) (by norm_num) (by norm_num) (fun k ω => ω.2 k)
    (fun k => (mpG k).measurable) (fun k => (mpG k).map_eq.trans hQ) hindG hGD 0 _ _
    (fun j => rfl) rfl (fun j _ => if j = 0 then 1 else 0) (fun j _ => if j = 0 then 1 else 0)
    (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const) hE hE
  set F := enlJoint (MeasurableSpace.comap
      (fun ω : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) => ω.2 0) inferInstance) D h𝒢₀
  set t₀ := gridNode ((1 : ℝ) / (20 : ℕ)) ((0 : Fin 20) : ℕ)
  set Lf : Fin 4 → Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) → ℝ := fun j =>
    gridJump D h𝒢₀ hind₀ hτ (0 : Fin 20) (memLp_const (largeJumpFeature 1 (1 / 1000) j))
      stronglyMeasurable_const
  have hG := moments_of_map_eq_multivariateGaussian (mpG 0).measurable
    ((mpG 0).map_eq.trans hQ) hC 0 0
  have hsum : (fun ω : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) =>
      ∑ j : Fin 4, (if j = 0 then (1 : ℝ) else 0) * (Lf j ω + ω.2 0 j))
      = fun ω => Lf 0 ω + ω.2 0 0 := by
    funext ω
    rw [Finset.sum_eq_single (0 : Fin 4) (fun b _ hb => by rw [if_neg hb, zero_mul])
      (fun h0 => absurd (Finset.mem_univ _) h0), if_pos rfl, one_mul]
  have h1' : (P₁.prod (Measure.pi fun _ : Fin 20 => Q))[fun ω => Lf 0 ω + ω.2 0 0 | F t₀]
      =ᵐ[P₁.prod (Measure.pi fun _ : Fin 20 => Q)] 0 := by
    rw [← hsum]
    exact h1
  have hLi : Integrable (Lf 0) (P₁.prod (Measure.pi fun _ : Fin 20 => Q)) :=
    (Lp.memLp _).integrable one_le_two
  have hadd := condExp_add hLi (hG.1.integrable one_le_two) (F t₀)
  have h𝒢₀m : MeasurableSpace.comap
      (fun ω : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) => ω.2 0) inferInstance ≤ F t₀ :=
    (le_enlJoint_zero D h𝒢₀).trans (F.mono (gridNode_nonneg hτ.le _))
  have hGsm : StronglyMeasurable[F t₀]
      (fun ω : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) => ω.2 0 0) :=
    (((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 4) => x 0).comp
      (comap_measurable (fun ω : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) => ω.2 0))).mono
        h𝒢₀m le_rfl).stronglyMeasurable
  have eG : (P₁.prod (Measure.pi fun _ : Fin 20 => Q))[fun ω => ω.2 0 0 | F t₀]
      = fun ω => ω.2 0 0 :=
    condExp_of_stronglyMeasurable (F.le _) hGsm (hG.1.integrable one_le_two)
  have hL0 : (P₁.prod (Measure.pi fun _ : Fin 20 => Q))[Lf 0 | F t₀]
      =ᵐ[P₁.prod (Measure.pi fun _ : Fin 20 => Q)] 0 :=
    condExp_gridJump D h𝒢₀ hind₀ hτ (0 : Fin 20)
      (memLp_const (largeJumpFeature 1 (1 / 1000) ((0 : Fin 4) : ℕ))) stronglyMeasurable_const
  have hG0 : (fun ω : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) => ω.2 0 0)
      =ᵐ[P₁.prod (Measure.pi fun _ : Fin 20 => Q)] 0 := by
    filter_upwards [hadd, h1', hL0] with ω ha h1ω hL0ω
    have e := ha.symm.trans h1ω
    rw [Pi.add_apply, hL0ω, eG] at e
    simpa using e
  have hint0 : ∫ ω, ω.2 0 0 * ω.2 0 0 ∂(P₁.prod (Measure.pi fun _ : Fin 20 => Q)) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
    filter_upwards [hG0] with ω hω
    rw [hω, Pi.zero_apply, mul_zero]
  have hval := hint0.symm.trans hG.2.2
  rw [Matrix.smul_apply, markGram_zero_zero_Ioc zero_le_one (by norm_num) (by norm_num) 3,
    smul_eq_mul] at hval
  norm_num at hval

end APosteriori.Acceptance
