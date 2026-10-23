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
independent of the driver, may carry them. Take a Lévy driver with one Brownian coordinate and
mark measure `ν(de) = e⁻² de` on `(0, 1]` and form the product of its probability space with
`(ℝ⁴)²⁰` under `N(0, τ Σ(η))^{⊗20}`, `τ = 1/20`, `η = 10⁻³`; let the Gaussian increments
`G₀, …, G₁₉` be the coordinates of the second factor and the initial σ-algebra be `𝒢₀ = σ(G₀)`.
The `Gᵢ` are independent across cells and jointly of the driver, and `𝒢₀` is independent of the
driver, but on the first cell `ℱ₀ ⊇ σ(G₀)`, so the completed increment `L₀ + (G₀)₀` of the
integrand `q₀` has the conditional mean `E[L₀ + (G₀)₀ | ℱ₀] = (G₀)₀`, whose second moment is
`τ Σ(η)₀₀ = τ η > 0`, and the conditional second moment
`E[(L₀ + (G₀)₀)² | ℱ₀] = τ Γ(η)₀₀ + (G₀)₀²`, which is not almost surely constant, as the
isometry asks, since `(G₀)₀` has a Gaussian law of positive variance.

## Main statements

* `APosteriori.Acceptance.not_sec8_infmark_completion_printed` — the completion with the printed
  independences is false.
* `APosteriori.Acceptance.not_sec9_infmark_second_moments_printed` — its second-moment part, the
  conditional isometry, is false (§7.1.6).
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori

open APosteriori.CoupledFBSDEJ LevyStochCalc.Driver MVFBSDEJ.WellPosedness.Enlarged

/-- A Lévy driver with mark measure `ν_∞` at `Λ = 1` and one Brownian coordinate, together with
twenty `N(0, τ Σ(η))` vectors `G₀, …, G₁₉`, `τ = 1/20`, `η = 10⁻³`, independent across cells and
jointly of the driver; `σ(G₀)` is independent of the driver. -/
private theorem exists_printed_instance :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (nuInf 1)) (G : Fin 20 → Ω → EuclideanSpace ℝ (Fin 4)),
      (∀ k, Measurable (G k))
      ∧ (∀ k, P.map (G k) = multivariateGaussian 0
          (((1 : ℝ) / (20 : ℕ)) • markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4))
      ∧ iIndepFun G P
      ∧ Indep (⨆ k, MeasurableSpace.comap (G k) inferInstance) (⨆ t, D.filtration t) P
      ∧ Indep (MeasurableSpace.comap (G 0) inferInstance) (⨆ t, D.filtration t) P := by
  obtain ⟨Ω₁, _, P₁, _, ⟨D₁⟩⟩ := LevyDriver.exists.{0, 0} 1 ℝ (nuInf 1)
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
  have hindG : iIndepFun (fun (k : Fin 20) (ω : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4))) =>
      ω.2 k) (P₁.prod (Measure.pi fun _ : Fin 20 => Q)) := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun k => (mpG k).measurable.aemeasurable).2 ?_
    refine (Measure.map_snd_prod.trans ?_).trans
      (congrArg Measure.pi (funext fun k => (mpG k).map_eq)).symm
    rw [measure_univ, one_smul]
  exact ⟨_, inferInstance, P₁.prod (Measure.pi fun _ : Fin 20 => Q), inferInstance, D,
    fun k ω => ω.2 k, fun k => (mpG k).measurable, fun k => (mpG k).map_eq.trans hQ, hindG,
    indep_of_indep_of_le_left (indep_of_indep_of_le_right hprod hdrv) (iSup_le hGsnd),
    indep_of_indep_of_le_left (indep_of_indep_of_le_right hprod hdrv) (hGsnd 0)⟩

/-- **The Gaussian completion with the printed independences is false.** At `Λ = 1`,
`η = 10⁻³` and the grid of `N = 20` steps on `[0, 1]`, over a Lévy driver read off the first
factor of a product whose second factor carries twenty independent `N(0, τ Σ(η))` vectors
`G₀, …, G₁₉`, with the initial σ-algebra `σ(G₀)`: the `Gᵢ` are independent across cells and of
the driver, but on the first cell, for the integrand `q₀`, the conditional mean
`E[L₀ + (G₀)₀ | ℱ₀] = (G₀)₀` of the completed increment is not zero. -/
theorem not_sec8_infmark_completion_printed :
    ¬ APosteriori.PaperSpec.sec8_infmark_completion_printed.{0, 0} := by
  intro h
  obtain ⟨Ω, _, P, _, D, G, hGm, hGlaw, hindG, hGD, hind₀⟩ := exists_printed_instance
  have h𝒢₀ := (hGm 0).comap_le
  have hτ : (0 : ℝ) < 1 / (20 : ℕ) := by norm_num
  have hE : Integrable (fun _ : Ω =>
      ∫ e, (∑ j : Fin 4, (if j = 0 then (1 : ℝ) else 0) * weightedFeature j e) ^ 2 ∂nuInf 1) P :=
    integrable_const _
  -- the conclusion fails on the first cell for the integrand `q₀`
  obtain ⟨h1, -, -⟩ := h _ P D h𝒢₀ hind₀ 20 (Or.inl rfl) hτ (1 / 1000) (by norm_num)
    (by norm_num) G hGm hGlaw hindG hGD 0 _ _ (fun j => rfl) rfl
    (fun j _ => if j = 0 then 1 else 0) (fun j _ => if j = 0 then 1 else 0)
    (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const) hE hE
  set F := enlJoint (MeasurableSpace.comap (G 0) inferInstance) D h𝒢₀
  set t₀ := gridNode ((1 : ℝ) / (20 : ℕ)) ((0 : Fin 20) : ℕ)
  set Lf : Fin 4 → Ω → ℝ := fun j =>
    gridJump D h𝒢₀ hind₀ hτ (0 : Fin 20) (memLp_const (largeJumpFeature 1 (1 / 1000) j))
      stronglyMeasurable_const
  have hC : (((1 : ℝ) / (20 : ℕ)) • markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4).PosSemidef :=
    (posSemidef_markGram 1 _ 4).smul (by norm_num)
  have hG := moments_of_map_eq_multivariateGaussian (hGm 0) (hGlaw 0) hC 0 0
  have hsum : (fun ω => ∑ j : Fin 4, (if j = 0 then (1 : ℝ) else 0) * (Lf j ω + G 0 ω j))
      = fun ω => Lf 0 ω + G 0 ω 0 := by
    funext ω
    rw [Finset.sum_eq_single (0 : Fin 4) (fun b _ hb => by rw [if_neg hb, zero_mul])
      (fun h0 => absurd (Finset.mem_univ _) h0), if_pos rfl, one_mul]
  have h1' : P[fun ω => Lf 0 ω + G 0 ω 0 | F t₀] =ᵐ[P] 0 := by
    rw [← hsum]
    exact h1
  have hLi : Integrable (Lf 0) P := (Lp.memLp _).integrable one_le_two
  have hadd := condExp_add hLi (hG.1.integrable one_le_two) (F t₀)
  have h𝒢₀m : MeasurableSpace.comap (G 0) inferInstance ≤ F t₀ :=
    (le_enlJoint_zero D h𝒢₀).trans (F.mono (gridNode_nonneg hτ.le _))
  have hGsm : StronglyMeasurable[F t₀] (fun ω => G 0 ω 0) :=
    (((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 4) => x 0).comp
      (comap_measurable (G 0))).mono h𝒢₀m le_rfl).stronglyMeasurable
  have eG : P[fun ω => G 0 ω 0 | F t₀] = fun ω => G 0 ω 0 :=
    condExp_of_stronglyMeasurable (F.le _) hGsm (hG.1.integrable one_le_two)
  have hL0 : P[Lf 0 | F t₀] =ᵐ[P] 0 :=
    condExp_gridJump D h𝒢₀ hind₀ hτ (0 : Fin 20)
      (memLp_const (largeJumpFeature 1 (1 / 1000) ((0 : Fin 4) : ℕ))) stronglyMeasurable_const
  have hG0 : (fun ω => G 0 ω 0) =ᵐ[P] 0 := by
    filter_upwards [hadd, h1', hL0] with ω ha h1ω hL0ω
    have e := ha.symm.trans h1ω
    rw [Pi.add_apply, hL0ω, eG] at e
    simpa using e
  have hint0 : ∫ ω, G 0 ω 0 * G 0 ω 0 ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
    filter_upwards [hG0] with ω hω
    rw [hω, Pi.zero_apply, mul_zero]
  have hval := hint0.symm.trans hG.2.2
  rw [Matrix.smul_apply, markGram_zero_zero_Ioc zero_le_one (by norm_num) (by norm_num) 3,
    smul_eq_mul] at hval
  norm_num at hval

/-- **The second moments of the completion with the printed independences are false.** On the
instance of `not_sec8_infmark_completion_printed`, at `Λ = 1`, `η = 10⁻³` and the grid of
`N = 20` steps on `[0, 1]` with the initial σ-algebra `σ(G₀)`, on the first cell and for
`a = b = e₀`, the integrand `q₀`: the conditional second moment
`E[(L₀ + (G₀)₀)² | ℱ₀] = τ Γ(η)₀₀ + (G₀)₀²` of the completed increment is not almost surely
constant, as the isometry asks: `(G₀)₀` has the law `N(0, τ Σ(η)₀₀)`, `Σ(η)₀₀ = η > 0`, which
charges no level set of `x ↦ x²`. -/
theorem not_sec9_infmark_second_moments_printed :
    ¬ APosteriori.PaperSpec.sec9_infmark_second_moments_printed.{0, 0} := by
  intro h
  obtain ⟨Ω, _, P, _, D, G, hGm, hGlaw, hindG, hGD, hind₀⟩ := exists_printed_instance
  have h𝒢₀ := (hGm 0).comap_le
  have hτ : (0 : ℝ) < 1 / (20 : ℕ) := by norm_num
  have hE : Integrable (fun _ : Ω =>
      ∫ e, (∑ j : Fin 4, (if j = 0 then (1 : ℝ) else 0) * weightedFeature j e) ^ 2 ∂nuInf 1) P :=
    integrable_const _
  -- the isometry fails on the first cell for `a = b = e₀`
  have h3 := h _ P D h𝒢₀ hind₀ 20 (Or.inl rfl) hτ (1 / 1000) (by norm_num)
    (by norm_num) G hGm hGlaw hindG hGD 0 _ _ (fun j => rfl) rfl
    (fun j _ => if j = 0 then 1 else 0) (fun j _ => if j = 0 then 1 else 0)
    (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const) hE hE
  set F := enlJoint (MeasurableSpace.comap (G 0) inferInstance) D h𝒢₀
  set t₀ := gridNode ((1 : ℝ) / (20 : ℕ)) ((0 : Fin 20) : ℕ)
  set Lf : Fin 4 → Ω → ℝ := fun j =>
    gridJump D h𝒢₀ hind₀ hτ (0 : Fin 20) (memLp_const (largeJumpFeature 1 (1 / 1000) j))
      stronglyMeasurable_const
  set g : Ω → ℝ := fun ω => G 0 ω 0
  have hC : (((1 : ℝ) / (20 : ℕ)) • markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4).PosSemidef :=
    (posSemidef_markGram 1 _ 4).smul (by norm_num)
  have hG := moments_of_map_eq_multivariateGaussian (hGm 0) (hGlaw 0) hC 0 0
  have hsum : ∀ ω, ∑ j : Fin 4, (if j = 0 then (1 : ℝ) else 0) * (Lf j ω + G 0 ω j)
      = Lf 0 ω + g ω := fun ω => by
    rw [Finset.sum_eq_single (0 : Fin 4) (fun b _ hb => by rw [if_neg hb, zero_mul])
      (fun h0 => absurd (Finset.mem_univ _) h0), if_pos rfl, one_mul]
  have hsq : (fun ω => (∑ j : Fin 4, (if j = 0 then (1 : ℝ) else 0) * (Lf j ω + G 0 ω j))
      * (∑ k : Fin 4, (if k = 0 then (1 : ℝ) else 0) * (Lf k ω + G 0 ω k)))
      = Lf 0 * Lf 0 + ((fun ω => 2 * g ω) * Lf 0 + g * g) := by
    funext ω
    rw [hsum ω]
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  obtain ⟨c, hc⟩ : ∃ c : ℝ,
      P[Lf 0 * Lf 0 + ((fun ω => 2 * g ω) * Lf 0 + g * g) | F t₀] =ᵐ[P] fun _ => c :=
    ⟨_, by rw [← hsq]; exact h3⟩
  -- the conditional second moment is `τ Γ(η)₀₀ + g²`
  obtain ⟨c₁, hLL⟩ : ∃ c₁ : ℝ, P[Lf 0 * Lf 0 | F t₀] =ᵐ[P] fun _ => c₁ :=
    ⟨_, condExp_gridJump_largeJumpFeature_mul D h𝒢₀ hind₀ hτ (1 / 1000) (0 : Fin 20)
      ((0 : Fin 4) : ℕ) ((0 : Fin 4) : ℕ)⟩
  have hL : MemLp (Lf 0) 2 P := Lp.memLp _
  have hg : MemLp g 2 P := hG.1
  have hi2 : Integrable ((fun ω => 2 * g ω) * Lf 0) P := (hg.const_mul 2).integrable_mul hL
  have hi3 : Integrable (g * g) P := hg.integrable_mul hg
  have ha1 := condExp_add (hL.integrable_mul hL) (hi2.add hi3) (F t₀)
  have ha2 := condExp_add hi2 hi3 (F t₀)
  have h𝒢₀m : MeasurableSpace.comap (G 0) inferInstance ≤ F t₀ :=
    (le_enlJoint_zero D h𝒢₀).trans (F.mono (gridNode_nonneg hτ.le _))
  have hgsm : StronglyMeasurable[F t₀] g :=
    (((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 4) => x 0).comp
      (comap_measurable (G 0))).mono h𝒢₀m le_rfl).stronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_left (hgsm.const_mul 2) hi2
    (hL.integrable one_le_two)
  have hL0 : P[Lf 0 | F t₀] =ᵐ[P] 0 :=
    condExp_gridJump D h𝒢₀ hind₀ hτ (0 : Fin 20)
      (memLp_const (largeJumpFeature 1 (1 / 1000) ((0 : Fin 4) : ℕ))) stronglyMeasurable_const
  have eG : P[g * g | F t₀] = g * g := condExp_of_stronglyMeasurable (F.le _) (hgsm.mul hgsm) hi3
  have hgg : ∀ᵐ ω ∂P, g ω * g ω = c - c₁ := by
    filter_upwards [hc, ha1, ha2, hLL, hpull, hL0] with ω hcω h1ω h2ω h3ω h4ω h5ω
    rw [h1ω, Pi.add_apply, h2ω, Pi.add_apply, h3ω, h4ω, Pi.mul_apply, h5ω, eG, Pi.zero_apply,
      Pi.mul_apply] at hcω
    linarith
  -- `g` has the law `N(0, τ Σ(η)₀₀)`, which charges no level set of `x ↦ x²`
  have hmp := (measurePreserving_eval_multivariateGaussian hC (μ := 0) (i := 0)).comp
    (⟨hGm 0, hGlaw 0⟩ : MeasurePreserving (G 0) P _)
  have hv : ((((1 : ℝ) / (20 : ℕ)) • markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4)
      0 0).toNNReal ≠ 0 := by
    rw [Matrix.smul_apply, markGram_zero_zero_Ioc zero_le_one (by norm_num) (by norm_num) 3,
      smul_eq_mul, Ne, Real.toNNReal_eq_zero]
    norm_num
  have hsub : {x : ℝ | x * x = c - c₁} ⊆ {Real.sqrt (c - c₁), -Real.sqrt (c - c₁)} := by
    intro x hx
    rw [Set.mem_setOf_eq] at hx
    rw [← hx, Real.sqrt_mul_self_eq_abs]
    rcases abs_choice x with hax | hax
    · exact Or.inl hax.symm
    · exact Or.inr (by rw [Set.mem_singleton_iff, hax, neg_neg])
  have hnull : P {ω | g ω * g ω = c - c₁} = 0 :=
    (hmp.measure_preimage ((measurableSet_singleton (c - c₁)).preimage
      (by fun_prop : Measurable fun x : ℝ => x * x)).nullMeasurableSet).trans
      (gaussianReal_absolutelyContinuous _ hv
        (measure_mono_null hsub ((Set.toFinite _).measure_zero volume)))
  have hF : ∀ᵐ _ω ∂P, False := by
    filter_upwards [hgg, measure_eq_zero_iff_ae_notMem.1 hnull] with ω h1 h2
    exact h2 h1
  exact hF.exists.elim fun _ => id

end APosteriori.Acceptance
