/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8InfMark
import APosteriori.InfMarkLargeJumps
import APosteriori.Acceptance.Sec8ContMark
import APosteriori.CondMomentSteps
import APosteriori.InfMarkFeatureSpan

/-!
# §6.1.5 of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.sec8_infmark_completion` — the completion with the cell covariance
  `τ Σ(η)`.
* `APosteriori.Acceptance.sec8_infmark_completion_hypotheses` — its hypotheses hold at the
  compensated large-jump increments, the Brownian increment and the node σ-algebra of a grid cell
  of the benchmark, with `Σ(η)₀₀ > 0` and `Γ(η)₀₀ > 0`.
* `APosteriori.Acceptance.sec8_infmark_completion_cumulative` — the completion summed over the
  cells, and `sec8_infmark_completion_cumulative_hypotheses` — its hypotheses hold on a printed
  grid, `N = 20`, the coarsest of the study's grids, with a fresh Gaussian draw in each cell.
* `APosteriori.Acceptance.sec8_infmark_completed_drivers` — the completed drive as grid drivers on
  `ℝ ⊕₂ V_J`, and `sec8_infmark_completed_drivers_hypotheses` — its hypotheses hold on the same
  grid, with `E[Wᵢ² | mᵢ] = τ`.
* `APosteriori.Acceptance.sec8_infmark_measure`, `sec8_infmark_gram`, `sec8_infmark_cov`,
  `sec8_infmark_offprofile` — the moments of `ν`, the Gram matrix `Λ I`, `Σ(η) = O(η)` and the
  off-profile ratio.
* `APosteriori.Acceptance.sec8_infmark_integrand` — the exact jump integrand lies in
  `span{q₀, q₁}`, and `sec8_infmark_integrand_hypotheses` — its hypotheses hold at `Λ = 1`.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver
  MVFBSDEJ.WellPosedness.Enlarged

universe u w

/-- §6.1.5, the Gaussian completion with the cell covariance `τ Σ(η)`. -/
theorem sec8_infmark_completion : APosteriori.PaperSpec.sec8_infmark_completion.{u} := by
  intro Ω mΩ P _ τ Λ η hτ hΛ hη hη1 L W G hL hLm hW hWm hGm hlaw m hm hL0 hLL hWL hind a b ha
    hb haE hbE
  have hC : (τ • markGram (nuInf Λ) (Set.Ioc 0 η) 4).PosSemidef :=
    (posSemidef_markGram Λ _ 4).smul hτ.le
  obtain ⟨h1, h2, h3⟩ := completion_condExp_sum_of_memLp
    (A := τ • markGram (nuInf Λ) (Set.Ioi η) 4) hL hLm hW hWm hGm hlaw hC hm hL0
    (fun j k => hLL j k) hWL hind ha hb (memLp_of_integrable_energy hm hΛ ha haE)
    (memLp_of_integrable_energy hm hΛ hb hbE)
  refine ⟨h1, h2, ?_⟩
  filter_upwards [h3] with ω h
  rw [h, integral_sum_mul_sum, markGram_univ_eq_add hη.le, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **The hypotheses of the completion hold at the benchmark's increments.** At the printed
`Λ = 1`, `η = 10⁻³` and grid of `N = 20` steps of length `τ = 1/20`, over a Lévy driver with mark
measure `ν_∞` and the filtration enlarged by a standard Gaussian initial datum `ξ`, on the cell
`(t₁, t₂]`: `Lⱼ` is the compensated integral `∫ 1_{(η, ∞)} qⱼ ΔÑ₁` of the large marks, almost
surely their integral against the marks of the cell minus its compensator; `W` is the Brownian
increment `ΔW₁`; the node σ-algebra is `ℱ_{t₁}`; and `G` has law `N(0, τ Σ(η))`. The entries
`Σ(η)₀₀ = 1/1000` and `Γ(η)₀₀ = 999/1000` are positive. -/
theorem sec8_infmark_completion_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (nuInf 1)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
      (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hτ : (0 : ℝ) < 1 / 20) (ξ : Ω → ℝ)
      (L : Fin 4 → Ω → ℝ) (W : Ω → ℝ) (G : Ω → EuclideanSpace ℝ (Fin 4)),
      𝒢₀ = MeasurableSpace.comap ξ inferInstance ∧ HasLaw ξ (gaussianReal 0 1) P
      ∧ (∀ j, L j = gridJump D h𝒢₀ hind₀ hτ (1 : Fin 20)
          (memLp_const (largeJumpFeature 1 (1 / 1000) j)) stronglyMeasurable_const)
      ∧ (∀ j, L j =ᵐ[P] fun ω =>
          (∫ q in Set.Ioc (gridNode (1 / 20) 1) (gridNode (1 / 20) 2) ×ˢ Set.univ,
            (Set.Ioi (1 / 1000)).indicator (weightedFeature j) q.2 ∂D.N.N ω)
          - 1 / 20 * ∫ e in Set.Ioi (1 / 1000), weightedFeature j e ∂nuInf 1)
      ∧ W = gridDW D (1 / 20) 1 0
      ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 1000 ∧ (1 / 1000 : ℝ) < 1
      ∧ (∀ j, MemLp (L j) 2 P) ∧ (∀ j, Measurable (L j)) ∧ MemLp W 2 P ∧ Measurable W
      ∧ Measurable G
      ∧ P.map G
        = multivariateGaussian 0 ((1 / 20 : ℝ) • markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4)
      ∧ enlJoint 𝒢₀ D h𝒢₀ (gridNode (1 / 20) 1) ≤ mΩ
      ∧ (∀ j, P[L j | enlJoint 𝒢₀ D h𝒢₀ (gridNode (1 / 20) 1)] =ᵐ[P] 0)
      ∧ (∀ j k, P[fun ω => L j ω * L k ω | enlJoint 𝒢₀ D h𝒢₀ (gridNode (1 / 20) 1)] =ᵐ[P]
          fun _ => 1 / 20 * markGram (nuInf 1) (Set.Ioi (1 / 1000)) 4 j k)
      ∧ (∀ j, P[fun ω => W ω * L j ω | enlJoint 𝒢₀ D h𝒢₀ (gridNode (1 / 20) 1)] =ᵐ[P] 0)
      ∧ Indep (MeasurableSpace.comap G inferInstance)
          (enlJoint 𝒢₀ D h𝒢₀ (gridNode (1 / 20) 1)
            ⊔ (⨆ j, MeasurableSpace.comap (L j) inferInstance)
            ⊔ MeasurableSpace.comap W inferInstance) P
      ∧ markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4 0 0 = 1 / 1000
      ∧ markGram (nuInf 1) (Set.Ioi (1 / 1000)) 4 0 0 = 999 / 1000 := by
  obtain ⟨Ω₁, _, P₁, _, D₁, X₀, hX₀m, hX₀law, hind⟩ :=
    LevyDriver.exists_gaussianInitial 1 ℝ (nuInf 1) 0 1
  set Q := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4))
    ((1 / 20 : ℝ) • markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4)
  set D := D₁.comap (measurePreserving_fst (μ := P₁) (ν := Q))
  have h𝒢₀ := comap_fst_le_prod (S := EuclideanSpace ℝ (Fin 4)) hX₀m.comap_le
  have hind₀ := indep_comap_fst_iSup_filtration_comap (Q := Q) D₁ hX₀m.comap_le hind
  have hτ : (0 : ℝ) < 1 / 20 := by norm_num
  set u : Fin 4 → Lp ℝ 2 (nuInf 1) := fun j => largeJumpFeature 1 (1 / 1000) j
  refine ⟨Ω₁ × EuclideanSpace ℝ (Fin 4), _, inferInstance, P₁.prod Q, inferInstance, D, h𝒢₀,
    hind₀, hτ, fun ω => X₀ ω.1,
    fun j => gridJump D h𝒢₀ hind₀ hτ (1 : Fin 20) (memLp_const (u j)) stronglyMeasurable_const,
    gridDW D (1 / 20) 1 0, Prod.snd, MeasurableSpace.comap_comp,
    hX₀law.comp measurePreserving_fst.hasLaw, fun j => rfl, fun j => ?_, rfl, by norm_num,
    by norm_num, by norm_num, fun j => Lp.memLp _, fun j => ?_,
    memLp_brownianCellIncrement 0 (gridNode_nonneg hτ.le 1) (gridNode_lt_succ hτ 1),
    measurable_brownianCellIncrement 0 _ _, measurable_snd, ?_, (enlJoint _ D h𝒢₀).le _,
    fun j => condExp_gridJump D h𝒢₀ hind₀ hτ (1 : Fin 20) _ _,
    fun j k => condExp_gridJump_largeJumpFeature_mul D h𝒢₀ hind₀ hτ _ (1 : Fin 20) j k,
    fun j => condExp_gridDW_mul_gridJump D h𝒢₀ hind₀ hτ (1 : Fin 20) 0 _ _,
    indep_comap_snd_cell D₁ hX₀m.comap_le hind₀ hτ (1 : Fin 20) u 0, ?_, ?_⟩
  · exact gridJump_largeJumpFeature_ae_eq D h𝒢₀ hind₀ hτ zero_le_one
      (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num) (1 : Fin 20) j
  · unfold gridJump
    exact (Lp.stronglyMeasurable _).measurable
  · rw [Measure.map_snd_prod, measure_univ, one_smul]
  · rw [markGram_zero_zero_Ioc zero_le_one (by norm_num) (by norm_num) 3]
    norm_num
  · have hset : Set.Ioi (1 / 1000 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc (1 / 1000) 1 := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, by linarith, h3⟩
    rw [markGram, Matrix.of_apply, Fin.val_zero,
      setIntegral_weightedFeature_zero_sq zero_le_one measurableSet_Ioi, hset, Measure.real_def,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num

/-- §6.1.5, the second moments of the completed drive over the cells. -/
theorem sec8_infmark_completion_cumulative :
    APosteriori.PaperSpec.sec8_infmark_completion_cumulative.{u} := by
  intro Ω mΩ P _ τ Λ η hτ hΛ hη hη1 N m hmono hm L W G hL hLm hW hWm hGm hlaw hL0 hLL hWL hW0
    hind hLa hWa hGa a b ha hb haE hbE s
  have hcell := fun i => sec8_infmark_completion P τ Λ η hτ hΛ hη hη1 (L i) (W i) (G i) (hL i)
    (hLm i) (hW i) (hWm i) (hGm i) (hlaw i) (m i.castSucc) (hm _) (hL0 i) (hLL i) (hWL i)
    (hind i)
  have hC : (τ • markGram (nuInf Λ) (Set.Ioc 0 η) 4).PosSemidef :=
    (posSemidef_markGram Λ _ 4).smul hτ.le
  have h2 : ∀ {c : Fin N → Fin 4 → Ω → ℝ}, (∀ i j, StronglyMeasurable[m i.castSucc] (c i j)) →
      (∀ i, Integrable (fun ω => ∫ e, (∑ j, c i j ω * weightedFeature j e) ^ 2 ∂nuInf Λ) P) →
      ∀ i, MemLp (fun ω => ∑ j, c i j ω * (L i j ω + G i ω j)) 2 P := fun hc hcE i =>
    memLp_completion_sum (A := τ • markGram (nuInf Λ) (Set.Ioi η) 4) (hL i) (hLm i) (hW i)
      (hWm i) (hGm i) (hlaw i) hC (hm _) (hL0 i) (hLL i) (hWL i) (hind i) (hc i)
      (memLp_of_integrable_energy (hm _) hΛ (hc i) (hcE i))
  have hsm : ∀ {c : Fin N → Fin 4 → Ω → ℝ}, (∀ i j, StronglyMeasurable[m i.castSucc] (c i j)) →
      ∀ i, StronglyMeasurable[m i.succ] (fun ω => ∑ j, c i j ω * (L i j ω + G i ω j)) :=
    fun {c} hc i => by
      refine (Finset.measurable_sum _ fun j _ => ?_).stronglyMeasurable
      exact ((hc i j).mono (hmono (Fin.castSucc_le_succ i))).measurable.mul ((hLa i j).add
        ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 4) => x j).comp (hGa i)))
  have hXa := h2 ha haE
  have hXa0 : ∀ i, P[fun ω => ∑ j, a i j ω * (L i j ω + G i ω j) | m i.castSucc] =ᵐ[P] 0 :=
    fun i => (hcell i (a i) (b i) (ha i) (hb i) (haE i) (hbE i)).1
  refine ⟨memLp_finsetSum s fun i _ => hXa i, ?_, ?_⟩
  · rw [integral_sum_mul_sum_of_condExp_eq_zero hmono hm hXa (h2 hb hbE) (hsm ha) (hsm hb) hXa0
      (fun i => (hcell i (b i) (a i) (hb i) (ha i) (hbE i) (haE i)).1) s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_condExp (hm i.castSucc),
      integral_congr_ae (hcell i (a i) (b i) (ha i) (hb i) (haE i) (hbE i)).2.2,
      integral_const_mul]
  · rw [integral_sum_mul_sum_of_condExp_eq_zero hmono hm hXa hW (hsm ha)
      (fun i => (hWa i).stronglyMeasurable) hXa0 hW0 s]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show (fun ω => (∑ j, a i j ω * (L i j ω + G i ω j)) * W i ω)
        = fun ω => W i ω * ∑ j, a i j ω * (L i j ω + G i ω j) from
        funext fun ω => mul_comm _ _,
      ← integral_condExp (hm i.castSucc),
      integral_congr_ae (hcell i (a i) (b i) (ha i) (hb i) (haE i) (hbE i)).2.1]
    simp

/-- §6.1.5 and Remark 6.1, the completed drive as grid drivers on the feature span. -/
theorem sec8_infmark_completed_drivers :
    APosteriori.PaperSpec.sec8_infmark_completed_drivers.{u} := by
  intro Ω mΩ P _ τ Λ η hτ hΛ hη hη1 N m hmono hm L W G hL hLm hW hWm hGm hlaw hL0 hLL hWL hW0
    hWW hind hLa hWa hGa q V
  have hC : (τ • markGram (nuInf Λ) (Set.Ioc 0 η) 4).PosSemidef :=
    (posSemidef_markGram Λ _ 4).smul hτ.le
  have hcell := fun (i : Fin N) (j k : Fin 4) =>
    completion_condExp (A := τ • markGram (nuInf Λ) (Set.Ioi η) 4) (hL i) (hLm i) (hW i)
      (hWm i) (hGm i) (hlaw i) hC (hm i.castSucc) (hL0 i) (hLL i) (hWL i) (hind i) j k
  set X : Fin N → Option (Fin 4) → Ω → ℝ := fun i k =>
    Option.elim k (W i) fun j ω => L i j ω + G i ω j with hXdef
  have hX : ∀ i k, MemLp (X i k) 2 P := fun i k => match k with
    | none => hW i
    | some j => (hL i j).add (moments_of_map_eq_multivariateGaussian (hGm i) (hlaw i) hC j j).1
  have hXm : ∀ i k, StronglyMeasurable[m i.succ] (X i k) := fun i k => match k with
    | none => (hWa i).stronglyMeasurable
    | some j => ((hLa i j).add ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 4) =>
        x j).comp (hGa i))).stronglyMeasurable
  have hX0 : ∀ i k, P[X i k | m i.castSucc] =ᵐ[P] 0 := fun i k => match k with
    | none => hW0 i
    | some j => (hcell i j j).1
  have hgram : ∀ j k : Fin 4, (τ • markGram (nuInf Λ) (Set.Ioi η) 4) j k
      + (τ • markGram (nuInf Λ) (Set.Ioc 0 η) 4) j k
      = τ * completedGram Λ 4 (some j) (some k) := by
    intro j k
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_add]
    rw [add_comm, ← Matrix.add_apply, ← markGram_univ_eq_add hη.le]
    simp only [markGram, Matrix.of_apply, Measure.restrict_univ,
      integral_weightedFeature_mul hΛ.le, Fin.val_inj, completedGram, Option.some_inj,
      Option.elim]
  have hXX : ∀ i k l, P[fun ω => X i k ω * X i l ω | m i.castSucc]
      =ᵐ[P] fun _ => τ * completedGram Λ 4 k l := by
    intro i k l
    rcases k with _ | j <;> rcases l with _ | k
    · exact (hWW i).trans (Eventually.of_forall fun _ => by simp [completedGram])
    · exact (hcell i k k).2.1.trans (Eventually.of_forall fun _ => by simp [completedGram])
    · exact (condExp_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)).trans
        ((hcell i j j).2.1.trans (Eventually.of_forall fun _ => by simp [completedGram]))
    · exact (hcell i j k).2.2.trans (Eventually.of_forall fun _ => hgram j k)
  refine ⟨⟨m, hm, hmono, τ, hτ, fun i => OneStep.L2IncrementStep.ofCondMoments
    (hmono (Fin.castSucc_le_succ i)) (hm i.succ) (completedCoord Λ 4) (completedGram Λ 4)
    (norm_sq_eq_completedCoord hΛ) (hX i) (hXm i) (hX0 i) (hXX i)⟩, rfl, rfl, ?_⟩
  intro i U hU hUm z a hz ha
  refine (OneStep.L2IncrementStep.ofCondMoments_I_toLpMeas (hmono (Fin.castSucc_le_succ i))
    (hm i.succ) (completedCoord Λ 4) (completedGram Λ 4) (norm_sq_eq_completedCoord hΛ) (hX i)
    (hXm i) (hX0 i) (hXX i) hU hUm).trans (Eventually.of_forall fun ω => ?_)
  have hcoord : ∀ j, completedCoord Λ 4 (some j) (U ω) = a j ω := fun j => by
    calc completedCoord Λ 4 (some j) (U ω)
        = Λ⁻¹ * inner ℝ (featureLp Λ j) (∑ k, a k ω • featureLp Λ k) := by
          rw [completedCoord_some]
          congr 2
          exact ha ω
      _ = a j ω := by
          rw [inner_featureLp_sum hΛ.le]
          field_simp
  beta_reduce
  rw [Fintype.sum_option]
  simp only [hXdef, Option.elim, completedCoord_none, hcoord]
  rw [← hz ω]
  rfl

/-- **The hypotheses of the completed drivers hold on a printed grid.** At the printed `Λ = 1`,
`η = 10⁻³` and the grid of `N = 20` steps of length `τ = 1/20`, over a Lévy driver with mark measure
`ν_∞` and the filtration enlarged by a standard Gaussian initial datum `ξ`, with a Gaussian vector
`Gᵢ` of law `N(0, τ Σ(η))` for each cell: the node σ-algebra `mₖ` is `ℱ_{tₖ}` joined with the
draws `Gₗ` of the earlier cells `l < k`; on the cell `(tᵢ, tᵢ₊₁]`, `Lᵢⱼ` and `Wᵢ` are
`mᵢ₊₁`-measurable versions of the compensated large-jump increment `∫ 1_{(η, ∞)} qⱼ ΔÑᵢ` and of
the Brownian increment `ΔWᵢ`, with `E[Wᵢ | mᵢ] = 0` and `E[Wᵢ² | mᵢ] = τ`; and `Gᵢ` is
independent of `mᵢ` jointly with the cell's increments. The entries `Σ(η)₀₀ = 1/1000` and
`Γ(η)₀₀ = 999/1000` are positive. -/
theorem sec8_infmark_completed_drivers_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (nuInf 1)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
      (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hτ : (0 : ℝ) < 1 / 20) (ξ : Ω → ℝ)
      (m : Fin 21 → MeasurableSpace Ω) (L : Fin 20 → Fin 4 → Ω → ℝ) (W : Fin 20 → Ω → ℝ)
      (G : Fin 20 → Ω → EuclideanSpace ℝ (Fin 4)),
      𝒢₀ = MeasurableSpace.comap ξ inferInstance ∧ HasLaw ξ (gaussianReal 0 1) P
      ∧ (∀ k, m k = enlJoint 𝒢₀ D h𝒢₀ (gridNode (1 / 20) k)
          ⊔ ⨆ (l : Fin 20) (_ : (l : ℕ) < (k : ℕ)), MeasurableSpace.comap (G l) inferInstance)
      ∧ (∀ i j, L i j =ᵐ[P] gridJump D h𝒢₀ hind₀ hτ i
          (memLp_const (largeJumpFeature 1 (1 / 1000) j)) stronglyMeasurable_const)
      ∧ (∀ i, W i =ᵐ[P] gridDW D (1 / 20) i 0)
      ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 1000 ∧ (1 / 1000 : ℝ) < 1
      ∧ Monotone m ∧ (∀ k, m k ≤ mΩ)
      ∧ (∀ i j, MemLp (L i j) 2 P) ∧ (∀ i j, Measurable (L i j)) ∧ (∀ i, MemLp (W i) 2 P)
      ∧ (∀ i, Measurable (W i)) ∧ (∀ i, Measurable (G i))
      ∧ (∀ i, P.map (G i)
        = multivariateGaussian 0 ((1 / 20 : ℝ) • markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4))
      ∧ (∀ i j, P[L i j | m i.castSucc] =ᵐ[P] 0)
      ∧ (∀ i j k, P[fun ω => L i j ω * L i k ω | m i.castSucc] =ᵐ[P]
          fun _ => 1 / 20 * markGram (nuInf 1) (Set.Ioi (1 / 1000)) 4 j k)
      ∧ (∀ i j, P[fun ω => W i ω * L i j ω | m i.castSucc] =ᵐ[P] 0)
      ∧ (∀ i, P[W i | m i.castSucc] =ᵐ[P] 0)
      ∧ (∀ i, P[fun ω => W i ω * W i ω | m i.castSucc] =ᵐ[P] fun _ => 1 / 20)
      ∧ (∀ i, Indep (MeasurableSpace.comap (G i) inferInstance)
          (m i.castSucc ⊔ (⨆ j, MeasurableSpace.comap (L i j) inferInstance)
            ⊔ MeasurableSpace.comap (W i) inferInstance) P)
      ∧ (∀ i j, Measurable[m i.succ] (L i j)) ∧ (∀ i, Measurable[m i.succ] (W i))
      ∧ (∀ i, Measurable[m i.succ] (G i))
      ∧ markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4 0 0 = 1 / 1000
      ∧ markGram (nuInf 1) (Set.Ioi (1 / 1000)) 4 0 0 = 999 / 1000 := by
  obtain ⟨Ω₁, _, P₁, _, D₁, X₀, hX₀m, hX₀law, hind⟩ :=
    LevyDriver.exists_gaussianInitial 1 ℝ (nuInf 1) 0 1
  set Qg := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4))
    ((1 / 20 : ℝ) • markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4)
  set Q := Measure.pi fun _ : Fin 20 => Qg
  set D := D₁.comap (measurePreserving_fst (μ := P₁) (ν := Q))
  have h𝒢₀ := comap_fst_le_prod (S := Fin 20 → EuclideanSpace ℝ (Fin 4)) hX₀m.comap_le
  have hind₀ := indep_comap_fst_iSup_filtration_comap (Q := Q) D₁ hX₀m.comap_le hind
  have hτ : (0 : ℝ) < 1 / 20 := by norm_num
  set 𝔇 := levyL2GridDriversEnl _ D h𝒢₀ hind₀ hτ 20
  -- the Gaussian draws and the σ-algebras of the past draws
  set G : Fin 20 → Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) → EuclideanSpace ℝ (Fin 4) :=
    fun i ω => ω.2 i
  have hGm : ∀ i, Measurable (G i) := fun i => (measurable_pi_apply i).comp measurable_snd
  set ℬ : Fin 21 → MeasurableSpace (Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4))) :=
    fun k => ⨆ (l : Fin 20) (_ : (l : ℕ) < (k : ℕ)), MeasurableSpace.comap (G l) inferInstance
  have hℬsnd : ∀ k, ℬ k ≤ MeasurableSpace.comap Prod.snd inferInstance := fun k =>
    iSup₂_le fun l _ => ((measurable_pi_apply l).comp (comap_measurable Prod.snd)).comap_le
  have hℬle : ∀ k,
      ℬ k ≤ (inferInstance : MeasurableSpace (Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)))) :=
    fun k => (hℬsnd k).trans measurable_snd.comap_le
  set m : Fin 21 → MeasurableSpace (Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4))) :=
    fun k => 𝔇.ℱ k ⊔ ℬ k
  have hmono : Monotone m := fun a b hab => sup_le_sup (𝔇.mono hab)
    (iSup₂_mono' fun l hl => ⟨l, lt_of_lt_of_le hl (Fin.le_iff_val_le_val.1 hab), le_rfl⟩)
  -- versions of the increments measurable at the next node
  have hexL : ∀ (i : Fin 20) (j : Fin 4), ∃ g : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) → ℝ,
      StronglyMeasurable[𝔇.ℱ i.succ] g ∧ gridJump D h𝒢₀ hind₀ hτ i
        (memLp_const (largeJumpFeature 1 (1 / 1000) j)) stronglyMeasurable_const =ᵐ[P₁.prod Q] g :=
    fun i j => ((𝔇.step i).restrict (jumpIntegrand 1 (nuInf 1))).exists_stronglyMeasurable_ae_eq
      (OneStep.toLpMeas _ (memLp_const (largeJumpFeature 1 (1 / 1000) j)) stronglyMeasurable_const)
  choose Lg hLg hLae using hexL
  have hexW : ∀ i : Fin 20, ∃ g : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) → ℝ,
      StronglyMeasurable[𝔇.ℱ i.succ] g ∧ gridDW D (1 / 20) i 0 =ᵐ[P₁.prod Q] g := fun i => by
    obtain ⟨g, hg, hIg⟩ := (𝔇.step i).exists_stronglyMeasurable_ae_eq
      (OneStep.toLpMeas _ (memLp_const (brownianUnit (nuInf 1) 0)) stronglyMeasurable_const)
    exact ⟨g, hg, (gridDW_ae_eq_I D h𝒢₀ hind₀ hτ i 0).trans hIg⟩
  choose Wg hWg hWae using hexW
  have hLmem : ∀ i j, MemLp (Lg i j) 2 (P₁.prod Q) := fun i j => (Lp.memLp _).ae_eq (hLae i j)
  have hWmem : ∀ i, MemLp (Wg i) 2 (P₁.prod Q) := fun i =>
    (memLp_brownianCellIncrement 0 (gridNode_nonneg hτ.le _) (gridNode_lt_succ hτ _)).ae_eq
      (hWae i)
  -- the node σ-algebra of the driver at the next node is independent of the past draws
  have hindℬ : ∀ i : Fin 20, Indep (𝔇.ℱ i.succ) (ℬ i.castSucc) (P₁.prod Q) := fun i =>
    indep_of_indep_of_le_right (indep_of_indep_of_le_left
      (indep_comap_snd_aug_comap_fst (P := P₁) (Q := Q)).symm
      (enlJoint_comap_fst_le (Q := Q) D₁ hX₀m.comap_le (gridNode_nonneg hτ.le _))) (hℬsnd _)
  have hcond : ∀ (i : Fin 20) {f : Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)) → ℝ},
      Integrable f (P₁.prod Q) → StronglyMeasurable[𝔇.ℱ i.succ] f →
      (P₁.prod Q)[f | m i.castSucc] =ᵐ[P₁.prod Q] (P₁.prod Q)[f | 𝔇.ℱ i.castSucc] :=
    fun i _ hf hfm => condExp_sup_of_indep (𝔇.mono (Fin.castSucc_le_succ i))
      (𝔇.le_ambient _) (hℬle _) (hindℬ i) hf hfm
  -- the conditional moments of the increments given the node σ-algebra of the driver
  have hL0 : ∀ i j, (P₁.prod Q)[Lg i j | 𝔇.ℱ i.castSucc] =ᵐ[P₁.prod Q] 0 := fun i j =>
    (condExp_congr_ae (hLae i j).symm).trans (condExp_gridJump D h𝒢₀ hind₀ hτ i _ _)
  have hLL : ∀ i (j k : Fin 4), (P₁.prod Q)[fun ω => Lg i j ω * Lg i k ω | 𝔇.ℱ i.castSucc]
      =ᵐ[P₁.prod Q] fun _ => 1 / 20 * markGram (nuInf 1) (Set.Ioi (1 / 1000)) 4 j k :=
    fun i j k => (condExp_congr_ae ((hLae i j).symm.mul (hLae i k).symm)).trans
      (condExp_gridJump_largeJumpFeature_mul D h𝒢₀ hind₀ hτ _ i j k)
  have hWL : ∀ i (j : Fin 4), (P₁.prod Q)[fun ω => Wg i ω * Lg i j ω | 𝔇.ℱ i.castSucc]
      =ᵐ[P₁.prod Q] 0 := fun i j =>
    (condExp_congr_ae ((hWae i).symm.mul (hLae i j).symm)).trans
      (condExp_gridDW_mul_gridJump D h𝒢₀ hind₀ hτ i 0 _ _)
  have hW0 : ∀ i, (P₁.prod Q)[Wg i | 𝔇.ℱ i.castSucc] =ᵐ[P₁.prod Q] 0 := fun i =>
    (condExp_congr_ae (hWae i).symm).trans (condExp_gridDW D h𝒢₀ hind₀ hτ i 0)
  have hWW : ∀ i, (P₁.prod Q)[fun ω => Wg i ω * Wg i ω | 𝔇.ℱ i.castSucc]
      =ᵐ[P₁.prod Q] fun _ => 1 / 20 := fun i =>
    (condExp_congr_ae ((hWae i).symm.mul (hWae i).symm)).trans
      ((condExp_gridDW_mul_gridDW D h𝒢₀ hind₀ hτ i 0 0).trans
        (Eventually.of_forall fun _ => if_pos rfl))
  set ℭ : Set (Fin 20) → MeasurableSpace (Fin 20 → EuclideanSpace ℝ (Fin 4)) :=
    fun T => ⨆ l ∈ T, MeasurableSpace.comap (fun x => x l) inferInstance
  have hℭ : ∀ T, ℭ T ≤ (inferInstance : MeasurableSpace (Fin 20 → EuclideanSpace ℝ (Fin 4))) :=
    fun T => iSup₂_le fun l _ => (measurable_pi_apply l).comap_le
  -- the draw of a cell is independent of the node σ-algebra, the past draws and the increments
  have hindG : ∀ i : Fin 20, Indep (MeasurableSpace.comap (G i) inferInstance)
      (m i.castSucc ⊔ (⨆ j, MeasurableSpace.comap (Lg i j) inferInstance)
        ⊔ MeasurableSpace.comap (Wg i) inferInstance) (P₁.prod Q) := by
    intro i
    have hpi : Indep (ℭ {i}) (ℭ {l | (l : ℕ) < (i : ℕ)}) Q :=
      indep_iSup_of_disjoint (fun l => (measurable_pi_apply l).comap_le)
        ((iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id))
        (Set.disjoint_singleton_left.2 (by simp))
    have h2 := (LevyStochCalc.Probability.indep_aug (P₁.prod Q)
      (indep_comap_snd_sup_comap_fst (μ := P₁) (hℭ _) (hℭ _) hpi).symm).symm
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h2 ?_) ?_
    · exact (((comap_measurable (fun x : Fin 20 → EuclideanSpace ℝ (Fin 4) => x i)).mono
        (le_iSup₂ (f := fun l (_ : l ∈ ({i} : Set (Fin 20))) =>
          MeasurableSpace.comap (fun x : Fin 20 → EuclideanSpace ℝ (Fin 4) => x l) inferInstance)
          i rfl) le_rfl).comp (comap_measurable Prod.snd)).comap_le
    · have hF : 𝔇.ℱ i.succ ≤ LevyStochCalc.Probability.aug
          (MeasurableSpace.comap Prod.fst inferInstance
            ⊔ (ℭ {l | (l : ℕ) < (i : ℕ)}).comap Prod.snd) inferInstance (P₁.prod Q) :=
        (enlJoint_comap_fst_le (Q := Q) D₁ hX₀m.comap_le (gridNode_nonneg hτ.le _)).trans
          (LevyStochCalc.Probability.aug_mono le_sup_left)
      refine sup_le (sup_le (sup_le ((𝔇.mono (Fin.castSucc_le_succ i)).trans hF) ?_)
        (iSup_le fun j => (hLg i j).measurable.comap_le.trans hF))
        ((hWg i).measurable.comap_le.trans hF)
      refine (iSup₂_le fun l hl => ?_).trans
        (le_sup_right.trans (LevyStochCalc.Probability.le_aug ?_))
      · exact (((comap_measurable (fun x : Fin 20 → EuclideanSpace ℝ (Fin 4) => x l)).mono
          (le_iSup₂ (f := fun l (_ : l ∈ {l : Fin 20 | (l : ℕ) < (i : ℕ)}) =>
            MeasurableSpace.comap (fun x : Fin 20 → EuclideanSpace ℝ (Fin 4) => x l)
              inferInstance) l hl) le_rfl).comp (comap_measurable Prod.snd)).comap_le
      · exact sup_le measurable_fst.comap_le
          ((MeasurableSpace.comap_mono (hℭ _)).trans measurable_snd.comap_le)
  have hGsucc : ∀ i : Fin 20, Measurable[m i.succ] (G i) := fun i =>
    measurable_iff_comap_le.2 (le_sup_of_le_right (le_iSup₂_of_le
      (f := fun (l : Fin 20) (_ : (l : ℕ) < ((i.succ : Fin 21) : ℕ)) =>
        MeasurableSpace.comap (G l) inferInstance) i (by simp) le_rfl))
  have hSig : markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4 0 0 = 1 / 1000 := by
    rw [markGram_zero_zero_Ioc zero_le_one (by norm_num) (by norm_num) 3]
    norm_num
  have hGam : markGram (nuInf 1) (Set.Ioi (1 / 1000)) 4 0 0 = 999 / 1000 := by
    have hset : Set.Ioi (1 / 1000 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc (1 / 1000) 1 := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, by linarith, h3⟩
    rw [markGram, Matrix.of_apply, Fin.val_zero,
      setIntegral_weightedFeature_zero_sq zero_le_one measurableSet_Ioi, hset, Measure.real_def,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨Ω₁ × (Fin 20 → EuclideanSpace ℝ (Fin 4)), _, inferInstance, P₁.prod Q, inferInstance,
    D, h𝒢₀, hind₀, hτ, fun ω => X₀ ω.1, m, Lg, Wg, G, MeasurableSpace.comap_comp,
    hX₀law.comp measurePreserving_fst.hasLaw, fun _ => rfl, fun i j => (hLae i j).symm,
    fun i => (hWae i).symm, one_pos, by norm_num, by norm_num, hmono,
    fun k => sup_le (𝔇.le_ambient k) (hℬle k), hLmem,
    fun i j => ((hLg i j).mono (𝔇.le_ambient _)).measurable, hWmem,
    fun i => ((hWg i).mono (𝔇.le_ambient _)).measurable, hGm,
    fun i => ((measurePreserving_eval (fun _ : Fin 20 => Qg) i).comp measurePreserving_snd).map_eq,
    fun i j => (hcond i ((hLmem i j).integrable one_le_two) (hLg i j)).trans (hL0 i j),
    fun i j k => (hcond i (f := fun ω => Lg i j ω * Lg i k ω)
      ((hLmem i j).integrable_mul (hLmem i k)) ((hLg i j).mul (hLg i k))).trans (hLL i j k),
    fun i j => (hcond i (f := fun ω => Wg i ω * Lg i j ω)
      ((hWmem i).integrable_mul (hLmem i j)) ((hWg i).mul (hLg i j))).trans (hWL i j),
    fun i => (hcond i ((hWmem i).integrable one_le_two) (hWg i)).trans (hW0 i),
    fun i => (hcond i (f := fun ω => Wg i ω * Wg i ω)
      ((hWmem i).integrable_mul (hWmem i)) ((hWg i).mul (hWg i))).trans (hWW i), hindG,
    fun i j => ((hLg i j).mono le_sup_left).measurable,
    fun i => ((hWg i).mono le_sup_left).measurable, hGsucc, hSig, hGam⟩

/-- **The hypotheses of the cumulative completion hold on a printed grid.** At the printed
`Λ = 1`, `η = 10⁻³` and the grid of `N = 20` steps of length `τ = 1/20`, over a Lévy driver with
mark measure `ν_∞` and the filtration enlarged by a standard Gaussian initial datum `ξ`, with a
Gaussian vector `Gᵢ` of law `N(0, τ Σ(η))` for each cell: the node σ-algebra `mₖ` is `ℱ_{tₖ}`
joined with the draws `Gₗ` of the earlier cells `l < k`; on the cell `(tᵢ, tᵢ₊₁]`, `Lᵢⱼ` and
`Wᵢ` are `mᵢ₊₁`-measurable versions of the compensated large-jump increment
`∫ 1_{(η, ∞)} qⱼ ΔÑᵢ` and of the Brownian increment `ΔWᵢ`; and `Gᵢ` is independent of `mᵢ`
jointly with the cell's increments. The entries `Σ(η)₀₀ = 1/1000` and `Γ(η)₀₀ = 999/1000` are
positive. -/
theorem sec8_infmark_completion_cumulative_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (nuInf 1)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
      (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hτ : (0 : ℝ) < 1 / 20) (ξ : Ω → ℝ)
      (m : Fin 21 → MeasurableSpace Ω) (L : Fin 20 → Fin 4 → Ω → ℝ) (W : Fin 20 → Ω → ℝ)
      (G : Fin 20 → Ω → EuclideanSpace ℝ (Fin 4)),
      𝒢₀ = MeasurableSpace.comap ξ inferInstance ∧ HasLaw ξ (gaussianReal 0 1) P
      ∧ (∀ k, m k = enlJoint 𝒢₀ D h𝒢₀ (gridNode (1 / 20) k)
          ⊔ ⨆ (l : Fin 20) (_ : (l : ℕ) < (k : ℕ)), MeasurableSpace.comap (G l) inferInstance)
      ∧ (∀ i j, L i j =ᵐ[P] gridJump D h𝒢₀ hind₀ hτ i
          (memLp_const (largeJumpFeature 1 (1 / 1000) j)) stronglyMeasurable_const)
      ∧ (∀ i, W i =ᵐ[P] gridDW D (1 / 20) i 0)
      ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 1000 ∧ (1 / 1000 : ℝ) < 1
      ∧ Monotone m ∧ (∀ k, m k ≤ mΩ)
      ∧ (∀ i j, MemLp (L i j) 2 P) ∧ (∀ i j, Measurable (L i j)) ∧ (∀ i, MemLp (W i) 2 P)
      ∧ (∀ i, Measurable (W i)) ∧ (∀ i, Measurable (G i))
      ∧ (∀ i, P.map (G i)
        = multivariateGaussian 0 ((1 / 20 : ℝ) • markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4))
      ∧ (∀ i j, P[L i j | m i.castSucc] =ᵐ[P] 0)
      ∧ (∀ i j k, P[fun ω => L i j ω * L i k ω | m i.castSucc] =ᵐ[P]
          fun _ => 1 / 20 * markGram (nuInf 1) (Set.Ioi (1 / 1000)) 4 j k)
      ∧ (∀ i j, P[fun ω => W i ω * L i j ω | m i.castSucc] =ᵐ[P] 0)
      ∧ (∀ i, P[W i | m i.castSucc] =ᵐ[P] 0)
      ∧ (∀ i, Indep (MeasurableSpace.comap (G i) inferInstance)
          (m i.castSucc ⊔ (⨆ j, MeasurableSpace.comap (L i j) inferInstance)
            ⊔ MeasurableSpace.comap (W i) inferInstance) P)
      ∧ (∀ i j, Measurable[m i.succ] (L i j)) ∧ (∀ i, Measurable[m i.succ] (W i))
      ∧ (∀ i, Measurable[m i.succ] (G i))
      ∧ markGram (nuInf 1) (Set.Ioc 0 (1 / 1000)) 4 0 0 = 1 / 1000
      ∧ markGram (nuInf 1) (Set.Ioi (1 / 1000)) 4 0 0 = 999 / 1000 := by
  obtain ⟨Ω, 𝒢₀, mΩ, P, hP, D, h𝒢₀, hind₀, hτ, ξ, m, L, W, G, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, -, h21, h22, h23, h24, h25, h26⟩ :=
    sec8_infmark_completed_drivers_hypotheses
  exact ⟨Ω, 𝒢₀, mΩ, P, hP, D, h𝒢₀, hind₀, hτ, ξ, m, L, W, G, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩

/-- §6.1.5, the moments of the Lévy measure. -/
theorem sec8_infmark_measure : APosteriori.PaperSpec.sec8_infmark_measure := fun _ hΛ =>
  ⟨nuInf_univ hΛ, lintegral_ofReal_nuInf hΛ, lintegral_ofReal_sq_nuInf hΛ.le,
    withDensity_sq_nuInf hΛ.le, fun _ hf => lintegral_enorm_mul_sq_nuInf hf⟩

/-- §6.1.5, the Gram matrix of the weighted features. -/
theorem sec8_infmark_gram : APosteriori.PaperSpec.sec8_infmark_gram := fun Λ hΛ j k =>
  ⟨memLp_weightedFeature Λ j, integral_weightedFeature_mul hΛ.le j k⟩

/-- §6.1.5, the size of the small-jump covariance. -/
theorem sec8_infmark_cov : APosteriori.PaperSpec.sec8_infmark_cov := fun _ hΛ _ hη hη1 j k =>
  abs_setIntegral_Ioc_weightedFeature_mul_le hΛ.le hη hη1 j k

/-- §6.1.5, the off-profile ratio under truncation-only scoring. -/
theorem sec8_infmark_offprofile : APosteriori.PaperSpec.sec8_infmark_offprofile.{u} := by
  intro Ω _ P Λ η hΛ hη hη1 j N τ a σjj S Dfull Dtrunc hσ hS hfull htrunc
  have hΓ := setIntegral_Ioi_weightedFeature_sq hΛ.le hη j
  have hpos := setIntegral_Ioi_weightedFeature_sq_pos hΛ hη hη1 j
  rw [hΓ, ← hσ] at hpos
  have hq : ∫ e, weightedFeature j e ^ 2 ∂nuInf Λ = Λ := by
    simp only [sq]
    rw [integral_weightedFeature_mul hΛ.le, if_pos rfl]
  have hfull' : Dfull = Λ * S := by
    have h := sum_integral_setIntegral_mul_weightedFeature_sq (Λ := Λ) P Set.univ j τ a
    simp only [Measure.restrict_univ] at h
    rw [hfull, h, hq, hS]
  have htrunc' : Dtrunc = (Λ - σjj) * S := by
    rw [htrunc, sum_integral_setIntegral_mul_weightedFeature_sq P (Set.Ioi η) j τ a, hΓ, ← hσ,
      hS]
  have hσ0 : 0 ≤ σjj := by
    rw [hσ]
    exact setIntegral_nonneg measurableSet_Ioc fun e _ => sq_nonneg _
  refine ⟨hfull', htrunc', hpos, fun Epi => ?_, ?_, fun h4 => ?_⟩
  · rw [hfull', htrunc', mul_div_assoc', ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
  · rw [one_le_div hpos]
    linarith
  · have hσle : σjj ≤ 2 * Λ * η := by
      have h := abs_setIntegral_Ioc_weightedFeature_mul_le hΛ.le hη hη1.le j j
      rw [hσ]
      simp only [sq]
      exact (le_abs_self _).trans h
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg (sub_nonneg.2 hσle) (by linarith : (0 : ℝ) ≤ 1 + 4 * η),
      mul_nonneg (mul_nonneg hΛ.le hη) (by linarith : (0 : ℝ) ≤ 1 - 4 * η)]

/-- **The hypotheses of the moment and Gram statements hold at the printed `Λ = 1`.** -/
theorem sec8_infmark_Lambda_hypotheses : (0 : ℝ) < 1 := one_pos

/-- **The hypotheses of the covariance bound hold at the printed `Λ = 1`, `η = 10⁻³`.** -/
theorem sec8_infmark_cov_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 1000 ∧ (1 / 1000 : ℝ) ≤ 1 := by
  norm_num

/-- **The hypotheses of the off-profile statement hold at the printed `Λ = 1`, `η = 10⁻³`**, and
the coefficient `a ≡ 1` on one step of length `1` over a one-point probability space has
`S = ∑ᵢ τ E aᵢ² = 1 > 0`, so the two energies are `Λ S` and `(Λ − Σ(η)ⱼⱼ) S` with `S ≠ 0`. -/
theorem sec8_infmark_offprofile_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 1000 ∧ (1 / 1000 : ℝ) < 1 ∧ (1 / 1000 : ℝ) ≤ 1 / 4
      ∧ 0 < ∑ _i : Fin 1, (1 : ℝ) * ∫ _ω, (1 : ℝ) ^ 2 ∂(Measure.dirac ()) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp

/-- §6.1.5, the exact jump integrand at infinite activity. -/
theorem sec8_infmark_integrand : APosteriori.PaperSpec.sec8_infmark_integrand.{u, w} := by
  intro Ω 𝒢₀ mΩ Λ hΛ P _ d D h𝒢₀ hind₀ T N _ hτ abar cbar Gbar β₁ β₂ h σ₀ h₀ A Θ hβ₁ hβ₂ hlast
    hrec hh hs hf
  obtain ⟨h1, h2⟩ := HVecTuple.scalarBench_profile
    (χ := fun e => e * (1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e))) hτ.le hβ₁ hβ₂ hlast hrec
    hh hs hf
  refine ⟨h1, fun i => ?_⟩
  filter_upwards [h2 i] with ω hω
  filter_upwards [hω] with e he
  refine ⟨he, ?_⟩
  rw [he]
  simp only [weightedFeature, cosBasis, ↓reduceIte, one_ne_zero, Nat.cast_one, one_mul]
  ring

/-- **The hypotheses of the infinite-activity integrand hold at the printed `Λ = 1`.** With the
jump floor `h₀ = χ_∞ ∈ L²(ν_∞)` (`h0Inf`, `h = 1`), for some number `N` of steps the linear
benchmark of `exists_scalarBench_solution` over `ν_∞` has an exact discrete solution, the scalar
Riccati recursion at `τ = 1/N`, `β₁ = β₂ = 1` has a solution, and that solution is positive, so
the integrand is not zero. -/
theorem sec8_infmark_integrand_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (nuInf 1))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (A : Fin (N + 1) → ℝ)
      (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      A (Fin.last N) = 1
      ∧ (∀ i : Fin N, A i.castSucc = (A i.succ + 1 / N * 1) / (1 + 1 / N * 1 * A i.succ))
      ∧ (∀ᵐ e ∂nuInf 1, h0Inf 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) e 0
          = 1 * (e * (1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e))))
      ∧ Θ.IsScheme
      ∧ Θ.Follows (benchCoeffs (nuInf 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1
          (EuclideanSpace.single (0, 0) 1) (h0Inf 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))
          1
      ∧ ∀ k, 0 < A k := by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θ, hs, hf⟩ :=
    exists_scalarBench_solution (nuInf 1) (h0Inf 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ,
    fullRicRec (1 / N) 1 1 N, Θ, ?_, fun i => ?_, ?_, hs, hf,
    fullRicRec_pos hτ.le zero_le_one zero_le_one⟩
  · rw [fullRicRec, Fin.reverseInduction_last]
  · simp only [fullRicRec, Fin.reverseInduction_castSucc]
  · filter_upwards [coeFn_h0Inf 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))] with e he
    rw [he, one_mul]
    simp [chiInf]

end APosteriori.Acceptance
