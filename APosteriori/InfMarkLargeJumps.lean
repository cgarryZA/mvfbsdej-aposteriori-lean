/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.InfMarkEnergy
import APosteriori.IncrementCovariances
import APosteriori.InfMarkRate
import LevyStochCalc.Driver.GaussianInitial
import LevyStochCalc.Poisson.CompensatedProfileRaw

/-!
# The large-jump feature increments of the infinite-activity benchmark

For the Lévy measure `ν_∞ = Λ e⁻² de` on `(0, 1]` of §6.1.5 of the a-posteriori paper, a cutoff
`0 < η ≤ 1` and the weighted features `qⱼ`, the large-jump feature profile is
`1_{(η, ∞)} qⱼ ∈ L²(ν_∞)`. Over a grid cell `(tᵢ, tᵢ₊₁]` of a Lévy driver with intensity `ν_∞`, its
compensated integral `Lⱼ = ∫ 1_{(η, ∞)} qⱼ ΔÑᵢ` is almost surely the integral of `1_{(η, ∞)} qⱼ`
against the marks of the cell minus its compensator `τ ∫_{(η, ∞)} qⱼ dν_∞`, and
`Eᵢ[Lⱼ Lₖ] = τ Γ(η)ⱼₖ`.

On the product `Ω × S` of the driver's probability space with a second probability space, read
the driver off the first coordinate, with an initial σ-algebra that factors through the first
coordinate. Every node σ-algebra of the enlarged filtration, every compensated integral of a
deterministic mark profile over a cell and every Brownian increment of a cell lies, up to null
sets, in the σ-algebra of the first coordinate, so the second coordinate is independent of all of
them.

## Main definitions

* `largeJumpFeature` — the large-jump feature profile `1_{(η, ∞)} qⱼ`.

## Main statements

* `integral_largeJumpFeature_mul` — `∫ 1_{(η,∞)} qⱼ · 1_{(η,∞)} qₖ dν_∞ = Γ(η)ⱼₖ`.
* `gridJump_largeJumpFeature_ae_eq` — the large-jump feature increment of a cell is the
  integral against the marks of the cell minus its compensator.
* `condExp_gridJump_largeJumpFeature_mul` — `Eᵢ[Lⱼ Lₖ] = τ Γ(η)ⱼₖ`.
* `condExp_sup_of_indep` — `E[f | 𝒜 ⊔ ℬ] = E[f | 𝒜]` for `f` measurable for a σ-algebra
  containing `𝒜` and independent of `ℬ`.
* `indep_comap_snd_sup_comap_fst` — on a product, a σ-algebra of the second factor is independent
  of an independent one joined with the whole first factor.
* `indep_comap_snd_cell` — on the product space, the second coordinate is independent of the
  node σ-algebra, the compensated integrals and a Brownian increment of a cell.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ APosteriori.OneStep
  MVFBSDEJ.WellPosedness.Enlarged

universe u v w

/-! ### The large-jump feature profiles -/

/-- The large-jump feature profile `1_{(η, ∞)} qⱼ ∈ L²(ν_∞)`. -/
noncomputable def largeJumpFeature (Λ η : ℝ) (j : ℕ) : Lp ℝ 2 (nuInf Λ) :=
  ((memLp_weightedFeature Λ j).indicator (measurableSet_Ioi (a := η))).toLp
    ((Set.Ioi η).indicator (weightedFeature j))

/-- The pairing of two large-jump feature profiles is the entry
`Γ(η)ⱼₖ = ∫_{(η, ∞)} qⱼ qₖ dν_∞` of the large-jump Gram matrix. -/
theorem integral_largeJumpFeature_mul (Λ η : ℝ) (j k : ℕ) :
    ∫ e, largeJumpFeature Λ η j e * largeJumpFeature Λ η k e ∂nuInf Λ
      = ∫ e in Set.Ioi η, weightedFeature j e * weightedFeature k e ∂nuInf Λ := by
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [((memLp_weightedFeature Λ j).indicator (measurableSet_Ioi (a := η))).coeFn_toLp,
    ((memLp_weightedFeature Λ k).indicator (measurableSet_Ioi (a := η))).coeFn_toLp] with e h1 h2
  simp only [largeJumpFeature]
  rw [h1, h2]
  by_cases he : e ∈ Set.Ioi η
  · simp only [Set.indicator_of_mem he]
  · simp only [Set.indicator_of_notMem he, mul_zero]

/-- The large-jump feature profile is `ν_∞`-integrable for a cutoff `0 < η ≤ 1`. -/
theorem integrable_indicator_Ioi_weightedFeature {Λ η : ℝ} (hΛ : 0 ≤ Λ) (hη : 0 < η)
    (hη1 : η ≤ 1) (j : ℕ) :
    Integrable ((Set.Ioi η).indicator (weightedFeature j)) (nuInf Λ) := by
  haveI : IsFiniteMeasure ((nuInf Λ).restrict (Set.Ioi η)) :=
    isFiniteMeasure_restrict.mpr (by rw [nuInf_Ioi hΛ hη hη1]; exact ENNReal.ofReal_ne_top)
  exact (integrable_indicator_iff measurableSet_Ioi).mpr
    (((memLp_weightedFeature Λ j).restrict (Set.Ioi η)).integrable one_le_two)

/-! ### The increments over a grid cell -/

section Cell

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {d : ℕ} {Λ : ℝ} (D : LevyDriver.{u, 0, w} P d (nuInf Λ))
  (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {τ : ℝ} (hτ : 0 < τ) {n : ℕ}

/-- **The large-jump feature increment is a compensated sum over the large marks.** Over the cell
`(tᵢ, tᵢ₊₁]`, the compensated integral of `1_{(η, ∞)} qⱼ` is almost surely the integral of
`1_{(η, ∞)} qⱼ` against the marks of the cell minus its compensator `τ ∫_{(η, ∞)} qⱼ dν_∞`. -/
theorem gridJump_largeJumpFeature_ae_eq (hΛ : 0 ≤ Λ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (i : Fin n) (j : ℕ) :
    gridJump D h𝒢₀ hind₀ hτ i (memLp_const (largeJumpFeature Λ η j)) stronglyMeasurable_const
      =ᵐ[P] fun ω => (∫ q in Set.Ioc (gridNode τ i) (gridNode τ (i + 1)) ×ˢ Set.univ,
          (Set.Ioi η).indicator (weightedFeature j) q.2 ∂D.N.N ω)
        - τ * ∫ e in Set.Ioi η, weightedFeature j e ∂nuInf Λ := by
  have hcongr : ∀ {a a' : Ω → Lp ℝ 2 (nuInf Λ)} (_ : a = a') (ha : MemLp a 2 P)
      (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a) (ha' : MemLp a' 2 P)
      (ham' : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a'),
      gridJump D h𝒢₀ hind₀ hτ i ha ham = gridJump D h𝒢₀ hind₀ hτ i ha' ham' := by
    rintro a _ rfl _ _ _ _
    rfl
  have hf := (memLp_weightedFeature Λ j).indicator (measurableSet_Ioi (a := η))
  have ha := (memLp_const (μ := P) (p := 2) (largeJumpFeature Λ η j)).indicator
    MeasurableSet.univ
  have ham := (stronglyMeasurable_const : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
    fun _ : Ω => largeJumpFeature Λ η j).indicator MeasurableSet.univ
  have h1 := gridJump_indicator_ae_eq D h𝒢₀ hind₀ hτ i MeasurableSet.univ
    (largeJumpFeature Λ η j) ha ham
  have h2 := Poisson.compensatedProfile_ae_eq_integral_sub D.N
    (integrable_indicator_Ioi_weightedFeature hΛ hη hη1 j) hf (gridNode_nonneg hτ.le i)
    (gridNode_lt_succ hτ i).le
  have hb : gridNode τ ((i : ℕ) + 1) - gridNode τ i = τ := by
    simp only [gridNode]
    push_cast
    ring
  rw [hcongr (Set.indicator_univ _).symm _ _ ha ham]
  filter_upwards [h1, h2] with ω h3 h4
  rw [h3, Set.indicator_univ, largeJumpFeature,
    Poisson.compensatedProfile_congr_ae D.N hf.coeFn_toLp, h4.2, hb,
    integral_indicator measurableSet_Ioi]

/-- **The conditional second moments of the large-jump feature increments**:
`Eᵢ[Lⱼ Lₖ] = τ Γ(η)ⱼₖ`, with `Γ(η)ⱼₖ = ∫_{(η, ∞)} qⱼ qₖ dν_∞`. -/
theorem condExp_gridJump_largeJumpFeature_mul (η : ℝ) (i : Fin n) (j k : ℕ) :
    P[fun ω => gridJump D h𝒢₀ hind₀ hτ i (memLp_const (largeJumpFeature Λ η j))
        stronglyMeasurable_const ω * gridJump D h𝒢₀ hind₀ hτ i
          (memLp_const (largeJumpFeature Λ η k)) stronglyMeasurable_const ω |
        enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
      =ᵐ[P] fun _ => τ * ∫ e in Set.Ioi η, weightedFeature j e * weightedFeature k e ∂nuInf Λ := by
  refine (condExp_gridJump_mul_gridJump D h𝒢₀ hind₀ hτ i _ _ _ _).trans
    (Eventually.of_forall fun ω => ?_)
  simp only [integral_largeJumpFeature_mul]

end Cell

/-! ### Conditioning on an independent σ-algebra -/

section SupIndep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The intersections of a set of `𝒜` with a set of `ℬ` form a π-system. -/
theorem isPiSystem_image2_inter (𝒜 ℬ : MeasurableSpace Ω) :
    IsPiSystem (Set.image2 (· ∩ ·) {s | MeasurableSet[𝒜] s} {s | MeasurableSet[ℬ] s}) := by
  rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ -
  refine ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ ∩ B₂, hB₁.inter hB₂, ?_⟩
  ext ω
  simp only [Set.mem_inter_iff]
  tauto

/-- The intersections of a set of `𝒜` with a set of `ℬ` generate `𝒜 ⊔ ℬ`. -/
theorem sup_eq_generateFrom_image2_inter (𝒜 ℬ : MeasurableSpace Ω) :
    𝒜 ⊔ ℬ = MeasurableSpace.generateFrom
      (Set.image2 (· ∩ ·) {s | MeasurableSet[𝒜] s} {s | MeasurableSet[ℬ] s}) := by
  refine le_antisymm (sup_le (fun A hA => ?_) (fun B hB => ?_))
    (MeasurableSpace.generateFrom_le ?_)
  · exact MeasurableSpace.measurableSet_generateFrom
      ⟨A, hA, Set.univ, MeasurableSet.univ, Set.inter_univ A⟩
  · exact MeasurableSpace.measurableSet_generateFrom
      ⟨Set.univ, MeasurableSet.univ, B, hB, Set.univ_inter B⟩
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact (le_sup_left (a := 𝒜) (b := ℬ) A hA).inter (le_sup_right (a := 𝒜) (b := ℬ) B hB)

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Conditioning on an independent σ-algebra as well.** If `f` is integrable and measurable for
a σ-algebra `𝒜' ⊇ 𝒜` independent of `ℬ`, then `E[f | 𝒜 ⊔ ℬ] = E[f | 𝒜]`. -/
theorem condExp_sup_of_indep {𝒜 𝒜' ℬ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ 𝒜') (h𝒜' : 𝒜' ≤ mΩ)
    (hℬ : ℬ ≤ mΩ) (hind : Indep 𝒜' ℬ P) {f : Ω → ℝ} (hf : Integrable f P)
    (hfm : StronglyMeasurable[𝒜'] f) :
    P[f | 𝒜 ⊔ ℬ] =ᵐ[P] P[f | 𝒜] := by
  have hA : 𝒜 ≤ mΩ := h𝒜.trans h𝒜'
  have hm : 𝒜 ⊔ ℬ ≤ mΩ := sup_le hA hℬ
  have key : ∀ {g : Ω → ℝ}, Integrable g P → StronglyMeasurable[𝒜'] g → ∀ A B,
      MeasurableSet[𝒜] A → MeasurableSet[ℬ] B →
      ∫ ω in A ∩ B, g ω ∂P = P.real B * ∫ ω in A, g ω ∂P := by
    intro g hg hgm A B hAm hB
    rw [Set.inter_comm, ← setIntegral_indicator (hA A hAm),
      ← setIntegral_condExp hℬ (hg.indicator (hA A hAm)) hB,
      setIntegral_congr_ae (hℬ B hB) ((condExp_indep_eq h𝒜' hℬ
        (hgm.indicator (h𝒜 A hAm)) hind).mono fun ω h _ => h),
      setIntegral_const, integral_indicator (hA A hAm), smul_eq_mul]
  have h := LevyStochCalc.Probability.ae_eq_zero_of_forall_setIntegral_eq_zero_isPiSystem hm
    (sup_eq_generateFrom_image2_inter 𝒜 ℬ) (isPiSystem_image2_inter 𝒜 ℬ)
    (f := P[f | 𝒜 ⊔ ℬ] - P[f | 𝒜]) (integrable_condExp.sub integrable_condExp)
    (stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono le_sup_left)) ?_ ?_
  · filter_upwards [h] with ω hω
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hω
    exact hω
  · rw [integral_sub' integrable_condExp integrable_condExp, integral_condExp hm,
      integral_condExp hA, sub_self]
  · rintro _ ⟨A, hAm, B, hB, rfl⟩
    rw [integral_sub' integrable_condExp.integrableOn integrable_condExp.integrableOn,
      setIntegral_condExp hm hf ((le_sup_left (a := 𝒜) (b := ℬ) A hAm).inter
        (le_sup_right (a := 𝒜) (b := ℬ) B hB)),
      key hf hfm A B hAm hB, key integrable_condExp (stronglyMeasurable_condExp.mono h𝒜) A B hAm hB,
      setIntegral_condExp hA hf hAm, sub_self]

end SupIndep

/-- **Independence on a product.** For σ-algebras `𝒰`, `𝒱` of the second factor independent
under `ν`, the second-factor σ-algebra `𝒰` is independent under `μ ⊗ ν` of `𝒱` joined with the
whole first factor. -/
theorem indep_comap_snd_sup_comap_fst {Ω₁ S : Type*} {𝒰 𝒱 : MeasurableSpace S}
    [MeasurableSpace Ω₁] [mS : MeasurableSpace S] {μ : Measure Ω₁} {ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h𝒰 : 𝒰 ≤ mS) (h𝒱 : 𝒱 ≤ mS)
    (hind : Indep 𝒰 𝒱 ν) :
    Indep (𝒰.comap Prod.snd)
      (MeasurableSpace.comap (Prod.fst : Ω₁ × S → Ω₁) inferInstance ⊔ 𝒱.comap Prod.snd)
      (μ.prod ν) := by
  refine IndepSets.indep ((MeasurableSpace.comap_mono h𝒰).trans measurable_snd.comap_le)
    (sup_le measurable_fst.comap_le ((MeasurableSpace.comap_mono h𝒱).trans
      measurable_snd.comap_le))
    (@MeasurableSpace.isPiSystem_measurableSet _ (𝒰.comap Prod.snd))
    (isPiSystem_image2_inter _ _)
    (@MeasurableSpace.generateFrom_measurableSet _ (𝒰.comap Prod.snd)).symm
    (sup_eq_generateFrom_image2_inter _ _) ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨U, hU, rfl⟩ ⟨_, ⟨A, hA, rfl⟩, _, ⟨V, hV, rfl⟩, rfl⟩
  have e1 : Prod.snd ⁻¹' U ∩ (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' V) = A ×ˢ (U ∩ V) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  have e2 : (Prod.snd ⁻¹' U : Set (Ω₁ × S)) = Set.univ ×ˢ U := by
    ext ω
    simp
  have e3 : (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' V : Set (Ω₁ × S)) = A ×ˢ V := by
    ext ω
    simp
  beta_reduce
  rw [e1, e2, e3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
    (Indep_iff _ _ _).1 hind U V hU hV]
  ring

/-! ### A driver read off the first coordinate of a product -/

section Product

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {S : Type u}
  [MeasurableSpace S] {E : Type v} [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure S} [IsProbabilityMeasure Q] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)

local notation "D'" => D.comap (measurePreserving_fst (μ := P) (ν := Q))

include h𝒢₀ in
omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- A sub-σ-algebra of the first factor, read off the first coordinate, is a sub-σ-algebra of
the product. -/
theorem comap_fst_le_prod :
    𝒢₀.comap (Prod.fst : Ω × S → Ω) ≤ (inferInstance : MeasurableSpace (Ω × S)) :=
  (MeasurableSpace.comap_mono h𝒢₀).trans measurable_fst.comap_le

/-- The second coordinate is independent of the augmentation of the first. -/
theorem indep_comap_snd_aug_comap_fst :
    Indep (MeasurableSpace.comap (Prod.snd : Ω × S → S) inferInstance)
      (Probability.aug (MeasurableSpace.comap (Prod.fst : Ω × S → Ω) inferInstance)
        inferInstance (P.prod Q)) (P.prod Q) := by
  have hprod : Indep (MeasurableSpace.comap (Prod.fst : Ω × S → Ω) inferInstance)
      (MeasurableSpace.comap (Prod.snd : Ω × S → S) inferInstance) (P.prod Q) :=
    (IndepFun_iff_Indep _ _ _).1 (indepFun_prod (X := id) (Y := id) measurable_id measurable_id)
  exact (Probability.indep_aug (P.prod Q) hprod).symm

include h𝒢₀ in
/-- An initial σ-algebra of the first factor independent of the whole joint filtration of the
driver stays independent of it when both are read off the first coordinate. -/
theorem indep_comap_fst_iSup_filtration_comap (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) :
    Indep (𝒢₀.comap (Prod.fst : Ω × S → Ω)) (⨆ t, (D').filtration t) (P.prod Q) := by
  rw [LevyDriver.iSup_filtration_comap]
  exact Probability.indep_comap_of_measurePreserving measurePreserving_fst h𝒢₀
    (iSup_le fun t => D.filtration.le t) hind₀

/-- At a nonnegative time, the enlarged filtration of the driver read off the first coordinate,
with an initial σ-algebra of the first factor, lies in the augmentation of the first
coordinate. -/
theorem enlJoint_comap_fst_le {t : ℝ} (ht : 0 ≤ t) :
    enlJoint (𝒢₀.comap Prod.fst) (D') (comap_fst_le_prod h𝒢₀) t
      ≤ Probability.aug (MeasurableSpace.comap (Prod.fst : Ω × S → Ω) inferInstance)
        inferInstance (P.prod Q) := by
  refine (enlJoint_le_aug_succ (D') (comap_fst_le_prod h𝒢₀) ht).trans
    (Probability.aug_mono (sup_le ?_ (MeasurableSpace.comap_mono h𝒢₀)))
  rw [LevyDriver.filtration_comap]
  exact MeasurableSpace.comap_mono ((D.filtration).le _)

/-- A measurable variable almost surely equal to one measurable at a nonnegative time for the
enlarged filtration of the driver read off the first coordinate, with an initial σ-algebra of
the first factor, generates a σ-algebra inside the augmentation of the first coordinate. -/
theorem comap_le_aug_comap_fst {X Y : Ω × S → ℝ} (hX : Measurable X) {t : ℝ} (ht : 0 ≤ t)
    (hY : StronglyMeasurable[enlJoint (𝒢₀.comap Prod.fst) (D') (comap_fst_le_prod h𝒢₀) t] Y)
    (hXY : X =ᵐ[P.prod Q] Y) :
    MeasurableSpace.comap X inferInstance ≤ Probability.aug
      (MeasurableSpace.comap (Prod.fst : Ω × S → Ω) inferInstance) inferInstance (P.prod Q) :=
  (Poisson.comap_le_aug_of_ae_eq hX hY.measurable hXY).trans
    (Probability.aug_le_of_le_aug (enlJoint_comap_fst_le D h𝒢₀ ht))

/-- **The second coordinate is independent of a grid cell.** On the product space, with the
driver and an initial σ-algebra of the first factor read off the first coordinate, the second
coordinate is independent of the node σ-algebra `ℱ_{tᵢ}`, of the compensated integrals
`∫ aⱼ ΔÑᵢ` of deterministic mark profiles over the cell `(tᵢ, tᵢ₊₁]` and of the Brownian
increment `ΔWᵢᵏ`. -/
theorem indep_comap_snd_cell
    (hind₀ : Indep (𝒢₀.comap Prod.fst) (⨆ t, (D').filtration t) (P.prod Q)) {τ : ℝ}
    (hτ : 0 < τ) {n : ℕ} (i : Fin n) {J : ℕ} (a : Fin J → Lp ℝ 2 ν) (k : Fin d) :
    Indep (MeasurableSpace.comap (Prod.snd : Ω × S → S) inferInstance)
      (enlJoint (𝒢₀.comap Prod.fst) (D') (comap_fst_le_prod h𝒢₀) (gridNode τ i)
        ⊔ (⨆ j, MeasurableSpace.comap (gridJump (D') (comap_fst_le_prod h𝒢₀) hind₀ hτ i
            (memLp_const (a j)) stronglyMeasurable_const) inferInstance)
        ⊔ MeasurableSpace.comap (gridDW (D') τ i k) inferInstance) (P.prod Q) := by
  refine indep_of_indep_of_le_right (indep_comap_snd_aug_comap_fst (P := P) (Q := Q))
    (sup_le (sup_le (enlJoint_comap_fst_le D h𝒢₀ (gridNode_nonneg hτ.le i))
      (iSup_le fun j => ?_)) ?_)
  · obtain ⟨g, hg, hIg⟩ := (((levyL2GridDriversEnl (𝒢₀.comap Prod.fst) (D')
      (comap_fst_le_prod h𝒢₀) hind₀ hτ n).step i).restrict
        (jumpIntegrand d ν)).exists_stronglyMeasurable_ae_eq
          (toLpMeas _ (memLp_const (a j)) stronglyMeasurable_const)
    exact comap_le_aug_comap_fst D h𝒢₀ (Lp.stronglyMeasurable _).measurable
      (gridNode_nonneg hτ.le _) hg hIg
  · obtain ⟨g, hg, hIg⟩ := ((levyL2GridDriversEnl (𝒢₀.comap Prod.fst) (D')
      (comap_fst_le_prod h𝒢₀) hind₀ hτ n).step i).exists_stronglyMeasurable_ae_eq
        (toLpMeas _ (memLp_const (brownianUnit ν k)) stronglyMeasurable_const)
    exact comap_le_aug_comap_fst D h𝒢₀ (measurable_brownianCellIncrement k _ _)
      (gridNode_nonneg hτ.le _) hg
      ((gridDW_ae_eq_I (D') (comap_fst_le_prod h𝒢₀) hind₀ hτ i k).trans hIg)

end Product

end APosteriori
