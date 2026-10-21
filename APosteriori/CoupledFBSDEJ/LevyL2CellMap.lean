/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.L2IncrementExtension
import APosteriori.CoupledFBSDEJ.LevyGridDrivers
import LevyStochCalc.Driver.CellProfileStep
import LevyStochCalc.Poisson.CompensatedProfileLinear
import LevyStochCalc.Brownian.AugmentedFiltration

/-!
# The cell map of a Lévy driver with integrands in `ℝᵈ × L²(ν)`

Let `D` be a Lévy driver with a `d`-dimensional Brownian motion `W` and a Poisson random measure
of intensity `ν` on the marks, and let `(s, t]` be a cell with `0 ≤ s < t`. The integrands of the
cell are the pairs `(z, u)` of a Brownian coefficient `z ∈ ℝᵈ` and a mark profile `u ∈ L²(ν)`,
in the space `ℝᵈ × L²(ν)` with the `L²` product norm `‖(z, u)‖² = |z|² + ‖u‖²_ν`. The cell map

  `j (z, u) = ∑ⱼ zⱼ (Wʲ_t − Wʲ_s) + ∫_(s,t] ∫ u dÑ`

sends a deterministic integrand to a real random variable. It is linear up to null sets,
centred, measurable for the augmented joint filtration at `t`, independent of the augmented joint
filtration at `s`, and `𝔼[(j h)²] = (t − s) ‖h‖²`: the Brownian increments are independent
standard Gaussians of variance `t − s`, the compensated integral has second moment
`(t − s) ‖u‖²_ν`, and the Brownian increments are independent of the compensated integral, so
the cross term vanishes.

So `j` is an isonormal family from the augmented joint filtration at `s` to the one at `t`. On a
Brownian integrand `(z, 0)` it is `∑ⱼ zⱼ (Wʲ_t − Wʲ_s)`, and a square-integrable Brownian
integrand `(Z, 0)` is the sum over the coordinates of `Zⱼ (eⱼ, 0)`.

## Main definitions

* `LevyL2Integrand` — the integrand space `ℝᵈ × L²(ν)` with the `L²` product norm.
* `levyCellMap` — the cell map `j (z, u) = ∑ⱼ zⱼ ΔWʲ + ∫ u dÑ` on deterministic integrands.
* `levyCellIsonormal` — the cell map as an isonormal family.
* `brownianIntegrand` — the embedding `z ↦ (z, 0)` of the Brownian coefficients.
* `lpMeasCoord` — the `j`-th coordinate of a square-integrable `ℝᵈ`-valued integrand.

## Main statements

* `integral_sum_mul_sq` — `𝔼[(∑ᵢ aᵢ Xᵢ)²] = ∑ᵢ aᵢ² 𝔼[Xᵢ²]` for uncorrelated `Xᵢ`.
* `levyCellMap_add`, `levyCellMap_smul` — linearity up to null sets.
* `integral_levyCellMap_sq`, `norm_toLp_levyCellMap_sq` — `𝔼[(j h)²] = (t − s) ‖h‖²`.
* `integral_levyCellMap` — `j h` is centred.
* `measurable_levyCellMap_augFiltration` — `j h` is measurable for the augmented joint
  filtration at `t`.
* `indep_augFiltration_comap_levyCellMap` — `j h` is independent of the augmented joint
  filtration at `s`.
* `levyCellMap_brownianIntegrand` — on a Brownian integrand `(z, 0)` the cell map is
  `∑ⱼ zⱼ (Wʲ_t − Wʲ_s)`.
* `lpMeasCompL_brownianIntegrand_eq_sum` — a Brownian integrand `(Z, 0)` is `∑ⱼ Zⱼ • (eⱼ, 0)`.
-/

universe u v w

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory LevyStochCalc LevyStochCalc.Driver APosteriori.OneStep
open scoped NNReal ENNReal

/-- The integrands `(z, u)` of a Lévy cell: a Brownian coefficient `z ∈ ℝᵈ` and a mark profile
`u ∈ L²(ν)`, with the `L²` product norm `‖(z, u)‖² = |z|² + ‖u‖²`. -/
abbrev LevyL2Integrand {E : Type v} [MeasurableSpace E] (d : ℕ) (ν : Measure E) : Type v :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)

section Uncorrelated

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The second moment of a linear combination of pairwise uncorrelated square-integrable
variables: `𝔼[(∑ᵢ aᵢ Xᵢ)²] = ∑ᵢ aᵢ² 𝔼[Xᵢ²]`. -/
theorem integral_sum_mul_sq {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (hunc : ∀ i j, i ≠ j → ∫ ω, X i ω * X j ω ∂P = 0) (a : ι → ℝ) :
    ∫ ω, (∑ i, a i * X i ω) ^ 2 ∂P = ∑ i, a i ^ 2 * ∫ ω, X i ω ^ 2 ∂P := by
  classical
  have hint : ∀ i j, Integrable (fun ω => X i ω * X j ω) P := fun i j =>
    (hX i).integrable_mul (hX j)
  calc ∫ ω, (∑ i, a i * X i ω) ^ 2 ∂P
      = ∫ ω, ∑ i, ∑ j, a i * a j * (X i ω * X j ω) ∂P := by
        congr 1
        funext ω
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, a i * a j * ∫ ω, X i ω * X j ω ∂P := by
        rw [integral_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ = ∑ i, a i ^ 2 * ∫ ω, X i ω ^ 2 ∂P := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [hunc i j (Ne.symm hji), mul_zero])
          (by simp)]
        simp only [sq]

end Uncorrelated

/-! ### Brownian integrands -/

section BrownianIntegrands

variable {E : Type v} [MeasurableSpace E] {ν : Measure E} {d : ℕ}

/-- The embedding `z ↦ (z, 0)` of the Brownian coefficients into the integrands. -/
noncomputable def brownianIntegrand (d : ℕ) (ν : Measure E) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] LevyL2Integrand d ν where
  toFun z := WithLp.toLp 2 (z, 0)
  map_add' z z' := by
    change WithLp.toLp 2 (z + z', (0 : Lp ℝ 2 ν)) = WithLp.toLp 2 ((z, 0) + (z', 0))
    rw [Prod.mk_add_mk, add_zero]
  map_smul' c z := by
    change WithLp.toLp 2 (c • z, (0 : Lp ℝ 2 ν)) = WithLp.toLp 2 (c • (z, 0))
    rw [Prod.smul_mk, smul_zero]
  norm_map' z := WithLp.norm_toLp_fst 2 (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν) z

@[simp]
theorem brownianIntegrand_apply (z : EuclideanSpace ℝ (Fin d)) :
    brownianIntegrand d ν z = WithLp.toLp 2 (z, 0) := rfl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {m : MeasurableSpace Ω}

/-- The `j`-th coordinate of a square-integrable `m`-measurable Brownian coefficient. -/
noncomputable def lpMeasCoord (j : Fin d)
    (Z : @lpMeas Ω (EuclideanSpace ℝ (Fin d)) ℝ _ _ _ m mΩ 2 P) : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 P :=
  ⟨(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLp
      (Z : Lp (EuclideanSpace ℝ (Fin d)) 2 P),
    mem_lpMeas_compLp (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) Z⟩

theorem coeFn_lpMeasCoord (j : Fin d) (Z : @lpMeas Ω (EuclideanSpace ℝ (Fin d)) ℝ _ _ _ m mΩ 2 P) :
    ((lpMeasCoord j Z : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      fun ω => ((Z : Lp (EuclideanSpace ℝ (Fin d)) 2 P) : Ω → EuclideanSpace ℝ (Fin d)) ω j :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).coeFn_compLp'
    (Z : Lp (EuclideanSpace ℝ (Fin d)) 2 P)

/-- A Brownian integrand `(Z, 0)` is the sum over the coordinates of `Zⱼ • (eⱼ, 0)`. -/
theorem lpMeasCompL_brownianIntegrand_eq_sum
    (Z : @lpMeas Ω (EuclideanSpace ℝ (Fin d)) ℝ _ _ _ m mΩ 2 P) :
    lpMeasCompL P m (brownianIntegrand d ν) Z
      = ∑ j, lpMeasSmulConst P m (brownianIntegrand d ν (EuclideanSpace.single j 1))
          (lpMeasCoord j Z) := by
  refine Subtype.ext (Lp.ext ?_)
  rw [Submodule.coe_sum]
  filter_upwards [coeFn_lpMeasCompL (brownianIntegrand d ν) Z,
    Lp.coeFn_fun_finsetSum Finset.univ fun j => (lpMeasSmulConst P m
      (brownianIntegrand d ν (EuclideanSpace.single j 1)) (lpMeasCoord j Z)
        : Lp (LevyL2Integrand d ν) 2 P),
    ae_all_iff.2 fun j => coeFn_lpMeasSmulConst
      (brownianIntegrand d ν (EuclideanSpace.single j 1)) (lpMeasCoord j Z),
    ae_all_iff.2 fun j => coeFn_lpMeasCoord j Z] with ω h1 h2 h3 h4
  rw [h1, h2]
  simp only [h3, h4]
  rw [Finset.sum_congr rfl fun j _ => (map_smul (brownianIntegrand d ν) _ _).symm, ← map_sum]
  congr 1
  ext k
  simp [Pi.single_apply]

end BrownianIntegrands

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}

omit [IsProbabilityMeasure P] in
/-- At a nonnegative time the augmented filtration is the augmentation of the filtration. -/
theorem augFiltration_eq_aug (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) {s : ℝ} (hs : 0 ≤ s) :
    Brownian.augFiltration ℱ P s = Probability.aug (ℱ s) ‹MeasurableSpace Ω› P := by
  change Probability.aug (ℱ (max s 0)) _ P = _
  rw [max_eq_left hs]

/-! ### The cell map on deterministic integrands -/

section CellMap

variable (D : LevyDriver.{u, v, w} P d ν)

/-- The cell map of a Lévy driver over `(s, t]` on deterministic integrands:
`j (z, u) = ∑ⱼ zⱼ (Wʲ_t − Wʲ_s) + ∫_(s,t] ∫ u dÑ`, the jump term being the representative, for
the joint filtration at `t`, of the compensated integral of the mark profile `u`. -/
noncomputable def levyCellMap (s t : ℝ) (h : LevyL2Integrand d ν) (ω : Ω) : ℝ :=
  ∑ j, h.fst j * ((D.W.W j).W t ω - (D.W.W j).W s ω)
    + Poisson.compensatedProfileRepr (D.filtration t) D.N (h.snd : E → ℝ) s t ω

variable {D}

/-- A Brownian increment `Wʲ_t − Wʲ_s` is measurable. -/
theorem measurable_brownianCellIncrement (j : Fin d) (s t : ℝ) :
    Measurable fun ω => (D.W.W j).W t ω - (D.W.W j).W s ω :=
  ((D.W.W j).measurable_eval t).sub ((D.W.W j).measurable_eval s)

/-- A Brownian increment over a cell is square-integrable. -/
theorem memLp_brownianCellIncrement (j : Fin d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    MemLp (fun ω => (D.W.W j).W t ω - (D.W.W j).W s ω) 2 P :=
  memLp_two_of_map_gaussianReal (measurable_brownianCellIncrement j s t)
    ((D.W.W j).increment_gaussian hs hst)

/-- A Brownian increment over a cell is centred. -/
theorem integral_brownianCellIncrement (j : Fin d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∫ ω, ((D.W.W j).W t ω - (D.W.W j).W s ω) ∂P = 0 :=
  integral_gaussianStep_eq_zero (measurable_brownianCellIncrement j s t)
    ((D.W.W j).increment_gaussian hs hst)

/-- A Brownian increment over `(s, t]` has second moment `t − s`. -/
theorem integral_brownianCellIncrement_sq (j : Fin d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∫ ω, ((D.W.W j).W t ω - (D.W.W j).W s ω) ^ 2 ∂P = t - s :=
  integral_gaussianStep_sq (measurable_brownianCellIncrement j s t)
    ((D.W.W j).increment_gaussian hs hst)

/-- Distinct Brownian increments over a cell are uncorrelated. -/
theorem integral_brownianCellIncrement_mul (j k : Fin d) (hjk : j ≠ k) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) :
    ∫ ω, ((D.W.W j).W t ω - (D.W.W j).W s ω) * ((D.W.W k).W t ω - (D.W.W k).W s ω) ∂P = 0 := by
  refine integral_mul_eq_zero_of_indepFun ?_
    (memLp_brownianCellIncrement j hs hst).aestronglyMeasurable
    (memLp_brownianCellIncrement k hs hst).aestronglyMeasurable
    (integral_brownianCellIncrement j hs hst)
  refine indepFun_of_comap_le (Brownian.indep_iSup_sigmaBrownian_ne D.W k) ?_ ?_
  · exact le_iSup₂_of_le j hjk (Brownian.comap_increment_le_sigmaBrownian (D.W.W j) s t)
  · exact Brownian.comap_increment_le_sigmaBrownian (D.W.W k) s t

/-- The Brownian part `∑ⱼ zⱼ (Wʲ_t − Wʲ_s)` is measurable for the σ-algebra of the Brownian
motion. -/
theorem measurable_brownianCellSum (z : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    Measurable[⨆ i, Brownian.sigmaBrownian (D.W.W i)]
      fun ω => ∑ j, z j * ((D.W.W j).W t ω - (D.W.W j).W s ω) :=
  Finset.measurable_sum _ fun j _ => measurable_const.mul
    (Measurable.of_comap_le ((Brownian.comap_increment_le_sigmaBrownian (D.W.W j) s t).trans
      (le_iSup (fun i => Brownian.sigmaBrownian (D.W.W i)) j)))

variable (D)

/-- The cell map of a deterministic integrand is square-integrable. -/
theorem memLp_levyCellMap {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (h : LevyL2Integrand d ν) :
    MemLp (levyCellMap D s t h) 2 P :=
  (memLp_finsetSum Finset.univ fun j _ => (memLp_brownianCellIncrement j hs hst).const_mul
    (h.fst j)).add (Poisson.memLp_compensatedProfileRepr (D.filtration t) D.N _ s t)

/-- The compensated integral over a cell is additive in the profile `u ∈ L²(ν)` up to null
sets. -/
theorem compensatedProfileRepr_coe_add {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (u u' : Lp ℝ 2 ν) :
    Poisson.compensatedProfileRepr (D.filtration t) D.N (⇑(u + u')) s t
      =ᵐ[P] Poisson.compensatedProfileRepr (D.filtration t) D.N (⇑u) s t
        + Poisson.compensatedProfileRepr (D.filtration t) D.N (⇑u') s t := by
  filter_upwards [Poisson.compensatedProfileRepr_ae_eq (D.filtration t) D.N (⇑(u + u')) s t,
    Poisson.compensatedProfileRepr_ae_eq (D.filtration t) D.N (⇑u) s t,
    Poisson.compensatedProfileRepr_ae_eq (D.filtration t) D.N (⇑u') s t,
    Poisson.compensatedProfile_ae_eq_of_ae_eq D.N (Lp.coeFn_add u u') s t,
    Poisson.compensatedProfile_add D.N (Lp.memLp u) (Lp.memLp u') hs hst] with ω h1 h2 h3 h4 h5
  rw [Pi.add_apply, h1, h2, h3, h4, h5, Pi.add_apply]

/-- The compensated integral over a cell is homogeneous in the profile `u ∈ L²(ν)` up to null
sets. -/
theorem compensatedProfileRepr_coe_smul {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (c : ℝ)
    (u : Lp ℝ 2 ν) :
    Poisson.compensatedProfileRepr (D.filtration t) D.N (⇑(c • u)) s t
      =ᵐ[P] c • Poisson.compensatedProfileRepr (D.filtration t) D.N (⇑u) s t := by
  filter_upwards [Poisson.compensatedProfileRepr_ae_eq (D.filtration t) D.N (⇑(c • u)) s t,
    Poisson.compensatedProfileRepr_ae_eq (D.filtration t) D.N (⇑u) s t,
    Poisson.compensatedProfile_ae_eq_of_ae_eq D.N (Lp.coeFn_smul c u) s t,
    Poisson.compensatedProfile_smul D.N c (Lp.memLp u) hs hst] with ω h1 h2 h4 h5
  rw [Pi.smul_apply, h1, h2, h4, h5, Pi.smul_apply]

/-- The compensated integral over a cell of the zero profile vanishes up to null sets. -/
theorem compensatedProfileRepr_coe_zero {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Poisson.compensatedProfileRepr (D.filtration t) D.N (⇑(0 : Lp ℝ 2 ν)) s t =ᵐ[P] 0 := by
  filter_upwards [compensatedProfileRepr_coe_smul D hs hst 0 (0 : Lp ℝ 2 ν)] with ω h
  rw [zero_smul] at h
  rw [h, Pi.smul_apply, zero_smul, Pi.zero_apply]

/-- The cell map is additive up to null sets. -/
theorem levyCellMap_add {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (h h' : LevyL2Integrand d ν) :
    levyCellMap D s t (h + h') =ᵐ[P] levyCellMap D s t h + levyCellMap D s t h' := by
  filter_upwards [compensatedProfileRepr_coe_add D hs hst h.snd h'.snd] with ω hω
  simp only [levyCellMap, Pi.add_apply, WithLp.add_fst, WithLp.add_snd, PiLp.add_apply]
  rw [hω, Pi.add_apply, Finset.sum_congr rfl fun j _ => add_mul _ _ _, Finset.sum_add_distrib]
  ring

/-- The cell map is homogeneous up to null sets. -/
theorem levyCellMap_smul {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (c : ℝ)
    (h : LevyL2Integrand d ν) : levyCellMap D s t (c • h) =ᵐ[P] c • levyCellMap D s t h := by
  filter_upwards [compensatedProfileRepr_coe_smul D hs hst c h.snd] with ω hω
  simp only [levyCellMap, Pi.smul_apply, WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply,
    smul_eq_mul]
  rw [hω, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The cell map is a.e. the Brownian part plus the compensated integral of the profile. -/
theorem levyCellMap_ae_eq (s t : ℝ) (h : LevyL2Integrand d ν) :
    levyCellMap D s t h =ᵐ[P] fun ω => ∑ j, h.fst j * ((D.W.W j).W t ω - (D.W.W j).W s ω)
      + Poisson.compensatedProfile D.N (h.snd : E → ℝ) s t ω := by
  filter_upwards [Poisson.compensatedProfileRepr_ae_eq (D.filtration t) D.N (⇑h.snd) s t]
    with ω hω
  rw [levyCellMap, hω]

/-- The cell map is centred. -/
theorem integral_levyCellMap {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (h : LevyL2Integrand d ν) :
    ∫ ω, levyCellMap D s t h ω ∂P = 0 := by
  rw [integral_congr_ae (levyCellMap_ae_eq D s t h),
    integral_add (integrable_finsetSum _ fun j _ =>
      ((memLp_brownianCellIncrement j hs hst).integrable one_le_two).const_mul _)
      ((Poisson.memLp_compensatedProfile D.N _ s t).integrable one_le_two),
    integral_finsetSum _ fun j _ =>
      ((memLp_brownianCellIncrement j hs hst).integrable one_le_two).const_mul _,
    Poisson.integral_compensatedProfile D.N (Lp.memLp h.snd) hs hst.le]
  simp only [integral_const_mul, integral_brownianCellIncrement _ hs hst, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- The second moment of the cell map: `𝔼[(j h)²] = (t − s) ‖h‖²`. -/
theorem integral_levyCellMap_sq {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (h : LevyL2Integrand d ν) :
    ∫ ω, levyCellMap D s t h ω ^ 2 ∂P = (t - s) * ‖h‖ ^ 2 := by
  set B : Ω → ℝ := fun ω => ∑ j, h.fst j * ((D.W.W j).W t ω - (D.W.W j).W s ω) with hB
  set J : Ω → ℝ := Poisson.compensatedProfile D.N (h.snd : E → ℝ) s t with hJ
  have hBL : MemLp B 2 P := memLp_finsetSum Finset.univ fun j _ =>
    (memLp_brownianCellIncrement j hs hst).const_mul (h.fst j)
  have hJL : MemLp J 2 P := Poisson.memLp_compensatedProfile D.N _ s t
  have hB2 : ∫ ω, B ω ^ 2 ∂P = (t - s) * ‖h.fst‖ ^ 2 := by
    rw [hB, integral_sum_mul_sq (fun j => memLp_brownianCellIncrement j hs hst)
      (fun j k hjk => integral_brownianCellIncrement_mul j k hjk hs hst),
      EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [integral_brownianCellIncrement_sq j hs hst, mul_comm]
  have hJ2 : ∫ ω, J ω ^ 2 ∂P = (t - s) * ‖h.snd‖ ^ 2 := by
    rw [hJ, Poisson.integral_compensatedProfile_sq D.N (Lp.memLp h.snd) hs hst.le]
    congr 1
    rw [← norm_toLp_sq (Lp.memLp h.snd), Lp.toLp_coeFn]
  have hBJ : ∫ ω, B ω * J ω ∂P = 0 := by
    refine integral_mul_eq_zero_of_indepFun ?_ hBL.aestronglyMeasurable hJL.aestronglyMeasurable
      ?_
    · exact indepFun_of_comap_le
        (D.indep_sigmaBrownian_comap_compensatedProfile (Lp.memLp h.snd) hs hst.le)
        (measurable_brownianCellSum h.fst s t).comap_le le_rfl
    · rw [hB, integral_finsetSum _ fun j _ =>
        ((memLp_brownianCellIncrement j hs hst).integrable one_le_two).const_mul _]
      simp only [integral_const_mul, integral_brownianCellIncrement _ hs hst, mul_zero,
        Finset.sum_const_zero]
  have hae : (fun ω => levyCellMap D s t h ω ^ 2)
      =ᵐ[P] fun ω => B ω ^ 2 + 2 * (B ω * J ω) + J ω ^ 2 := by
    filter_upwards [levyCellMap_ae_eq D s t h] with ω hω
    rw [hω]
    ring
  have i1 : Integrable (fun ω => B ω ^ 2) P := hBL.integrable_sq
  have i2 : Integrable (fun ω => 2 * (B ω * J ω)) P := (hBL.integrable_mul hJL).const_mul 2
  have i3 : Integrable (fun ω => J ω ^ 2) P := hJL.integrable_sq
  rw [integral_congr_ae hae,
    integral_add (f := fun ω => B ω ^ 2 + 2 * (B ω * J ω)) (i1.add i2) i3,
    integral_add i1 i2, integral_const_mul, hB2, hJ2, hBJ, WithLp.prod_norm_sq_eq_of_L2]
  ring

/-- The norm identity `‖j h‖²_{L²(P)} = (t − s) ‖h‖²`. -/
theorem norm_toLp_levyCellMap_sq {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (h : LevyL2Integrand d ν) :
    ‖(memLp_levyCellMap D hs hst h).toLp (levyCellMap D s t h)‖ ^ 2 = (t - s) * ‖h‖ ^ 2 := by
  rw [norm_toLp_sq, integral_levyCellMap_sq D hs hst]

/-- The cell map is measurable for the joint filtration at the end of the cell. -/
theorem measurable_levyCellMap {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (h : LevyL2Integrand d ν) :
    Measurable[D.filtration t] (levyCellMap D s t h) := by
  refine Finset.measurable_sum _ (fun j _ => measurable_const.mul ?_) |>.add ?_
  · exact (((D.isBrownianFiltration j).measurable t).sub
      (((D.isBrownianFiltration j).measurable s).mono (D.filtration.mono hst) le_rfl))
  · have h1 := measurable_levyCellProfileStep_filtration D hs hst
      (ζ := fun _ : Fin 1 => (h.snd : E → ℝ)) fun _ => Lp.memLp h.snd
    have h2 := (measurable_pi_apply (Fin.natAdd d (0 : Fin 1))).comp h1
    simpa only [Function.comp_def, levyCellProfileStep_natAdd] using h2

/-- The cell map is measurable for the augmented joint filtration at the end of the cell. -/
theorem measurable_levyCellMap_augFiltration {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : LevyL2Integrand d ν) :
    Measurable[Brownian.augFiltration D.filtration P t] (levyCellMap D s t h) :=
  (measurable_levyCellMap D hs hst h).mono (Brownian.le_augFiltration D.filtration P t) le_rfl

/-- The cell map is independent of the joint filtration at the start of the cell. -/
theorem indep_comap_levyCellMap {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (h : LevyL2Integrand d ν) :
    Indep (MeasurableSpace.comap (levyCellMap D s t h) inferInstance) (D.filtration s) P := by
  set V := levyCellProfileStep D s t (fun _ : Fin 1 => (h.snd : E → ℝ))
  have hF : Measurable fun v : Fin (d + 1) → ℝ =>
      ∑ j, h.fst j * v (Fin.castAdd 1 j) + v (Fin.natAdd d 0) := by
    fun_prop
  have e : levyCellMap D s t h
      = (fun v : Fin (d + 1) → ℝ => ∑ j, h.fst j * v (Fin.castAdd 1 j) + v (Fin.natAdd d 0))
        ∘ V := by
    funext ω
    simp only [Function.comp_apply, V, levyCellProfileStep_castAdd, levyCellProfileStep_natAdd,
      levyCellMap]
  refine indep_of_indep_of_le_left (m₁ := MeasurableSpace.comap V inferInstance)
    (indep_comap_levyCellProfileStep D hs hst (ζ := fun _ : Fin 1 => (h.snd : E → ℝ))
      fun _ => Lp.memLp h.snd) ?_
  rw [e]
  exact (hF.comp (comap_measurable V)).comap_le

/-- The cell map is independent of the augmented joint filtration at the start of the cell. -/
theorem indep_augFiltration_comap_levyCellMap {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (h : LevyL2Integrand d ν) :
    Indep (Brownian.augFiltration D.filtration P s)
      (MeasurableSpace.comap (levyCellMap D s t h) inferInstance) P := by
  rw [augFiltration_eq_aug D.filtration hs]
  exact Probability.indep_aug P (indep_comap_levyCellMap D hs hst h).symm

/-- The cell map of `(z, 0)` is `∑ⱼ zⱼ (Wʲ_t − Wʲ_s)` up to a null set. -/
theorem levyCellMap_brownianIntegrand {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (z : EuclideanSpace ℝ (Fin d)) :
    levyCellMap D s t (brownianIntegrand d ν z)
      =ᵐ[P] fun ω => ∑ j, z j * ((D.W.W j).W t ω - (D.W.W j).W s ω) := by
  filter_upwards [compensatedProfileRepr_coe_zero D hs hst] with ω hω
  simp only [levyCellMap, brownianIntegrand_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  rw [hω, Pi.zero_apply, add_zero]

end CellMap

/-! ### The increment step of the cell -/

section Step

variable (D : LevyDriver.{u, v, w} P d ν) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)

/-- The cell map of a Lévy driver over `(s, t]` as an isonormal family from the augmented joint
filtration at `s` to the one at `t`, with step size `t − s`. -/
noncomputable def levyCellIsonormal :
    IsonormalFamily P (LevyL2Integrand d ν) (Brownian.augFiltration D.filtration P s)
      (Brownian.augFiltration D.filtration P t) (t - s) where
  j := levyCellMap D s t
  memLp := memLp_levyCellMap D hs hst
  add_ae := levyCellMap_add D hs hst.le
  smul_ae c := levyCellMap_smul D hs hst.le c
  norm_sq := norm_toLp_levyCellMap_sq D hs hst
  integral_eq_zero := integral_levyCellMap D hs hst
  aestronglyMeasurable h :=
    (measurable_levyCellMap_augFiltration D hs hst.le h).stronglyMeasurable.aestronglyMeasurable
  indep := indep_augFiltration_comap_levyCellMap D hs hst

@[simp]
theorem levyCellIsonormal_j : (levyCellIsonormal D hs hst).j = levyCellMap D s t := rfl

end Step

end APosteriori.CoupledFBSDEJ
