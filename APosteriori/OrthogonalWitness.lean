/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Lemma34
import APosteriori.EnlCellIndep
import APosteriori.CoupledFBSDEJ.LevyL2BrownianTemplates

/-!
# A nonzero admissible increment

The orthogonal part `ΔM` of the one-step Kunita–Watanabe decomposition need not vanish, even on
the Brownian–Poisson basis with its enlarged filtration: for `d ≥ 1`, a Brownian coordinate `j`
and `τ > 0`,

`Ψᵢ = (ΔWᵢʲ)² − τ`

is a nonzero admissible increment over the grid cell `(tᵢ, tᵢ₊₁]`. It is centred given `ℱ_{tᵢ}`,
since `Eᵢ[(ΔWᵢʲ)²] = τ`. Its product with the cell map `j h = ∑ₖ zₖ ΔWᵢᵏ + ∫ u dÑᵢ` of a
deterministic integrand `h = (z, u)` is independent of `ℱ_{tᵢ}`, as an almost sure limit of
functions of the Brownian increments and of the counts of the Poisson random measure after `tᵢ`,
and it is centred, `𝔼[j h Ψᵢ] = 0`; so `Ψᵢ` is orthogonal to `1_B · Iᵢ h` for every `B ∈ ℱ_{tᵢ}`,
hence to every increment `Iᵢ U`. Its energy is `𝔼[Ψᵢ²] = 2τ²`. The orthogonal slot is generated
by the time discretisation itself: `Ψᵢ` is a function of the Brownian increment of a single cell.
The cumulative sums `Mₖ = ∑_{i < k} Ψᵢ` form an admissible orthogonal martingale with nonzero
increments.

## Main definitions

* `gridBrownianSq` — the increment `Ψᵢ = (ΔWᵢʲ)² − τ`.
* `gridBrownianSqMart` — the admissible martingale `Mₖ = ∑_{i < k} Ψᵢ`.

## Main statements

* `indep_comap_levyCellMap_mul_of`, `indep_enlJoint_comap_levyCellMap_mul` — the product of a
  cell map with a function of the Brownian increments of the cell is independent of the past.
* `isAdmissibleIncr_gridBrownianSq` — `Ψᵢ` is admissible.
* `integral_gridBrownianSq_sq`, `not_ae_eq_zero_gridBrownianSq` — `𝔼[Ψᵢ²] = 2τ²`, so `Ψᵢ ≠ 0`.
* `isAdmissible_gridBrownianSqMart` — `M` is admissible, with the nonzero increments `Ψᵢ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace APosteriori
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ APosteriori.OneStep
  MVFBSDEJ.WellPosedness.Enlarged

universe u v w

variable {Ω : Type u} {𝒢 𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [SigmaFinite ν] {d : ℕ} (D : LevyDriver.{u, v, w} P d ν)

/-! ### Independence of the product with a Brownian function -/

/-- **A σ-algebra independent of the step tuples over a cell is independent of the product of a
cell map with a function of the Brownian increments of the cell.** If every step tuple over
`(s, t]`, with its regions after `s`, is independent of `𝒢`, and `Ψ` is measurable for the
σ-algebra of the Brownian increments over `(s, t]`, then `j h · Ψ` is independent of `𝒢` for the
cell map `j h = ∑ⱼ zⱼ (Wʲ_t − Wʲ_s) + ∫_(s,t] ∫ u dÑ` of every deterministic integrand. -/
theorem indep_comap_levyCellMap_mul_of (h𝒢 : 𝒢 ≤ mΩ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t)
    (hind : ∀ {m : ℕ} (C : Fin m → Set (ℝ × E)), (∀ k, MeasurableSet (C k)) →
      (∀ k, C k ⊆ Set.Ioi s ×ˢ Set.univ) → Indep (D.stepSigma C s t) 𝒢 P)
    (h : LevyL2Integrand d ν) {Ψ : Ω → ℝ} (hΨ : Measurable[⨆ j, D.incrementSigma j s t] Ψ) :
    Indep 𝒢 (MeasurableSpace.comap (fun ω => levyCellMap D s t h ω * Ψ ω) inferInstance) P := by
  obtain ⟨G, hG⟩ := Poisson.exists_simpleProfile_tendsto_L2_of_memLp (Lp.memLp h.snd)
  have htim : TendstoInMeasure P (fun n => (G n).stepIntegral D.N s t) atTop
      (Poisson.compensatedProfile D.N (h.snd : E → ℝ) s t) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (fun n => ((G n).memLp_stepIntegral D.N hs t).aestronglyMeasurable)
      (Poisson.memLp_compensatedProfile D.N _ s t).aestronglyMeasurable
      (Poisson.tendsto_stepIntegral_compensatedProfile D.N (Lp.memLp h.snd) hs hst.le G hG)
  obtain ⟨ns, -, hae⟩ := htim.exists_seq_tendsto_ae
  set B : Ω → ℝ := fun ω => ∑ j, h.fst j * ((D.W.W j).W t ω - (D.W.W j).W s ω) with hB
  set X : ℕ → Ω → ℝ := fun i ω => (B ω + (G (ns i)).stepIntegral D.N s t ω) * Ψ ω with hX
  have hBm : Measurable[⨆ j, D.incrementSigma j s t] B :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul
      (Measurable.of_comap_le (le_iSup (fun j => D.incrementSigma j s t) j))
  have hXm : ∀ i, Measurable[D.stepSigma (fun k => Set.Ioc s t ×ˢ (G (ns i)).B k) s t]
      (X i) := fun i =>
    ((hBm.mono le_sup_left le_rfl).add
      ((Measurable.of_comap_le (D.comap_stepIntegral_le (G (ns i)) s t)).mono le_sup_right
        le_rfl)).mul (hΨ.mono le_sup_left le_rfl)
  have hinc_le : (⨆ j, D.incrementSigma j s t) ≤ mΩ := iSup_le fun j =>
    (Brownian.comap_increment_le_sigmaBrownian _ s t).trans (Brownian.sigmaBrownian_le _)
  have hstep_le : ∀ i, D.stepSigma (fun k => Set.Ioc s t ×ˢ (G (ns i)).B k) s t ≤ mΩ := by
    intro i
    refine sup_le hinc_le (iSup_le fun k => ?_)
    exact (D.regionSigma_le (measurableSet_Ioc.prod ((G (ns i)).B_measurable k))).trans
      (sigmaPoisson_le _)
  have hXm' : ∀ i, Measurable (X i) := fun i => (hXm i).mono (hstep_le i) le_rfl
  have hindX : ∀ i, Indep 𝒢 (MeasurableSpace.comap (X i) inferInstance) P := fun i =>
    indep_of_indep_of_le_right
      (hind (fun k => Set.Ioc s t ×ˢ (G (ns i)).B k)
        (fun k => measurableSet_Ioc.prod ((G (ns i)).B_measurable k))
        (fun _ => Set.prod_mono Set.Ioc_subset_Ioi_self (Set.subset_univ _))).symm
      (hXm i).comap_le
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun i => X i ω) atTop
      (𝓝 (levyCellMap D s t h ω * Ψ ω)) := by
    filter_upwards [hae, levyCellMap_ae_eq D s t h] with ω hω hj
    rw [hj]
    exact (tendsto_const_nhds.add hω).mul_const _
  exact Probability.indep_comap_of_tendsto_ae h𝒢 hXm'
    (((measurable_levyCellMap D hs hst.le h).mono (D.filtration.le t) le_rfl).mul
      (hΨ.mono hinc_le le_rfl)) hindX hlim

variable {D} (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)

include hind₀ in
/-- **The product of a cell map with a function of the Brownian increments of the cell is
independent of the enlarged filtration at the start of the cell.** -/
theorem indep_enlJoint_comap_levyCellMap_mul {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (h : LevyL2Integrand d ν) {Ψ : Ω → ℝ} (hΨ : Measurable[⨆ j, D.incrementSigma j s t] Ψ) :
    Indep (enlJoint 𝒢₀ D h𝒢₀ s)
      (MeasurableSpace.comap (fun ω => levyCellMap D s t h ω * Ψ ω) inferInstance) P := by
  rw [enlJoint_eq_aug D h𝒢₀ hs]
  exact Probability.indep_aug P (indep_comap_levyCellMap_mul_of D
    ((initJoint 𝒢₀ D h𝒢₀).rightCont.le s) hs hst
    (fun C hCm hCs => indep_stepSigma_initJoint_rightCont D h𝒢₀ hind₀ C hCm hs hst hCs) h hΨ)

/-! ### The increment `(ΔWᵢʲ)² − τ` -/

variable (D) in
/-- The increment `Ψᵢ = (ΔWᵢʲ)² − τ` over the grid cell `(tᵢ, tᵢ₊₁]`. -/
noncomputable def gridBrownianSq (τ : ℝ) (i : ℕ) (j : Fin d) (ω : Ω) : ℝ :=
  gridDW D τ i j ω * gridDW D τ i j ω - τ

variable {τ : ℝ} (hτ : 0 < τ) {n : ℕ}

local notation "𝔇" => levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ n

/-- The increment `Ψᵢ` is the Brownian element of degree two of the cell. -/
theorem gridBrownianSq_eq_levyCellBrownian (i : ℕ) (j : Fin d) :
    gridBrownianSq D τ i j = levyCellBrownian D (gridNode τ i) (gridNode τ (i + 1)) j j := by
  funext ω
  simp [gridBrownianSq, gridDW, levyCellBrownian, gridNode_succ_sub]

/-- `Ψᵢ` is measurable for the σ-algebra of the Brownian increments of the cell. -/
theorem measurable_gridBrownianSq (i : ℕ) (j : Fin d) :
    Measurable[⨆ k, D.incrementSigma k (gridNode τ i) (gridNode τ (i + 1))]
      (gridBrownianSq D τ i j) := by
  have hW : Measurable[⨆ k, D.incrementSigma k (gridNode τ i) (gridNode τ (i + 1))]
      (gridDW D τ i j) := Measurable.of_comap_le
    (le_iSup (fun k => D.incrementSigma k (gridNode τ i) (gridNode τ (i + 1))) j)
  exact (hW.mul hW).sub measurable_const

include hτ in
/-- `Ψᵢ` is square-integrable. -/
theorem memLp_gridBrownianSq (i : ℕ) (j : Fin d) : MemLp (gridBrownianSq D τ i j) 2 P := by
  rw [gridBrownianSq_eq_levyCellBrownian]
  exact memLp_levyCellBrownian D j j (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i).le

include hτ in
/-- `Ψᵢ` is measurable at `tᵢ₊₁`. -/
theorem stronglyMeasurable_gridBrownianSq (i : Fin n) (j : Fin d) :
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ (i + 1))] (gridBrownianSq D τ i j) := by
  have hW : Measurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ (i + 1))] (gridDW D τ i j) :=
    (((D.isBrownianFiltration j).measurable _).sub
      (((D.isBrownianFiltration j).measurable _).mono
        (D.filtration.mono (gridNode_lt_succ hτ i).le) le_rfl)).mono
      (filtration_le_enlJoint D h𝒢₀ _) le_rfl
  exact ((hW.mul hW).sub measurable_const).stronglyMeasurable

include hτ in
/-- **`𝔼[Ψᵢ²] = 2τ²`.** -/
theorem integral_gridBrownianSq_sq (i : ℕ) (j : Fin d) :
    ∫ ω, gridBrownianSq D τ i j ω ^ 2 ∂P = 2 * τ ^ 2 := by
  rw [gridBrownianSq_eq_levyCellBrownian]
  simp_rw [sq]
  rw [integral_levyCellBrownian_mul D j j j j (gridNode_nonneg hτ.le i)
    (gridNode_lt_succ hτ i).le, gridNode_succ_sub]
  simp
  ring

include hτ in
/-- **`Ψᵢ` is nonzero.** -/
theorem not_ae_eq_zero_gridBrownianSq (i : ℕ) (j : Fin d) :
    ¬ gridBrownianSq D τ i j =ᵐ[P] 0 := by
  intro h
  have h0 : ∫ ω, gridBrownianSq D τ i j ω ^ 2 ∂P = 0 := by
    rw [integral_congr_ae (h.mono fun ω hω => by rw [hω])]
    simp
  rw [integral_gridBrownianSq_sq hτ] at h0
  have : 0 < 2 * τ ^ 2 := by positivity
  linarith

include hind₀ hτ in
/-- **`Eᵢ[Ψᵢ] = 0`.** -/
theorem condExp_gridBrownianSq (i : Fin n) (j : Fin d) :
    P[gridBrownianSq D τ i j | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] =ᵐ[P] 0 := by
  have hW := memLp_brownianCellIncrement (D := D) j (gridNode_nonneg hτ.le i)
    (gridNode_lt_succ hτ i)
  have hWW : Integrable (fun ω => gridDW D τ i j ω * gridDW D τ i j ω) P := hW.integrable_mul hW
  have e : gridBrownianSq D τ i j = (fun ω => gridDW D τ i j ω * gridDW D τ i j ω) - fun _ => τ :=
    rfl
  rw [e]
  filter_upwards [condExp_sub hWW (integrable_const τ) (enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)),
    condExp_gridDW_mul_gridDW D h𝒢₀ hind₀ hτ i j j] with ω h1 h2
  rw [h1, Pi.sub_apply, h2, condExp_const ((enlJoint 𝒢₀ D h𝒢₀).le _)]
  simp

/-- **`Ψᵢ` is orthogonal to every increment `Iᵢ U`.** -/
theorem inner_I_gridBrownianSq (i : Fin n) (j : Fin d)
    (U : lpMeas (LevyL2Integrand d ν) ℝ ((𝔇).ℱ i.castSucc) 2 P) :
    inner ℝ (((𝔇).step i).I U) ((memLp_gridBrownianSq hτ i j).toLp (gridBrownianSq D τ i j))
      = 0 := by
  have hm : (𝔇).ℱ i.castSucc ≤ mΩ := (𝔇).le_ambient i.castSucc
  have hΨ := memLp_gridBrownianSq (D := D) (P := P) hτ i j
  have key := apply_eq_zero_of_indicatorConstLp hm
    ((innerSL ℝ (hΨ.toLp (gridBrownianSq D τ i j))).comp ((𝔇).step i).I) ?_ U
  · rw [real_inner_comm]
    exact key
  intro s hs hμs x
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hI : (((𝔇).step i).I ⟨indicatorConstLp 2 (hm s hs) hμs x,
        mem_lpMeas_indicatorConstLp hm hs hμs⟩ : Ω → ℝ)
      =ᵐ[P] s.indicator (levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) x) :=
    coeFn_levyL2StepOver_I_indicatorConstLp D (enlJoint 𝒢₀ D h𝒢₀)
      (filtration_le_enlJoint D h𝒢₀)
      (fun hs hst h => indep_enlJoint_comap_levyCellMap D h𝒢₀ hind₀ hs hst h)
      (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i) hs x
  set Y : Ω → ℝ := fun ω =>
    levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) x ω * gridBrownianSq D τ i j ω
  have hY : Integrable Y P :=
    (memLp_levyCellMap D (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i) x).integrable_mul hΨ
  have hindY := indep_enlJoint_comap_levyCellMap_mul h𝒢₀ hind₀ (gridNode_nonneg hτ.le i)
    (gridNode_lt_succ hτ i) x (measurable_gridBrownianSq i j)
  have hYm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] Y :=
    (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have hY0 : ∫ ω, Y ω ∂P = 0 := by
    simp only [Y]
    rw [gridBrownianSq_eq_levyCellBrownian]
    exact integral_levyCellMap_mul_levyCellBrownian D (gridNode_nonneg hτ.le i)
      (gridNode_lt_succ hτ i) x j j
  have hYmeas : Measurable Y :=
    ((measurable_levyCellMap D (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i).le x).mono
      (D.filtration.le _) le_rfl).mul
      ((stronglyMeasurable_gridBrownianSq h𝒢₀ hτ i j).measurable.mono ((enlJoint 𝒢₀ D h𝒢₀).le _)
        le_rfl)
  have hcond : P[Y | (𝔇).ℱ i.castSucc] =ᵐ[P] 0 := by
    filter_upwards [condExp_indep_eq hYmeas.comap_le hm hYm hindY.symm] with ω hω
    rw [hω, hY0]
    rfl
  have hs0 : ∫ ω in s, Y ω ∂P = 0 :=
    (condExp_eq_zero_iff_forall_setIntegral_eq_zero hm hY).mp hcond s hs
  rw [L2.inner_def, ← hs0, ← integral_indicator (hm s hs)]
  refine integral_congr_ae ?_
  filter_upwards [hΨ.coeFn_toLp, hI] with ω h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial]
  by_cases hω : ω ∈ s
  · simp only [Set.indicator_of_mem hω, Y, mul_comm]
  · simp only [Set.indicator_of_notMem hω, zero_mul]

/-- **`Ψᵢ = (ΔWᵢʲ)² − τ` is an admissible increment.** -/
theorem isAdmissibleIncr_gridBrownianSq (i : Fin n) (j : Fin d) :
    IsAdmissibleIncr D h𝒢₀ hind₀ hτ i (gridBrownianSq D τ i j) :=
  (isAdmissibleIncr_iff D h𝒢₀ hind₀ hτ i (memLp_gridBrownianSq hτ i j)
    (stronglyMeasurable_gridBrownianSq h𝒢₀ hτ i j)).mpr
    ⟨condExp_gridBrownianSq h𝒢₀ hind₀ hτ i j, inner_I_gridBrownianSq h𝒢₀ hind₀ hτ i j⟩

/-! ### An admissible orthogonal martingale with nonzero increments -/

variable (D) in
/-- The cumulative sums `Mₖ = ∑_{i < k} Ψᵢ` of the increments `Ψᵢ = (ΔWᵢʲ)² − τ`. -/
noncomputable def gridBrownianSqMart (τ : ℝ) (n : ℕ) (j : Fin d) (k : Fin (n + 1)) : Ω → ℝ :=
  cum (fun i : Fin n => gridBrownianSq D τ i j) k

/-- **The cumulative sums of `Ψᵢ` form an admissible orthogonal martingale.** Its increments are
the nonzero `Ψᵢ` (`not_ae_eq_zero_gridBrownianSq`). -/
theorem isAdmissible_gridBrownianSqMart (j : Fin d) :
    IsAdmissible D h𝒢₀ hind₀ hτ (gridBrownianSqMart D τ n j) := by
  refine ⟨fun k => memLp_cum (fun i => memLp_gridBrownianSq hτ i j) k,
    fun k => (𝔇).stronglyMeasurable_cum (fun i => stronglyMeasurable_gridBrownianSq h𝒢₀ hτ i j) k,
    Filter.EventuallyEq.of_eq (by simp [gridBrownianSqMart]), fun i => ?_⟩
  have e : (fun ω => gridBrownianSqMart D τ n j i.succ ω - gridBrownianSqMart D τ n j i.castSucc ω)
      = gridBrownianSq D τ i j := by
    funext ω
    simp only [gridBrownianSqMart, cum_succ, Pi.add_apply]
    ring
  rw [e]
  exact isAdmissibleIncr_gridBrownianSq h𝒢₀ hind₀ hτ i j

end APosteriori
