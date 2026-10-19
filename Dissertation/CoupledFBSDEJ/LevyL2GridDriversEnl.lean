/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.CoupledFBSDEJ.HGridTuple
import Dissertation.CoupledFBSDEJ.LevyL2CellMap
import Mathlib

/-!
# The grid drivers of a Lévy driver over an enlarged filtration

Let `D` be a Lévy driver and `𝔽` a filtration of the ambient σ-algebra that contains the joint
filtration of `D` at every time and such that, over every cell `(s, t]` with `0 ≤ s < t`, the cell
map `j (z, u) = ∑ⱼ zⱼ (Wʲ_t − Wʲ_s) + ∫_(s,t] ∫ u dÑ` of every deterministic integrand
`(z, u) ∈ ℝᵈ × L²(ν)` is independent of `𝔽_s`. The cell map is then an isonormal family from
`𝔽_s` to `𝔽_t`, and its increment step is the continuous linear extension of
`∑ₖ 1_{Bₖ} hₖ ↦ ∑ₖ 1_{Bₖ} · j hₖ` to the square-integrable `𝔽_s`-measurable integrands with
values in `ℝᵈ × L²(ν)`. Along the uniform grid of nodes `iτ` this gives drivers with node
σ-algebras `𝔽_{iτ}`.

On a Brownian integrand `(Z, 0)` the increment is `∑ⱼ Zⱼ (Wʲ_t − Wʲ_s)`, and on a jump integrand
`1_B · (0, u)` with `B ∈ 𝔽_s` it is `1_B · ∫_(s,t] ∫ u dÑ`.

## Main definitions

* `jumpIntegrand` — the embedding `u ↦ (0, u)` of the mark profiles into the integrands.
* `levyCellIsonormalOver` — the cell map as an isonormal family from `𝔽_s` to `𝔽_t`.
* `levyL2StepOver` — the increment step of the cell `(s, t]` over `𝔽`.
* `levyL2GridStepOver`, `levyL2GridDriversOver` — the grid step and the grid drivers over `𝔽`.

## Main statements

* `levyCellMap_jumpIntegrand` — the cell map of `(0, u)` is the compensated integral of `u`.
* `levyL2StepOver_I_brownianIntegrand` — the Brownian component of the step.
* `coeFn_levyL2StepOver_I_indicator_jump` — the jump component of the step on `1_B · (0, u)`.
-/

universe u v w

namespace Dissertation.CoupledFBSDEJ

open MeasureTheory ProbabilityTheory LevyStochCalc LevyStochCalc.Driver Dissertation.OneStep

section JumpIntegrand

variable {E : Type v} [MeasurableSpace E] {ν : Measure E} {d : ℕ}

/-- The embedding `u ↦ (0, u)` of the mark profiles into the integrands. -/
noncomputable def jumpIntegrand (d : ℕ) (ν : Measure E) :
    Lp ℝ 2 ν →ₗᵢ[ℝ] LevyL2Integrand d ν where
  toFun u := WithLp.toLp 2 (0, u)
  map_add' u u' := by
    change WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), u + u')
      = WithLp.toLp 2 ((0, u) + (0, u'))
    rw [Prod.mk_add_mk, add_zero]
  map_smul' c u := by
    change WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), c • u) = WithLp.toLp 2 (c • (0, u))
    rw [Prod.smul_mk, smul_zero]
  norm_map' u := WithLp.norm_toLp_snd 2 (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν) u

@[simp]
theorem jumpIntegrand_apply (u : Lp ℝ 2 ν) : jumpIntegrand d ν u = WithLp.toLp 2 (0, u) := rfl

end JumpIntegrand

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}

/-- The cell map of `(0, u)` is the compensated integral of the mark profile `u` over the cell,
up to a null set. -/
theorem levyCellMap_jumpIntegrand (D : LevyDriver.{u, v, w} P d ν) (s t : ℝ) (u : Lp ℝ 2 ν) :
    levyCellMap D s t (jumpIntegrand d ν u)
      =ᵐ[P] Poisson.compensatedProfile D.N (u : E → ℝ) s t := by
  filter_upwards [levyCellMap_ae_eq D s t (jumpIntegrand d ν u)] with ω hω
  rw [hω]
  simp

/-! ### The increment step over an enlarged filtration -/

section Step

variable (D : LevyDriver.{u, v, w} P d ν) (𝔽 : Filtration ℝ ‹MeasurableSpace Ω›)
  (h𝔽 : ∀ t, D.filtration t ≤ 𝔽 t)
  (hind : ∀ {s t : ℝ}, 0 ≤ s → s < t → ∀ h : LevyL2Integrand d ν,
    Indep (𝔽 s) (MeasurableSpace.comap (levyCellMap D s t h) inferInstance) P)
  {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)

/-- The cell map of a Lévy driver over `(s, t]` as an isonormal family from `𝔽_s` to `𝔽_t`, with
step size `t − s`, for a filtration `𝔽` containing the joint filtration and independent of the
cell maps. -/
noncomputable def levyCellIsonormalOver :
    IsonormalFamily P (LevyL2Integrand d ν) (𝔽 s) (𝔽 t) (t - s) where
  j := levyCellMap D s t
  memLp := memLp_levyCellMap D hs hst
  add_ae := levyCellMap_add D hs hst.le
  smul_ae c := levyCellMap_smul D hs hst.le c
  norm_sq := norm_toLp_levyCellMap_sq D hs hst
  integral_eq_zero := integral_levyCellMap D hs hst
  aestronglyMeasurable h :=
    ((measurable_levyCellMap D hs hst.le h).mono (h𝔽 t) le_rfl).stronglyMeasurable
      |>.aestronglyMeasurable
  indep := hind hs hst

@[simp]
theorem levyCellIsonormalOver_j :
    (levyCellIsonormalOver D 𝔽 h𝔽 hind hs hst).j = levyCellMap D s t := rfl

/-- The increment step of a Lévy driver over the cell `(s, t]` from `𝔽_s` to `𝔽_t`: the
continuous linear extension of `∑ₖ 1_{Bₖ} hₖ ↦ ∑ₖ 1_{Bₖ} · j hₖ` from the `𝔽_s`-measurable
simple integrands. -/
noncomputable def levyL2StepOver :
    L2IncrementStep P (LevyL2Integrand d ν) (𝔽 s) (𝔽 t) (t - s) :=
  L2IncrementStep.ofIsonormal (levyCellIsonormalOver D 𝔽 h𝔽 hind hs hst) (𝔽.le s) (𝔽.le t)
    (𝔽.mono hst.le)

/-- On a deterministic integrand `h` restricted to `B ∈ 𝔽_s` the increment is `1_B · j h`. -/
theorem coeFn_levyL2StepOver_I_indicatorConstLp {B : Set Ω} (hB : MeasurableSet[𝔽 s] B)
    (h : LevyL2Integrand d ν) :
    ((levyL2StepOver D 𝔽 h𝔽 hind hs hst).I
        ⟨indicatorConstLp 2 (𝔽.le s B hB) (measure_ne_top P B) h,
          mem_lpMeas_indicatorConstLp (𝔽.le s) hB (measure_ne_top P B)⟩ : Ω → ℝ)
      =ᵐ[P] B.indicator (levyCellMap D s t h) :=
  L2IncrementStep.coeFn_ofIsonormal_I_indicatorConstLp _ _ _ _ hB _ h

/-- **The jump component of the step on an indicator.** For `B ∈ 𝔽_s` and a mark profile
`u ∈ L²(ν)`, the increment of `1_B · (0, u)` is `1_B · ∫_(s,t] ∫ u dÑ`. -/
theorem coeFn_levyL2StepOver_I_indicator_jump {B : Set Ω} (hB : MeasurableSet[𝔽 s] B)
    (u : Lp ℝ 2 ν) :
    ((levyL2StepOver D 𝔽 h𝔽 hind hs hst).I
        ⟨indicatorConstLp 2 (𝔽.le s B hB) (measure_ne_top P B) (jumpIntegrand d ν u),
          mem_lpMeas_indicatorConstLp (𝔽.le s) hB (measure_ne_top P B)⟩ : Ω → ℝ)
      =ᵐ[P] B.indicator (Poisson.compensatedProfile D.N (u : E → ℝ) s t) := by
  filter_upwards [coeFn_levyL2StepOver_I_indicatorConstLp D 𝔽 h𝔽 hind hs hst hB
    (jumpIntegrand d ν u), levyCellMap_jumpIntegrand D s t u] with ω h1 h2
  rw [h1]
  by_cases hω : ω ∈ B
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, h2]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]

/-- On the integrand `A • h` of a square-integrable `𝔽_s`-measurable real `A` and a fixed
`h`, the increment is `A · j h`. -/
theorem coeFn_levyL2StepOver_I_lpMeasSmulConst (h : LevyL2Integrand d ν)
    (A : @lpMeas Ω ℝ ℝ _ _ _ (𝔽 s) _ 2 P) :
    ((levyL2StepOver D 𝔽 h𝔽 hind hs hst).I (lpMeasSmulConst P (𝔽 s) h A) : Ω → ℝ)
      =ᵐ[P] fun ω => (A : Ω → ℝ) ω * levyCellMap D s t h ω :=
  L2IncrementStep.coeFn_ofIsonormal_I_lpMeasSmulConst _ _ _ _ h A

/-- **The Brownian component of the step.** On a Brownian integrand `(Z, 0)` with `Z` a
square-integrable `𝔽_s`-measurable coefficient, the increment is `∑ⱼ Zⱼ (Wʲ_t − Wʲ_s)`. -/
theorem levyL2StepOver_I_brownianIntegrand
    (Z : @lpMeas Ω (EuclideanSpace ℝ (Fin d)) ℝ _ _ _ (𝔽 s) _ 2 P) :
    ((levyL2StepOver D 𝔽 h𝔽 hind hs hst).I (lpMeasCompL P (𝔽 s) (brownianIntegrand d ν) Z)
      : Ω → ℝ) =ᵐ[P] fun ω => ∑ j, ((Z : Lp (EuclideanSpace ℝ (Fin d)) 2 P)
          : Ω → EuclideanSpace ℝ (Fin d)) ω j * ((D.W.W j).W t ω - (D.W.W j).W s ω) := by
  have hI : ∀ j, ((levyL2StepOver D 𝔽 h𝔽 hind hs hst).I (lpMeasSmulConst P (𝔽 s)
      (brownianIntegrand d ν (EuclideanSpace.single j 1)) (lpMeasCoord j Z)) : Ω → ℝ)
      =ᵐ[P] fun ω => ((lpMeasCoord j Z : Lp ℝ 2 P) : Ω → ℝ) ω
        * levyCellMap D s t (brownianIntegrand d ν (EuclideanSpace.single j 1)) ω := fun j =>
    coeFn_levyL2StepOver_I_lpMeasSmulConst D 𝔽 h𝔽 hind hs hst _ _
  rw [lpMeasCompL_brownianIntegrand_eq_sum, map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun j => (levyL2StepOver D 𝔽 h𝔽 hind hs
      hst).I (lpMeasSmulConst P (𝔽 s) (brownianIntegrand d ν (EuclideanSpace.single j 1))
        (lpMeasCoord j Z)),
    ae_all_iff.2 hI, ae_all_iff.2 fun j => coeFn_lpMeasCoord j Z,
    ae_all_iff.2 fun j => levyCellMap_brownianIntegrand D hs hst.le
      (EuclideanSpace.single j 1)] with ω h1 h2 h3 h4
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h2 j, h3 j, h4 j]
  congr 1
  simp

/-- **The Brownian component of the step, for functions.** For a square-integrable
`𝔽_s`-strongly measurable Brownian coefficient `Z`, the increment of the integrand `(Z, 0)` is
`∑ⱼ Zⱼ (Wʲ_t − Wʲ_s)` almost everywhere. -/
theorem coeFn_levyL2StepOver_I_toLpMeas_brownian {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : MemLp Z 2 P) (hZm : StronglyMeasurable[𝔽 s] Z)
    (hU : MemLp (fun ω => (WithLp.toLp 2 (Z ω, (0 : Lp ℝ 2 ν)) : LevyL2Integrand d ν)) 2 P)
    (hUm : StronglyMeasurable[𝔽 s]
      fun ω => (WithLp.toLp 2 (Z ω, (0 : Lp ℝ 2 ν)) : LevyL2Integrand d ν)) :
    ((levyL2StepOver D 𝔽 h𝔽 hind hs hst).I (toLpMeas _ hU hUm) : Ω → ℝ)
      =ᵐ[P] fun ω => ∑ j, Z ω j * ((D.W.W j).W t ω - (D.W.W j).W s ω) := by
  have e : toLpMeas _ hU hUm
      = lpMeasCompL P (𝔽 s) (brownianIntegrand d ν) (toLpMeas _ hZ hZm) := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hU.coeFn_toLp, coeFn_lpMeasCompL (brownianIntegrand d ν)
      (toLpMeas (𝔽 s) hZ hZm), hZ.coeFn_toLp] with ω h1 h2 h3
    rw [coe_toLpMeas, h1, h2, coe_toLpMeas, h3, brownianIntegrand_apply]
  rw [e]
  filter_upwards [levyL2StepOver_I_brownianIntegrand D 𝔽 h𝔽 hind hs hst (toLpMeas _ hZ hZm),
    hZ.coeFn_toLp] with ω h1 h2
  rw [h1, coe_toLpMeas, h2]

end Step

/-! ### The grid drivers over an enlarged filtration -/

section Grid

variable (D : LevyDriver.{u, v, w} P d ν) (𝔽 : Filtration ℝ ‹MeasurableSpace Ω›)
  (h𝔽 : ∀ t, D.filtration t ≤ 𝔽 t)
  (hind : ∀ {s t : ℝ}, 0 ≤ s → s < t → ∀ h : LevyL2Integrand d ν,
    Indep (𝔽 s) (MeasurableSpace.comap (levyCellMap D s t h) inferInstance) P)
  {τ : ℝ} (hτ : 0 < τ)

/-- The cell step of a Lévy driver over the grid cell `(iτ, (i+1)τ]`, from `𝔽_{iτ}` to
`𝔽_{(i+1)τ}`, with step size `τ`. -/
noncomputable def levyL2GridStepOver (i : ℕ) :
    L2IncrementStep P (LevyL2Integrand d ν) (𝔽 (gridNode τ i)) (𝔽 (gridNode τ (i + 1))) τ where
  I := (levyL2StepOver D 𝔽 h𝔽 hind (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i)).I
  norm_sq U := by
    rw [(levyL2StepOver D 𝔽 h𝔽 hind (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i)).norm_sq U,
      gridNode_succ_sub]
  inner_past :=
    (levyL2StepOver D 𝔽 h𝔽 hind (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i)).inner_past
  mem_next :=
    (levyL2StepOver D 𝔽 h𝔽 hind (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i)).mem_next

@[simp]
theorem levyL2GridStepOver_I (i : ℕ) :
    (levyL2GridStepOver D 𝔽 h𝔽 hind hτ i).I
      = (levyL2StepOver D 𝔽 h𝔽 hind (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i)).I :=
  rfl

/-- The drivers of the discrete scheme on `n` uniform steps of size `τ` carried by a Lévy driver
over a filtration `𝔽` containing the joint filtration and independent of the cell maps, with
integrands in `ℝᵈ × L²(ν)`: the node σ-algebras are `𝔽_{iτ}` and the increment step at node `i`
is the cell step over `(iτ, (i+1)τ]`. -/
noncomputable def levyL2GridDriversOver (n : ℕ) : HGridDrivers P n (LevyL2Integrand d ν) where
  ℱ i := 𝔽 (gridNode τ (i : ℕ))
  le_ambient _ := 𝔽.le _
  mono _ _ hij := 𝔽.mono (gridNode_mono hτ.le (Fin.le_def.mp hij))
  τ := τ
  τ_pos := hτ
  step i := levyL2GridStepOver D 𝔽 h𝔽 hind hτ (i : ℕ)

variable (n : ℕ)

/-- The node σ-algebras are `𝔽` at the nodes `iτ`. -/
@[simp]
theorem levyL2GridDriversOver_ℱ (i : Fin (n + 1)) :
    (levyL2GridDriversOver D 𝔽 h𝔽 hind hτ n).ℱ i = 𝔽 (gridNode τ i) :=
  rfl

@[simp]
theorem levyL2GridDriversOver_τ : (levyL2GridDriversOver D 𝔽 h𝔽 hind hτ n).τ = τ := rfl

end Grid

end Dissertation.CoupledFBSDEJ
