/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.StepCondIsometry
import APosteriori.EnlGridDrivers
import APosteriori.OneStep.L2IncrementDensity
import APosteriori.CoupledFBSDEJ.HGridTuple

/-!
# Admissible orthogonal martingales

Definition 3.3 of the a-posteriori paper, over the enlarged filtration `ℱ = enlJoint 𝒢₀ D h𝒢₀`
of a Lévy driver `D = (W, N)` with an initial σ-algebra `𝒢₀` independent of the whole joint
filtration, along the uniform grid `tᵢ = iτ`. Write `Eᵢ[·] = 𝔼[· | ℱ_{tᵢ}]`,
`ΔWᵢʲ = Wʲ_{tᵢ₊₁} − Wʲ_{tᵢ}` and, for a square-integrable random mark profile
`a : Ω → L²(ν)` measurable at `tᵢ`, `∫ a ΔÑᵢ` for the compensated integral over the cell
`(tᵢ, tᵢ₊₁]`: the jump component `Iᵢ (0, a)` of the increment step of the grid drivers
`levyL2GridDriversEnl`.

The step is local, `Iᵢ (1_B U) = 1_B Iᵢ U` for `B ∈ ℱ_{tᵢ}`, so its isometry holds conditionally,
`Eᵢ[Iᵢ U · Iᵢ V] = τ ⟪U, V⟫`, and the conditional centring and isometries of the driving
increments follow, coordinatewise:

* `Eᵢ[ΔWᵢʲ] = 0` and `Eᵢ[∫ a ΔÑᵢ] = 0`;
* `Eᵢ[ΔWᵢʲ ΔWᵢᵏ] = τ δⱼₖ`.

An increment `ΔM` over the cell is *admissible* if `Eᵢ[ΔM] = 0`, `Eᵢ[ΔM ΔWᵢʲ] = 0` for every `j`
and `Eᵢ[ΔM ∫ a ΔÑᵢ] = 0` for every such `a`, `ΔM` being square integrable and measurable at
`tᵢ₊₁`; an adapted square-integrable process `M` with `M₀ = 0` is admissible if all its increments
are. This is exactly the martingale and orthogonality conditions of the discrete layer
(`CoupledFBSDEJ.HGridTuple.M_zero`,
`CoupledFBSDEJ.HGridTuple.M_mart`, `CoupledFBSDEJ.HGridTuple.M_orth`): orthogonality to the
generators `ΔWᵢʲ`, `∫ a ΔÑᵢ` against past factors is orthogonality to every increment `Iᵢ U`,
the indicator integrands `1_B (z, u)` being dense. For an admissible `M` the increments
form a node martingale difference, and the energies `𝔼|Mᵢ|²` increase along the grid:
`𝔼|Mᵢ|² ≤ 𝔼|M_N|²`.

## Main definitions

* `gridDW` — the Brownian increment `ΔWᵢʲ`.
* `gridJump` — the compensated integral `∫ a ΔÑᵢ` of a random mark profile.
* `IsAdmissibleIncr`, `IsAdmissible` — admissible increments and admissible processes.

## Main statements

* `condExp_gridDW`, `condExp_gridJump`, `condExp_gridDW_mul_gridDW` — the conditional centring
  and isometries of the driving increments.
* `isAdmissibleIncr_iff`, `isAdmissible_iff` — admissibility is the martingale and orthogonality
  condition of the discrete layer.
* `isAdmissible_of_hGridTuple` — the martingale of a grid tuple is admissible.
* `IsAdmissible.isNodeMartingaleDifference` — the increments of an adapted admissible process
  form a node martingale difference.
* `IsAdmissible.integral_sq_le_last` — `𝔼|Mᵢ|² ≤ 𝔼|M_N|²`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ APosteriori.OneStep
  MVFBSDEJ.WellPosedness.Enlarged

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [SigmaFinite ν] {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {τ : ℝ} (hτ : 0 < τ) {n : ℕ}

local notation "𝔇" => levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ n

/-! ### The driving increments -/

/-- The Brownian increment `ΔWᵢʲ = Wʲ_{tᵢ₊₁} − Wʲ_{tᵢ}` over the grid cell
`(tᵢ, tᵢ₊₁] = (iτ, (i+1)τ]`. -/
noncomputable def gridDW (τ : ℝ) (i : ℕ) (j : Fin d) (ω : Ω) : ℝ :=
  (D.W.W j).W (gridNode τ (i + 1)) ω - (D.W.W j).W (gridNode τ i) ω

variable (ν) in
/-- The Brownian unit integrand `(eⱼ, 0) ∈ ℝᵈ × L²(ν)`. -/
noncomputable def brownianUnit (j : Fin d) : LevyL2Integrand d ν :=
  WithLp.toLp 2 (EuclideanSpace.single j 1, 0)

/-- The compensated integral `∫ a ΔÑᵢ` over the grid cell `(tᵢ, tᵢ₊₁]` of a square-integrable
random mark profile `a : Ω → L²(ν)` measurable at `tᵢ`: the jump component `Iᵢ (0, a)` of the
increment step of the grid drivers over the enlarged filtration. -/
noncomputable def gridJump (i : Fin n) {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P)
    (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a) : Ω → ℝ :=
  ((((𝔇).step i).restrict (jumpIntegrand d ν)).I (toLpMeas _ ha ham) : Lp ℝ 2 P)

/-- The step at every node is local. -/
theorem isLocal_levyL2GridDriversEnl_step (i : Fin n) :
    ((𝔇).step i).IsLocal ((𝔇).le_ambient i.castSucc) := fun _ hB U =>
  L2IncrementStep.ofIsonormal_I_indicatorLpMeas
    (levyCellIsonormalOver D (enlJoint 𝒢₀ D h𝒢₀) (filtration_le_enlJoint D h𝒢₀)
      (fun hs hst h => indep_enlJoint_comap_levyCellMap D h𝒢₀ hind₀ hs hst h)
      (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i)) ((enlJoint 𝒢₀ D h𝒢₀).le _)
    ((enlJoint 𝒢₀ D h𝒢₀).le _) ((enlJoint 𝒢₀ D h𝒢₀).mono (gridNode_lt_succ hτ i).le) hB U

/-- The Brownian increment `ΔWᵢʲ` is the increment `Iᵢ (eⱼ, 0)` of the Brownian unit
integrand, almost surely. -/
theorem gridDW_ae_eq_I (i : Fin n) (j : Fin d) :
    gridDW D τ i j =ᵐ[P] (((𝔇).step i).I
      (toLpMeas _ (memLp_const (brownianUnit ν j)) stronglyMeasurable_const) : Ω → ℝ) := by
  have h := coeFn_levyL2StepOver_I_toLpMeas_brownian D (enlJoint 𝒢₀ D h𝒢₀)
    (filtration_le_enlJoint D h𝒢₀)
    (fun hs hst h => indep_enlJoint_comap_levyCellMap D h𝒢₀ hind₀ hs hst h)
    (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i)
    (Z := fun _ => EuclideanSpace.single j 1) (memLp_const _) stronglyMeasurable_const
    (memLp_const (brownianUnit ν j)) stronglyMeasurable_const
  filter_upwards [h] with ω hω
  refine Eq.trans ?_ hω.symm
  simp [gridDW, PiLp.single_apply]

/-- The compensated integral `∫ a ΔÑᵢ` is the increment `Iᵢ (0, a)`. -/
theorem gridJump_eq (i : Fin n) {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P)
    (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a) :
    gridJump D h𝒢₀ hind₀ hτ i ha ham = (((𝔇).step i).I (toLpMeas _
      ((jumpIntegrand d ν).toContinuousLinearMap.comp_memLp' ha)
      ((jumpIntegrand d ν).continuous.comp_stronglyMeasurable ham)) : Ω → ℝ) := by
  rw [gridJump, L2IncrementStep.restrict_I_toLpMeas]

/-- The compensated integral of `1_s · u`, for `s ∈ ℱ_{tᵢ}` and a deterministic mark profile `u`,
is `1_s ∫_(tᵢ,tᵢ₊₁] ∫ u dÑ`. -/
theorem gridJump_indicator_ae_eq (i : Fin n) {s : Set Ω}
    (hs : MeasurableSet[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] s) (u : Lp ℝ 2 ν)
    (ha : MemLp (s.indicator fun _ => u) 2 P)
    (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] (s.indicator fun _ => u)) :
    gridJump D h𝒢₀ hind₀ hτ i ha ham =ᵐ[P] s.indicator
      (Poisson.compensatedProfile D.N (u : E → ℝ) (gridNode τ i) (gridNode τ (i + 1))) := by
  have e : lpMeasCompL P (enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)) (jumpIntegrand d ν)
      (toLpMeas _ ha ham)
      = ⟨indicatorConstLp 2 ((enlJoint 𝒢₀ D h𝒢₀).le _ s hs) (measure_ne_top P s)
          (jumpIntegrand d ν u),
        mem_lpMeas_indicatorConstLp ((enlJoint 𝒢₀ D h𝒢₀).le _) hs (measure_ne_top P s)⟩ := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [coeFn_lpMeasCompL (jumpIntegrand d ν) (toLpMeas _ ha ham), ha.coeFn_toLp,
      indicatorConstLp_coeFn (hs := (enlJoint 𝒢₀ D h𝒢₀).le _ s hs) (hμs := measure_ne_top P s)
        (c := jumpIntegrand d ν u) (p := 2)] with ω h1 h2 h3
    rw [h1, coe_toLpMeas, h2, h3]
    by_cases hω : ω ∈ s
    · simp only [Set.indicator_of_mem hω]
    · simp only [Set.indicator_of_notMem hω, map_zero]
  rw [gridJump, L2IncrementStep.restrict_I]
  change ((levyL2StepOver D (enlJoint 𝒢₀ D h𝒢₀) (filtration_le_enlJoint D h𝒢₀)
      (fun hs hst h => indep_enlJoint_comap_levyCellMap D h𝒢₀ hind₀ hs hst h)
      (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i)).I
      (lpMeasCompL P (enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)) (jumpIntegrand d ν)
        (toLpMeas _ ha ham)) : Ω → ℝ) =ᵐ[P] _
  rw [e]
  exact coeFn_levyL2StepOver_I_indicator_jump D _ _ _ _ _ hs u

/-! ### The conditional centring and isometries of the increments -/

include hind₀ hτ in
/-- **`Eᵢ[ΔWᵢʲ] = 0`.** -/
theorem condExp_gridDW (i : Fin n) (j : Fin d) :
    P[gridDW D τ i j | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] =ᵐ[P] 0 :=
  (condExp_congr_ae (gridDW_ae_eq_I D h𝒢₀ hind₀ hτ i j)).trans
    (((𝔇).step i).condExp_I_eq_zero _ ((𝔇).le_ambient i.castSucc))

/-- **`Eᵢ[∫ a ΔÑᵢ] = 0`.** -/
theorem condExp_gridJump (i : Fin n) {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P)
    (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a) :
    P[gridJump D h𝒢₀ hind₀ hτ i ha ham | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] =ᵐ[P] 0 :=
  (((𝔇).step i).restrict (jumpIntegrand d ν)).condExp_I_eq_zero _ ((𝔇).le_ambient i.castSucc)

include hind₀ hτ in
/-- **`Eᵢ[ΔWᵢʲ ΔWᵢᵏ] = τ δⱼₖ`.** -/
theorem condExp_gridDW_mul_gridDW (i : Fin n) (j k : Fin d) :
    P[fun ω => gridDW D τ i j ω * gridDW D τ i k ω | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
      =ᵐ[P] fun _ => if j = k then τ else 0 := by
  have h := (isLocal_levyL2GridDriversEnl_step D h𝒢₀ hind₀ hτ i).condExp_I_mul_I
    (memLp_const (brownianUnit ν j)) stronglyMeasurable_const
    (memLp_const (brownianUnit ν k)) stronglyMeasurable_const
  refine (condExp_congr_ae ?_).trans (h.trans ?_)
  · filter_upwards [gridDW_ae_eq_I D h𝒢₀ hind₀ hτ i j, gridDW_ae_eq_I D h𝒢₀ hind₀ hτ i k]
      with ω h1 h2
    rw [h1, h2]
  · filter_upwards with ω
    by_cases hjk : j = k
    · subst hjk
      simp [brownianUnit]
    · simp [brownianUnit, WithLp.prod_inner_apply, EuclideanSpace.inner_single_left,
        hjk]

/-! ### Admissible increments -/

/-- **An admissible increment over the grid cell `(tᵢ, tᵢ₊₁]`**: `ΔM` is square integrable and
`ℱ_{tᵢ₊₁}`-measurable, conditionally centred given `ℱ_{tᵢ}`, and conditionally orthogonal to every
Brownian increment `ΔWᵢʲ` and to the compensated integral `∫ a ΔÑᵢ` of every square-integrable
random mark profile `a` measurable at `tᵢ`. -/
structure IsAdmissibleIncr (i : Fin n) (ΔM : Ω → ℝ) : Prop where
  memLp : MemLp ΔM 2 P
  stronglyMeasurable : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ (i + 1))] ΔM
  condExp_eq_zero : P[ΔM | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] =ᵐ[P] 0
  condExp_mul_gridDW : ∀ j : Fin d,
    P[fun ω => ΔM ω * gridDW D τ i j ω | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] =ᵐ[P] 0
  condExp_mul_gridJump : ∀ {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P)
    (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a),
    P[fun ω => ΔM ω * gridJump D h𝒢₀ hind₀ hτ i ha ham ω | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
      =ᵐ[P] 0

/-- **An admissible process** (Definition 3.3): `M` is square integrable and adapted to the node
σ-algebras, `M₀ = 0`, and every increment `Mᵢ₊₁ − Mᵢ` is admissible. -/
structure IsAdmissible (M : Fin (n + 1) → Ω → ℝ) : Prop where
  memLp : ∀ i, MemLp (M i) 2 P
  adapted : ∀ i : Fin (n + 1), StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] (M i)
  zero : M 0 =ᵐ[P] 0
  incr : ∀ i : Fin n, IsAdmissibleIncr D h𝒢₀ hind₀ hτ i fun ω => M i.succ ω - M i.castSucc ω

/-- **Admissibility is orthogonality to every increment.** A square-integrable
`ℱ_{tᵢ₊₁}`-measurable `ΔM` is an admissible increment over `(tᵢ, tᵢ₊₁]` if and only if
`Eᵢ[ΔM] = 0` and `⟪Iᵢ U, ΔM⟫ = 0` for every square-integrable integrand `U` measurable at `tᵢ`. -/
theorem isAdmissibleIncr_iff (i : Fin n) {ΔM : Ω → ℝ} (hΔM : MemLp ΔM 2 P)
    (hΔMm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ (i + 1))] ΔM) :
    IsAdmissibleIncr D h𝒢₀ hind₀ hτ i ΔM ↔
      P[ΔM | (𝔇).ℱ i.castSucc] =ᵐ[P] 0 ∧
      ∀ U : lpMeas (LevyL2Integrand d ν) ℝ ((𝔇).ℱ i.castSucc) 2 P,
        inner ℝ (((𝔇).step i).I U) (hΔM.toLp ΔM) = 0 := by
  have hl := isLocal_levyL2GridDriversEnl_step D h𝒢₀ hind₀ hτ i
  have hm : (𝔇).ℱ i.castSucc ≤ mΩ := (𝔇).le_ambient i.castSucc
  constructor
  · intro h
    refine ⟨h.condExp_eq_zero, fun U => ?_⟩
    have key := apply_eq_zero_of_indicatorConstLp hm
      ((innerSL ℝ (hΔM.toLp ΔM)).comp ((𝔇).step i).I) ?_ U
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
    have hau : MemLp (s.indicator fun _ => x.snd) 2 P := (memLp_const _).indicator (hm s hs)
    have haum : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
        (s.indicator fun _ => x.snd) := stronglyMeasurable_const.indicator hs
    have hJ := gridJump_indicator_ae_eq D h𝒢₀ hind₀ hτ i hs x.snd hau haum
    have hW : ∀ k, MemLp (gridDW D τ i k) 2 P := fun k =>
      memLp_brownianCellIncrement k (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i)
    have hint1 : ∀ k, Integrable (s.indicator fun ω => ΔM ω * gridDW D τ i k ω) P := fun k =>
      (hΔM.integrable_mul (hW k)).indicator (hm s hs)
    have hint2 : Integrable (fun ω => ΔM ω * gridJump D h𝒢₀ hind₀ hτ i hau haum ω) P :=
      hΔM.integrable_mul (Lp.memLp _)
    have e : ∀ᵐ ω ∂P, inner ℝ ((hΔM.toLp ΔM : Lp ℝ 2 P) ω) ((((𝔇).step i).I
        ⟨indicatorConstLp 2 (hm s hs) hμs x, mem_lpMeas_indicatorConstLp hm hs hμs⟩
          : Lp ℝ 2 P) ω)
        = ∑ k, x.fst k * s.indicator (fun ω => ΔM ω * gridDW D τ i k ω) ω
          + ΔM ω * gridJump D h𝒢₀ hind₀ hτ i hau haum ω := by
      filter_upwards [hΔM.coeFn_toLp, hI, hJ, levyCellMap_ae_eq D (gridNode τ i)
        (gridNode τ (i + 1)) x] with ω h1 h2 h3 h4
      rw [h1, h2, h3, RCLike.inner_apply, conj_trivial]
      by_cases hω : ω ∈ s
      · simp only [Set.indicator_of_mem hω, h4, gridDW]
        rw [add_mul, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun k _ => by ring
        · ring
      · simp only [Set.indicator_of_notMem hω, mul_zero, zero_mul, Finset.sum_const_zero,
          add_zero]
    rw [L2.inner_def, integral_congr_ae e, integral_add (integrable_finsetSum _ fun k _ =>
      (hint1 k).const_mul _) hint2, integral_finsetSum _ fun k _ => (hint1 k).const_mul _]
    have h1 : ∀ k, ∫ ω, s.indicator (fun ω => ΔM ω * gridDW D τ i k ω) ω ∂P = 0 := fun k => by
      rw [integral_indicator (hm s hs)]
      exact (condExp_eq_zero_iff_forall_setIntegral_eq_zero hm
        (hΔM.integrable_mul (hW k))).mp (h.condExp_mul_gridDW k) s hs
    have h2 : ∫ ω, ΔM ω * gridJump D h𝒢₀ hind₀ hτ i hau haum ω ∂P = 0 := by
      have h3 : P[fun ω => ΔM ω * gridJump D h𝒢₀ hind₀ hτ i hau haum ω | (𝔇).ℱ i.castSucc]
          =ᵐ[P] 0 := h.condExp_mul_gridJump hau haum
      rw [← integral_condExp hm, integral_congr_ae h3]
      simp
    simp only [integral_const_mul, h1, mul_zero, Finset.sum_const_zero, h2, add_zero]
  · rintro ⟨hc, ho⟩
    have hco := (hl.forall_inner_I_eq_zero_iff hΔM).mp ho
    refine ⟨hΔM, hΔMm, hc, fun j => ?_, fun ha ham => ?_⟩
    · refine (condExp_congr_ae ?_).trans
        (hco (toLpMeas _ (memLp_const (brownianUnit ν j)) stronglyMeasurable_const))
      filter_upwards [gridDW_ae_eq_I D h𝒢₀ hind₀ hτ i j] with ω h1
      rw [h1, mul_comm]
    · refine (condExp_congr_ae ?_).trans (hco (toLpMeas _
        ((jumpIntegrand d ν).toContinuousLinearMap.comp_memLp' ha)
        ((jumpIntegrand d ν).continuous.comp_stronglyMeasurable ham)))
      filter_upwards with ω
      rw [gridJump_eq, mul_comm]

/-- An admissible increment is conditionally orthogonal to every increment `Iᵢ U`. -/
theorem IsAdmissibleIncr.condExp_I_mul {i : Fin n} {ΔM : Ω → ℝ}
    (h : IsAdmissibleIncr D h𝒢₀ hind₀ hτ i ΔM) (hΔM : MemLp ΔM 2 P)
    (U : lpMeas (LevyL2Integrand d ν) ℝ ((𝔇).ℱ i.castSucc) 2 P) :
    P[fun ω => (((𝔇).step i).I U : Ω → ℝ) ω * ΔM ω | (𝔇).ℱ i.castSucc] =ᵐ[P] 0 :=
  ((isLocal_levyL2GridDriversEnl_step D h𝒢₀ hind₀ hτ i).forall_inner_I_eq_zero_iff hΔM).mp
    ((isAdmissibleIncr_iff D h𝒢₀ hind₀ hτ i hΔM h.stronglyMeasurable).mp h).2 U

/-! ### Admissible processes -/

/-- **Admissibility of a process is the martingale and orthogonality condition of the discrete
layer.** A square-integrable adapted `M` is admissible if and only if `M₀ = 0`,
`Eᵢ[Mᵢ₊₁ − Mᵢ] = 0` and `⟪Iᵢ U, Mᵢ₊₁ − Mᵢ⟫ = 0` for every node `i` and every square-integrable
integrand `U` measurable at `tᵢ`. -/
theorem isAdmissible_iff {M : Fin (n + 1) → Ω → ℝ} (hM : ∀ i, MemLp (M i) 2 P)
    (hMm : ∀ i, StronglyMeasurable[(𝔇).ℱ i] (M i)) :
    IsAdmissible D h𝒢₀ hind₀ hτ M ↔ M 0 =ᵐ[P] 0 ∧
      (∀ i : Fin n, P[fun ω => M i.succ ω - M i.castSucc ω | (𝔇).ℱ i.castSucc] =ᵐ[P] 0) ∧
      ∀ (i : Fin n) (U : lpMeas (LevyL2Integrand d ν) ℝ ((𝔇).ℱ i.castSucc) 2 P),
        inner ℝ (((𝔇).step i).I U) ((hM i.succ).toLp _ - (hM i.castSucc).toLp _) = 0 := by
  have e : ∀ i : Fin n, ((hM i.succ).sub (hM i.castSucc)).toLp
      (fun ω => M i.succ ω - M i.castSucc ω) = (hM i.succ).toLp _ - (hM i.castSucc).toLp _ :=
    fun i => MemLp.toLp_sub _ _
  have hm : ∀ i : Fin n, StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ (i + 1))]
      (fun ω => M i.succ ω - M i.castSucc ω) := fun i =>
    (hMm i.succ).sub ((hMm i.castSucc).mono ((𝔇).mono (Fin.castSucc_le_succ i)))
  constructor
  · rintro ⟨-, -, h0, hi⟩
    refine ⟨h0, fun i => ((isAdmissibleIncr_iff D h𝒢₀ hind₀ hτ i
      (ΔM := fun ω => M i.succ ω - M i.castSucc ω) ((hM i.succ).sub (hM i.castSucc)) (hm i)).mp
        (hi i)).1, fun i U => ?_⟩
    rw [← e]
    exact ((isAdmissibleIncr_iff D h𝒢₀ hind₀ hτ i (ΔM := fun ω => M i.succ ω - M i.castSucc ω)
      ((hM i.succ).sub (hM i.castSucc)) (hm i)).mp (hi i)).2 U
  · rintro ⟨h0, hc, ho⟩
    exact ⟨hM, hMm, h0, fun i => (isAdmissibleIncr_iff D h𝒢₀ hind₀ hτ i
      (ΔM := fun ω => M i.succ ω - M i.castSucc ω) ((hM i.succ).sub (hM i.castSucc)) (hm i)).mpr
        ⟨hc i, fun U => by rw [e]; exact ho i U⟩⟩

/-- **The martingale of a grid tuple over the enlarged drivers is admissible.** -/
theorem isAdmissible_of_hGridTuple (Θ : HGridTuple (𝔇)) : IsAdmissible D h𝒢₀ hind₀ hτ Θ.M :=
  (isAdmissible_iff D h𝒢₀ hind₀ hτ Θ.memLp_M Θ.adapted_M).mpr ⟨Θ.M_zero, Θ.M_mart, Θ.M_orth⟩

/-- The increments of an adapted admissible process form a node martingale difference. -/
theorem IsAdmissible.isNodeMartingaleDifference {M : Fin (n + 1) → Ω → ℝ}
    (h : IsAdmissible D h𝒢₀ hind₀ hτ M) (hM : ∀ i, MemLp (M i) 2 P)
    (hMm : ∀ i, StronglyMeasurable[(𝔇).ℱ i] (M i)) :
    IsNodeMartingaleDifference (𝔇).ℱ fun i => (hM i.succ).toLp _ - (hM i.castSucc).toLp _ where
  orth i A hA hAm := by
    have hsub : (hM i.succ).toLp _ - (hM i.castSucc).toLp _
        = ((hM i.succ).sub (hM i.castSucc)).toLp (fun ω => M i.succ ω - M i.castSucc ω) :=
      ((hM i.succ).toLp_sub (hM i.castSucc)).symm
    rw [hsub, inner_toLp_toLp_eq_of_condExp ((𝔇).le_ambient _) hA hAm]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [(h.incr i).condExp_eq_zero] with ω hω
    simp [hω]
  adapted i :=
    ⟨fun ω => M i.succ ω - M i.castSucc ω,
      (hMm i.succ).sub ((hMm i.castSucc).mono ((𝔇).mono (Fin.castSucc_le_succ i))),
      (Lp.coeFn_sub _ _).trans ((hM i.succ).coeFn_toLp.sub (hM i.castSucc).coeFn_toLp)⟩

/-- **The energies of an adapted admissible process increase along the grid**:
`𝔼|Mᵢ|² ≤ 𝔼|M_N|²`. -/
theorem IsAdmissible.integral_sq_le_last {M : Fin (n + 1) → Ω → ℝ}
    (h : IsAdmissible D h𝒢₀ hind₀ hτ M) (hM : ∀ i, MemLp (M i) 2 P)
    (hMm : ∀ i, StronglyMeasurable[(𝔇).ℱ i] (M i)) (i : Fin (n + 1)) :
    ∫ ω, M i ω ^ 2 ∂P ≤ ∫ ω, M (Fin.last n) ω ^ 2 ∂P := by
  have hmd := h.isNodeMartingaleDifference D h𝒢₀ hind₀ hτ hM hMm
  have h0 : (hM 0).toLp (M 0) = 0 :=
    Lp.ext (((hM 0).coeFn_toLp.trans h.zero).trans (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)).symm)
  have hcum : ∀ k : Fin (n + 1), (hM k).toLp (M k)
      = cum (fun j : Fin n => (hM j.succ).toLp _ - (hM j.castSucc).toLp _) k := fun k => by
    rw [cum_telescope (fun k => (hM k).toLp (M k)) k, h0, sub_zero]
  rw [← norm_toLp_sq (hM i), ← norm_toLp_sq (hM (Fin.last n)), hcum, hcum,
    hmd.norm_cum_sq (𝔇).mono, hmd.norm_cum_sq (𝔇).mono]
  exact cum_mono (fun _ => sq_nonneg _) (Fin.le_last i)

end APosteriori
