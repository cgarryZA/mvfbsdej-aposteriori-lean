/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.Lemma34
import Dissertation.Aposteriori.BenchmarkSineValue
import LevyStochCalc.Poisson.CompensatedProfileRaw

/-!
# The conditional-expectation identities of the backward scheme

Over the grid drivers of the enlarged filtration `ℱ = enlJoint 𝒢₀ D h𝒢₀` of a Lévy driver along
the uniform grid `tᵢ = iτ`, write `Eᵢ[·] = 𝔼[· | ℱ_{tᵢ}]`. A backward half solving the scheme,

`Yᵢ₊₁ = Yᵢ − τ fᵢ + Zᵢ · ΔWᵢ + ∫ Uᵢ ΔÑᵢ + ΔMᵢ`,

with `(Zᵢ, Uᵢ) ∈ ℝᵈ × L²(ν)` and an admissible martingale `M`, satisfies

`Yᵢ = Eᵢ[Yᵢ₊₁] + τ fᵢ`,   `Zᵢ = τ⁻¹ Eᵢ[Yᵢ₊₁ ΔWᵢ]`,   `Eᵢ[Yᵢ₊₁ ∫ a ΔÑᵢ] = τ ∫ Uᵢ a dν`

for every square-integrable random mark profile `a` measurable at `tᵢ`. The centred part
`Yᵢ₊₁ − (Yᵢ − τ fᵢ)` is the decomposition of Lemma 3.4 with coefficient `(Zᵢ, Uᵢ)` and remainder
`ΔMᵢ`, and the node-measurable part `Yᵢ − τ fᵢ` pairs to zero with the centred increments.

When the Lévy measure is a single atom, `ν = λ δ_{e₀}` with `λ > 0`, every class of `L²(ν)` is
almost everywhere its average, the constant profile `a = 1` integrates to the compensated count
`ΔÑᵢ = N((tᵢ, tᵢ₊₁] × E) − τ ν(E)`, and the weak identity becomes

`Uᵢ = (τ ν(E))⁻¹ Eᵢ[Yᵢ₊₁ ΔÑᵢ]`.

## Main statements

* `HBackwardData.IsScheme.isKWDecomp` — the centred part of the backward relation is a
  decomposition of Lemma 3.4.
* `HBackwardData.IsScheme.condExp_Y_succ_mul_gridDW`, `HBackwardData.IsScheme.Z_ae_eq` —
  `Zᵢ = τ⁻¹ Eᵢ[Yᵢ₊₁ ΔWᵢ]`, coordinatewise.
* `HBackwardData.IsScheme.condExp_Y_succ_mul_gridJump` — `Eᵢ[Yᵢ₊₁ ∫ a ΔÑᵢ] = τ ∫ Uᵢ a dν`.
* `ae_eq_average_of_eq_smul_dirac` — a class of `L²(λ δ_{e₀})` is almost everywhere its average.
* `HBackwardData.IsScheme.U_ae_eq_of_eq_smul_dirac` — `Uᵢ = (τ ν(E))⁻¹ Eᵢ[Yᵢ₊₁ ΔÑᵢ]` for a single
  atom.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Dissertation.Aposteriori

open LevyStochCalc LevyStochCalc.Driver Dissertation.CoupledFBSDEJ Dissertation.OneStep
  Dissertation.WellPosedness.Enlarged

/-! ### A single atom -/

section Atom

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}

/-- **A class of `L²(λ δ_{e₀})` is almost everywhere its average**: for `ν = λ δ_{e₀}` with
`λ > 0`, `u = λ⁻¹ ∫ u dν` almost everywhere. -/
theorem ae_eq_average_of_eq_smul_dirac {e₀ : E} {lam : ℝ≥0} (hlam : 0 < lam)
    (hν : ν = lam • Measure.dirac e₀) (u : Lp ℝ 2 ν) :
    ∀ᵐ e ∂ν, (u : E → ℝ) e = (lam : ℝ)⁻¹ * ∫ e, (u : E → ℝ) e ∂ν := by
  set v := (Lp.aestronglyMeasurable u).mk (u : E → ℝ)
  have hv : (u : E → ℝ) =ᵐ[ν] v := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hvm : StronglyMeasurable v := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk
  have hint : ∫ e, (u : E → ℝ) e ∂ν = lam * v e₀ := by
    rw [integral_congr_ae hv, hν, integral_smul_nnreal_measure, integral_dirac' _ _ hvm,
      NNReal.smul_def, smul_eq_mul]
  have hconst : ∀ᵐ e ∂ν, v e = v e₀ := by
    rw [hν]
    refine Measure.ae_smul_measure ?_ lam
    exact (ae_dirac_iff (hvm.measurable (measurableSet_singleton (v e₀)))).mpr rfl
  filter_upwards [hv, hconst] with e h1 h2
  rw [h1, h2, hint, ← mul_assoc, inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hlam.ne'), one_mul]

end Atom

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [SigmaFinite ν] {d : ℕ} {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {τ : ℝ} {hτ : 0 < τ} {n : ℕ}

local notation "𝔇" => levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ n

/-- A node-measurable square-integrable factor pairs to zero with a conditionally centred
square-integrable variable: `E[A X | m] = A E[X | m] = 0`. -/
theorem condExp_mul_eq_zero_of_condExp_eq_zero {m : MeasurableSpace Ω} {A X : Ω → ℝ}
    (hAm : StronglyMeasurable[m] A) (hA : MemLp A 2 P) (hX : MemLp X 2 P)
    (hX0 : P[X | m] =ᵐ[P] 0) : P[fun ω => A ω * X ω | m] =ᵐ[P] 0 := by
  change P[A * X | m] =ᵐ[P] 0
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hAm (hA.integrable_mul hX)
    (hX.integrable one_le_two), hX0] with ω h1 h2
  rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]

/-- **The centred part of the backward relation is a decomposition of Lemma 3.4**:
`Yᵢ₊₁ − (Yᵢ − τ fᵢ) = Zᵢ · ΔWᵢ + ∫ Uᵢ ΔÑᵢ + ΔMᵢ` with the coefficient `(Zᵢ, Uᵢ)` of the scheme and
the admissible martingale increment `ΔMᵢ = Mᵢ₊₁ − Mᵢ`. -/
theorem _root_.Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme.isKWDecomp
    {B : HBackwardData (𝔇)} (hB : B.IsScheme) (i : Fin n) :
    IsKWDecomp D h𝒢₀ hind₀ hτ i (fun ω => B.Y i.succ ω - (B.Y i.castSucc ω - τ * B.f i ω))
      (fun ω => (B.Z i ω).fst) (fun ω => (B.Z i ω).snd)
      (fun ω => B.M i.succ ω - B.M i.castSucc ω) := by
  set pf := WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)
  set ps := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)
  have hZ : MemLp (fun ω => (B.Z i ω).fst) 2 P := pf.comp_memLp' (B.memLp_Z i)
  have hZm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] fun ω => (B.Z i ω).fst :=
    pf.continuous.comp_stronglyMeasurable (B.adapted_Z i)
  have hU : MemLp (fun ω => (B.Z i ω).snd) 2 P := ps.comp_memLp' (B.memLp_Z i)
  have hUm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] fun ω => (B.Z i ω).snd :=
    ps.continuous.comp_stronglyMeasurable (B.adapted_Z i)
  have hadm := (isAdmissible_of_hGridTuple D h𝒢₀ hind₀ hτ
    (HGridTuple.ofHalves HForwardData.zero B)).incr i
  refine
    { memLp_Z := hZ
      measurable_Z := hZm
      memLp_U := hU
      measurable_U := hUm
      memLp_ΔM := (B.memLp_M _).sub (B.memLp_M _)
      measurable_ΔM := (B.adapted_M i.succ).sub
        ((B.adapted_M i.castSucc).mono ((𝔇).mono (Fin.castSucc_le_succ i)))
      admissible := hadm
      ae_eq := ?_ }
  have e : toLpMeas ((𝔇).ℱ i.castSucc) (memLp_pair hZ hU) (stronglyMeasurable_pair hZm hUm)
      = B.Zv i := toLpMeas_congr _ _ _ _ _ (Filter.Eventually.of_forall fun ω => rfl)
  have hdec := gridStep_pair_ae_eq D h𝒢₀ hind₀ hτ i hZ hZm hU hUm
  rw [e] at hdec
  filter_upwards [hB.backward i, ((𝔇).step i).coeFn_I_ae_eq_incrFun (B.Zv i), hdec]
    with ω h1 h2 h3
  rw [h1, ← h2, h3, levyL2GridDriversEnl_τ]
  ring

/-- The node-measurable part `Yᵢ − τ fᵢ` of the backward relation is square integrable. -/
theorem _root_.Dissertation.CoupledFBSDEJ.HBackwardData.memLp_node (B : HBackwardData (𝔇))
    (i : Fin n) : MemLp (fun ω => B.Y i.castSucc ω - τ * B.f i ω) 2 P :=
  (B.memLp_Y _).sub ((B.memLp_f i).const_mul τ)

/-- The node-measurable part `Yᵢ − τ fᵢ` of the backward relation is measurable at `tᵢ`. -/
theorem _root_.Dissertation.CoupledFBSDEJ.HBackwardData.stronglyMeasurable_node
    (B : HBackwardData (𝔇)) (i : Fin n) :
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
      (fun ω => B.Y i.castSucc ω - τ * B.f i ω) :=
  (B.adapted_Y _).sub ((B.adapted_f i).const_mul τ)

/-- **`Eᵢ[Yᵢ₊₁ ΔWᵢʲ] = τ Zᵢⱼ`.** -/
theorem _root_.Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme.condExp_Y_succ_mul_gridDW
    {B : HBackwardData (𝔇)} (hB : B.IsScheme) (i : Fin n) (j : Fin d) :
    P[fun ω => B.Y i.succ ω * gridDW D τ i j ω | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
      =ᵐ[P] fun ω => τ * (B.Z i ω).fst j := by
  have hA := B.memLp_node i
  have hR : MemLp (fun ω => B.Y i.succ ω - (B.Y i.castSucc ω - τ * B.f i ω)) 2 P :=
    (B.memLp_Y _).sub hA
  have hW : MemLp (gridDW D τ i j) 2 P :=
    (Lp.memLp _).ae_eq (gridDW_ae_eq_I D h𝒢₀ hind₀ hτ i j).symm
  have h1 := (hB.isKWDecomp i).condExp_mul_gridDW hR j
  have h2 := condExp_mul_eq_zero_of_condExp_eq_zero (B.stronglyMeasurable_node i) hA hW
    (condExp_gridDW D h𝒢₀ hind₀ hτ i j)
  have e : (fun ω => B.Y i.succ ω * gridDW D τ i j ω)
      = (fun ω => (B.Y i.succ ω - (B.Y i.castSucc ω - τ * B.f i ω)) * gridDW D τ i j ω)
        + fun ω => (B.Y i.castSucc ω - τ * B.f i ω) * gridDW D τ i j ω := by
    funext ω
    rw [Pi.add_apply]
    ring
  rw [e]
  filter_upwards [condExp_add (m := enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i))
    (f := fun ω => (B.Y i.succ ω - (B.Y i.castSucc ω - τ * B.f i ω)) * gridDW D τ i j ω)
    (g := fun ω => (B.Y i.castSucc ω - τ * B.f i ω) * gridDW D τ i j ω)
    (hR.integrable_mul hW) (hA.integrable_mul hW), h1, h2] with ω h3 h4 h5
  rw [h3, Pi.add_apply, h4, h5, Pi.zero_apply, add_zero]

/-- **`Zᵢ = τ⁻¹ Eᵢ[Yᵢ₊₁ ΔWᵢ]`**, coordinatewise. -/
theorem _root_.Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme.Z_ae_eq
    {B : HBackwardData (𝔇)} (hB : B.IsScheme) (i : Fin n) (j : Fin d) :
    (fun ω => (B.Z i ω).fst j) =ᵐ[P] fun ω => τ⁻¹ *
      P[fun ω => B.Y i.succ ω * gridDW D τ i j ω | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] ω := by
  filter_upwards [hB.condExp_Y_succ_mul_gridDW i j] with ω hω
  rw [hω, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]

/-- **`Eᵢ[Yᵢ₊₁ ∫ a ΔÑᵢ] = τ ∫ Uᵢ a dν`** for every square-integrable random mark profile `a`
measurable at `tᵢ`. -/
theorem _root_.Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme.condExp_Y_succ_mul_gridJump
    {B : HBackwardData (𝔇)} (hB : B.IsScheme) (i : Fin n) {a : Ω → Lp ℝ 2 ν}
    (ha : MemLp a 2 P) (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a) :
    P[fun ω => B.Y i.succ ω * gridJump D h𝒢₀ hind₀ hτ i ha ham ω
        | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
      =ᵐ[P] fun ω => τ * ∫ e, ((B.Z i ω).snd : E → ℝ) e * (a ω : E → ℝ) e ∂ν := by
  have hA := B.memLp_node i
  have hR : MemLp (fun ω => B.Y i.succ ω - (B.Y i.castSucc ω - τ * B.f i ω)) 2 P :=
    (B.memLp_Y _).sub hA
  have hJ : MemLp (gridJump D h𝒢₀ hind₀ hτ i ha ham) 2 P := Lp.memLp _
  have h1 := (hB.isKWDecomp i).condExp_mul_gridJump hR ha ham
  have h2 := condExp_mul_eq_zero_of_condExp_eq_zero (B.stronglyMeasurable_node i) hA hJ
    (condExp_gridJump D h𝒢₀ hind₀ hτ i ha ham)
  have e : (fun ω => B.Y i.succ ω * gridJump D h𝒢₀ hind₀ hτ i ha ham ω)
      = (fun ω => (B.Y i.succ ω - (B.Y i.castSucc ω - τ * B.f i ω))
          * gridJump D h𝒢₀ hind₀ hτ i ha ham ω)
        + fun ω => (B.Y i.castSucc ω - τ * B.f i ω) * gridJump D h𝒢₀ hind₀ hτ i ha ham ω := by
    funext ω
    rw [Pi.add_apply]
    ring
  rw [e]
  filter_upwards [condExp_add (m := enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i))
    (f := fun ω => (B.Y i.succ ω - (B.Y i.castSucc ω - τ * B.f i ω))
      * gridJump D h𝒢₀ hind₀ hτ i ha ham ω)
    (g := fun ω => (B.Y i.castSucc ω - τ * B.f i ω) * gridJump D h𝒢₀ hind₀ hτ i ha ham ω)
    (hR.integrable_mul hJ) (hA.integrable_mul hJ), h1, h2] with ω h3 h4 h5
  rw [h3, Pi.add_apply, h4, h5, Pi.zero_apply, add_zero]

/-- For a single atom `ν = λ δ_{e₀}`, the compensated integral of the constant profile `1` over
the cell `(tᵢ, tᵢ₊₁]` is the compensated count `N((tᵢ, tᵢ₊₁] × E) − τ ν(E)`. -/
theorem gridJump_one_ae_eq [IsFiniteMeasure ν] (i : Fin n)
    (ha : MemLp (Set.univ.indicator fun _ : Ω => (memLp_const (μ := ν) (p := 2) (1 : ℝ)).toLp
      (fun _ : E => (1 : ℝ))) 2 P)
    (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
      (Set.univ.indicator fun _ : Ω => (memLp_const (μ := ν) (p := 2) (1 : ℝ)).toLp
        (fun _ : E => (1 : ℝ)))) :
    gridJump D h𝒢₀ hind₀ hτ i ha ham =ᵐ[P] fun ω =>
      (D.N.N ω (Set.Ioc (gridNode τ i) (gridNode τ (i + 1)) ×ˢ Set.univ)).toReal
        - τ * (ν Set.univ).toReal := by
  have h1 := gridJump_indicator_ae_eq D h𝒢₀ hind₀ hτ i MeasurableSet.univ
    ((memLp_const (μ := ν) (p := 2) (1 : ℝ)).toLp (fun _ : E => (1 : ℝ))) ha ham
  have h2 := Poisson.compensatedProfile_ae_eq_integral_sub D.N (f := fun _ : E => (1 : ℝ))
    (integrable_const 1) (memLp_const 1) (gridNode_nonneg hτ.le i)
    (gridNode_lt_succ hτ i).le
  have hb : gridNode τ ((i : ℕ) + 1) - gridNode τ i = τ := by
    simp only [gridNode]
    push_cast
    ring
  filter_upwards [h1, h2] with ω h3 h4
  rw [h3, Set.indicator_univ, Poisson.compensatedProfile_congr_ae D.N
    (memLp_const (μ := ν) (p := 2) (1 : ℝ)).coeFn_toLp, h4.2]
  simp only [integral_const, smul_eq_mul, mul_one, hb, Measure.real_def,
    Measure.restrict_apply_univ]

/-- **`Uᵢ = (τ ν(E))⁻¹ Eᵢ[Yᵢ₊₁ ΔÑᵢ]` for a single atom.** If `ν = λ δ_{e₀}` with `λ > 0`, then
almost surely `Uᵢ = (τ ν(E))⁻¹ Eᵢ[Yᵢ₊₁ ΔÑᵢ]` `ν`-almost everywhere, with the compensated count
`ΔÑᵢ = N((tᵢ, tᵢ₊₁] × E) − τ ν(E)`. -/
theorem _root_.Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme.U_ae_eq_of_eq_smul_dirac
    {B : HBackwardData (𝔇)} (hB : B.IsScheme) (i : Fin n) {e₀ : E} {lam : ℝ≥0}
    (hlam : 0 < lam) (hν : ν = lam • Measure.dirac e₀) :
    ∀ᵐ ω ∂P, ∀ᵐ e ∂ν, ((B.Z i ω).snd : E → ℝ) e = (τ * (ν Set.univ).toReal)⁻¹ *
      P[fun ω => B.Y i.succ ω * ((D.N.N ω (Set.Ioc (gridNode τ i) (gridNode τ (i + 1))
        ×ˢ Set.univ)).toReal - τ * (ν Set.univ).toReal) | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] ω := by
  haveI : IsFiniteMeasure ν := hν ▸ inferInstance
  have hνE : (ν Set.univ).toReal = lam := by
    rw [hν, Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
      ENNReal.coe_toReal]
  set one := (memLp_const (μ := ν) (p := 2) (1 : ℝ)).toLp (fun _ : E => (1 : ℝ))
  have ha : MemLp (Set.univ.indicator fun _ : Ω => one) 2 P := by
    rw [Set.indicator_univ]
    exact memLp_const one
  have ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
      (Set.univ.indicator fun _ : Ω => one) := by
    rw [Set.indicator_univ]
    exact stronglyMeasurable_const
  have hw := hB.condExp_Y_succ_mul_gridJump i ha ham
  have hJ := gridJump_one_ae_eq (D := D) (hind₀ := hind₀) (hτ := hτ) i ha ham
  have hc : P[fun ω => B.Y i.succ ω * gridJump D h𝒢₀ hind₀ hτ i ha ham ω
        | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
      =ᵐ[P] P[fun ω => B.Y i.succ ω * ((D.N.N ω (Set.Ioc (gridNode τ i) (gridNode τ (i + 1))
        ×ˢ Set.univ)).toReal - τ * (ν Set.univ).toReal) | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] :=
    condExp_congr_ae (hJ.mono fun ω hω => by simp only [hω])
  have hone : ∀ ω, ∫ e, ((B.Z i ω).snd : E → ℝ) e
      * ((Set.univ.indicator (fun _ : Ω => one) ω : Lp ℝ 2 ν) : E → ℝ) e ∂ν
      = ∫ e, ((B.Z i ω).snd : E → ℝ) e ∂ν := fun ω => by
    rw [Set.indicator_univ]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (μ := ν) (p := 2) (1 : ℝ)).coeFn_toLp] with e he
    rw [he, mul_one]
  filter_upwards [hc, hw] with ω h1 h2
  filter_upwards [ae_eq_average_of_eq_smul_dirac hlam hν (B.Z i ω).snd] with e he
  have hl : (lam : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hlam.ne'
  have hτ0 := hτ.ne'
  rw [← h1, h2, hone, he, hνE]
  field_simp

end Dissertation.Aposteriori
