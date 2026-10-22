/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.JumpDensity
import APosteriori.BrownianCellIdent
import MVFBSDEJ.Law.LpRepresentative

/-!
# The jump component of the cell step is the compensated integral over the cell

Let `D` be a Lévy driver, `𝔽` a filtration containing its joint filtration, independent of its
cell maps and for which its Poisson random measure `N` is a Poisson random measure, and `(s, t]`
a cell with `0 ≤ s < t`. The increment step of the cell over `𝔽`, restricted to the jump
integrands `(0, a)` with `a` a square-integrable `𝔽_s`-measurable random mark profile in
`L²(ν)`, is the compensated integral over the cell:

`I (0, a) = ∫_s^t ∫_E u(e) Ñ(dr, de)`

almost surely, for every representative `u`, measurable for `𝔽_s ⊗ 𝓔`, of `a`. Both sides are
linear in the mark and Lipschitz for the `L²(P ⊗ ν)` distance. On an elementary mark
`∑ₖ aₖ 1_{Aₖ}(ω) 1_{Bₖ}(e)` with `Aₖ ∈ 𝔽_s` and `ν(Bₖ) < ∞` both are
`∑ₖ aₖ 1_{Aₖ} Ñ((s, t] × Bₖ)`: the step sends `A • h` to `A · j h`, and the cell map of `(0, 1_B)`
is the compensated count of `(s, t] × B`. The elementary marks are dense, so the two sides agree.

## Main definitions

* `ElemMark.toLpMeas` — the random mark profile `ω ↦ ∑ₖ aₖ 1_{Aₖ}(ω) [1_{Bₖ}]` of an
  elementary cell mark.

## Main statements

* `ae_eq_of_tendsto_eLpNorm_sub` — two `L²` limits of almost everywhere equal sequences agree.
* `compensatedProfile_indicator` — the compensated integral of `1_B` over a step is the
  compensated count.
* `isCellMark_of_ae_eq` — a measurable representative of a square-integrable random mark profile
  is a cell mark.
* `levyL2StepOver_restrict_jump_I_elem`, `cellComp_elemMark` — both sides on an elementary mark.
* `levyL2StepOver_restrict_jump_I_ae_eq_cellComp` — the jump component of the step on a
  square-integrable random mark profile is the compensated integral of a representative over
  the cell.
* `levyL2StepOver_restrict_jump_I_ae_eq_increment` — the same, as the increment across the cell
  of the compensated integral of the frozen integrand `(r, e) ↦ 1_{(s,t]}(r) u(e)`.
* `levyL2StepOver_I_ae_eq_increment` — the step on an integrand `(z, a)` is the sum of the
  increments across the cell of the Brownian and the compensated integrals.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated
  APosteriori.CoupledFBSDEJ APosteriori.OneStep

universe u v w

/-! ### Helpers -/

section Helpers

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The square of the `L²` seminorm is the lower integral of the squared norm. -/
private theorem eLpNorm_two_sq_eq_lintegral {F : Type*} [NormedAddCommGroup F] (f : α → F) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using h

/-- The squared norm of an `L²` class is the lower integral of the squared norm of any of its
representatives. -/
theorem enorm_sq_Lp_eq {F : Type*} [NormedAddCommGroup F] (f : Lp F 2 μ) {g : α → F}
    (h : ⇑f =ᵐ[μ] g) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  rw [Lp.enorm_def, eLpNorm_congr_ae h, eLpNorm_two_sq_eq_lintegral]

/-- **Two `L²` limits of almost everywhere equal sequences agree.** -/
theorem ae_eq_of_tendsto_eLpNorm_sub {X Y : α → ℝ} {X' Y' : ℕ → α → ℝ}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hX' : ∀ n, AEStronglyMeasurable (X' n) μ) (hXY : ∀ n, X' n =ᵐ[μ] Y' n)
    (h1 : Tendsto (fun n => eLpNorm (X' n - X) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (Y' n - Y) 2 μ) atTop (𝓝 0)) : X =ᵐ[μ] Y := by
  have hle : ∀ n, eLpNorm (X - Y) 2 μ ≤ eLpNorm (X' n - X) 2 μ + eLpNorm (Y' n - Y) 2 μ := by
    intro n
    have hY' : AEStronglyMeasurable (Y' n) μ := (hX' n).congr (hXY n)
    calc eLpNorm (X - Y) 2 μ = eLpNorm ((Y' n - Y) - (X' n - X)) 2 μ := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [hXY n] with ω h
          simp only [Pi.sub_apply, h]
          ring
      _ ≤ eLpNorm (Y' n - Y) 2 μ + eLpNorm (X' n - X) 2 μ :=
          eLpNorm_sub_le (hY'.sub hY) ((hX' n).sub hX) one_le_two
      _ = eLpNorm (X' n - X) 2 μ + eLpNorm (Y' n - Y) 2 μ := add_comm _ _
  have h0 : eLpNorm (X - Y) 2 μ = 0 := by
    refine le_antisymm ?_ zero_le
    have := h1.add h2
    rw [add_zero] at this
    exact ge_of_tendsto' this hle
  filter_upwards [(eLpNorm_eq_zero_iff (hX.sub hY) two_ne_zero).mp h0] with ω hω
  simpa [sub_eq_zero] using hω

end Helpers

/-! ### The compensated integral of an indicator profile -/

section Profile

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

/-- **The compensated integral over a step of the indicator of a mark set of finite intensity is
the compensated count**: `∫_(a,b] ∫ 1_B dÑ = Ñ((a, b] × B)`. -/
theorem compensatedProfile_indicator (N : PoissonRandomMeasure P ν) {B : Set E}
    (hB : MeasurableSet B) (hBν : ν B ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    compensatedProfile N (B.indicator fun _ => (1 : ℝ)) a b
      =ᵐ[P] N.compensated (Set.Ioc a b ×ˢ B) := by
  let G : SimpleProfile E ν :=
    { K := 1
      B := fun _ => B
      B_measurable := fun _ => hB
      B_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      B_finite := fun _ => hBν
      c := fun _ => 1 }
  have hG : G.toFun = B.indicator fun _ => (1 : ℝ) := by
    funext e
    simp [SimpleProfile.toFun, G]
  rw [← hG]
  filter_upwards [compensatedProfile_toFun N G ha hab] with ω hω
  rw [hω]
  simp [SimpleProfile.stepIntegral, G]

end Profile

/-! ### Restriction along a linear isometry of a scalar multiple -/

section SmulConst

variable {Ω : Type u} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H']

/-- Composing the integrand `A • h` with a linear isometry `e` gives `A • e h`. -/
theorem lpMeasCompL_lpMeasSmulConst (e : H' →ₗᵢ[ℝ] H) (h : H')
    (A : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 P) :
    lpMeasCompL P m e (lpMeasSmulConst P m h A) = lpMeasSmulConst P m (e h) A := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_lpMeasCompL e (lpMeasSmulConst P m h A), coeFn_lpMeasSmulConst h A,
    coeFn_lpMeasSmulConst (e h) A] with ω h1 h2 h3
  rw [h1, h2, h3, map_smul]

end SmulConst

/-! ### The random mark profile of an elementary cell mark -/

namespace ElemMark
open MVFBSDEJ APosteriori

variable {Ω : Type u} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure E}
  (g : ElemMark m ν) (hm : m ≤ mΩ)

/-- The class `[1_{Bₖ}] ∈ L²(ν)` of the `k`-th mark set. -/
noncomputable def ind (k : Fin g.K) : Lp ℝ 2 ν :=
  indicatorConstLp 2 (g.measurableSet_B k) (g.measure_B_ne_top k) (1 : ℝ)

include hm in
theorem memLp_coeff (k : Fin g.K) : MemLp (g.coeff k) 2 P :=
  MemLp.of_bound ((g.stronglyMeasurable_coeff k).mono hm).aestronglyMeasurable |g.a k|
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact g.abs_coeff_le k ω)

/-- The random mark profile `ω ↦ ∑ₖ aₖ 1_{Aₖ}(ω) [1_{Bₖ}]` of an elementary cell mark, as a
square-integrable `m`-measurable `L²(ν)`-valued random variable. -/
noncomputable def toLpMeas : @lpMeas Ω (Lp ℝ 2 ν) ℝ _ _ _ m mΩ 2 P :=
  ∑ k, lpMeasSmulConst P m (g.ind k)
    (APosteriori.OneStep.toLpMeas m (g.memLp_coeff hm k) (g.stronglyMeasurable_coeff k))

/-- The random mark profile of an elementary cell mark is `ω ↦ ∑ₖ aₖ 1_{Aₖ}(ω) [1_{Bₖ}]`. -/
theorem coeFn_toLpMeas :
    ((g.toLpMeas hm : @lpMeas Ω (Lp ℝ 2 ν) ℝ _ _ _ m mΩ 2 P) : Ω → Lp ℝ 2 ν)
      =ᵐ[P] fun ω => ∑ k, g.coeff k ω • g.ind k := by
  have h := Lp.coeFn_fun_finsetSum (μ := P) Finset.univ fun k =>
    ((lpMeasSmulConst P m (g.ind k) (APosteriori.OneStep.toLpMeas m (g.memLp_coeff hm k)
      (g.stronglyMeasurable_coeff k)) : @lpMeas Ω (Lp ℝ 2 ν) ℝ _ _ _ m mΩ 2 P)
        : Lp (Lp ℝ 2 ν) 2 P)
  have hk := fun k => coeFn_lpMeasSmulConst (μ := P) (m := m) (g.ind k)
    (APosteriori.OneStep.toLpMeas m (g.memLp_coeff hm k) (g.stronglyMeasurable_coeff k))
  have hc := fun k => (g.memLp_coeff (P := P) hm k).coeFn_toLp
  rw [toLpMeas, Submodule.coe_sum]
  filter_upwards [h, ae_all_iff.2 hk, ae_all_iff.2 hc] with ω h1 h2 h3
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h2 k, coe_toLpMeas, h3 k]

omit mΩ in
/-- For almost every `ω`, the representative of `∑ₖ aₖ 1_{Aₖ}(ω) [1_{Bₖ}]` in `L²(ν)` is the
elementary mark field at `ω`. -/
theorem coeFn_sum_smul_ind (ω : Ω) :
    ⇑(∑ k, g.coeff k ω • g.ind k) =ᵐ[ν] g.toFun ω := by
  have h := Lp.coeFn_fun_finsetSum (μ := ν) Finset.univ fun k => g.coeff k ω • g.ind k
  have hk := fun k => Lp.coeFn_smul (g.coeff k ω) (g.ind k)
  have hi := fun k => indicatorConstLp_coeFn (p := 2) (μ := ν) (hs := g.measurableSet_B k)
    (hμs := g.measure_B_ne_top k) (c := (1 : ℝ))
  filter_upwards [h, ae_all_iff.2 hk, ae_all_iff.2 hi] with e h1 h2 h3
  rw [h1, toFun]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h2 k, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact h3 k

end ElemMark

/-! ### Representatives of random mark profiles -/

section Representative

variable {Ω : Type u} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} {ν : Measure E}

/-- **A measurable representative of a square-integrable random mark profile is a cell mark.**
If `u` is measurable for `m ⊗ 𝓔` and represents, for almost every `ω`, the class `a(ω)` of a
square-integrable `a : Ω → L²(ν)`, then `𝔼 ∫_E u² dν = 𝔼 ‖a‖² < ∞`. -/
theorem isCellMark_of_ae_eq {u : Ω → E → ℝ} (hum : Measurable[m.prod mE] (Function.uncurry u))
    {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P) (hau : ∀ᵐ ω ∂P, ⇑(a ω) =ᵐ[ν] u ω) :
    IsCellMark m P ν u := by
  refine ⟨hum, ?_⟩
  have h : ∫⁻ ω, ∫⁻ e, ‖u ω e‖ₑ ^ 2 ∂ν ∂P = ∫⁻ ω, ‖a ω‖ₑ ^ 2 ∂P :=
    lintegral_congr_ae (by
      filter_upwards [hau] with ω hω
      exact (enorm_sq_Lp_eq (a ω) hω).symm)
  have hlt := lintegral_enorm_sq_lt_top ha
  rw [← h] at hlt
  simpa only [enorm_eq_nnnorm] using hlt

end Representative

/-! ### The jump component of the cell step -/

section Step

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [mE : MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (𝔽 : MeasureTheory.Filtration ℝ mΩ)
  (h𝔽 : ∀ t, D.filtration t ≤ 𝔽 t)
  (hind : ∀ {s t : ℝ}, 0 ≤ s → s < t → ∀ h : LevyL2Integrand d ν,
    Indep (𝔽 s) (MeasurableSpace.comap (levyCellMap D s t h) inferInstance) P)
  (h𝔽N : IsPoissonFiltration D.N 𝔽) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)

/-- **The jump component of the step on an elementary cell mark** is
`∑ₖ aₖ 1_{Aₖ} Ñ((s, t] × Bₖ)`. -/
theorem levyL2StepOver_restrict_jump_I_elem (g : ElemMark (𝔽 s) ν) :
    (((levyL2StepOver D 𝔽 h𝔽 hind hs hst).restrict (jumpIntegrand d ν)).I
        (g.toLpMeas (𝔽.le s)) : Ω → ℝ)
      =ᵐ[P] fun ω => ∑ k, g.coeff k ω * D.N.compensated (Set.Ioc s t ×ˢ g.B k) ω := by
  set S := levyL2StepOver D 𝔽 h𝔽 hind hs hst
  set A : Fin g.K → @lpMeas Ω ℝ ℝ _ _ _ (𝔽 s) mΩ 2 P := fun k =>
    APosteriori.OneStep.toLpMeas (𝔽 s) (g.memLp_coeff (𝔽.le s) k) (g.stronglyMeasurable_coeff k)
  have e1 : (S.restrict (jumpIntegrand d ν)).I (g.toLpMeas (𝔽.le s))
      = ∑ k, S.I (lpMeasSmulConst P (𝔽 s) (jumpIntegrand d ν (g.ind k)) (A k)) := by
    rw [L2IncrementStep.restrict_I, ElemMark.toLpMeas, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [lpMeasCompL_lpMeasSmulConst]
  have hk : ∀ k, (S.I (lpMeasSmulConst P (𝔽 s) (jumpIntegrand d ν (g.ind k)) (A k)) : Ω → ℝ)
      =ᵐ[P] fun ω => g.coeff k ω * D.N.compensated (Set.Ioc s t ×ˢ g.B k) ω := by
    intro k
    have hprof : compensatedProfile D.N (⇑(g.ind k)) s t
        = compensatedProfile D.N ((g.B k).indicator fun _ => (1 : ℝ)) s t :=
      compensatedProfile_congr_ae D.N indicatorConstLp_coeFn s t
    filter_upwards [coeFn_levyL2StepOver_I_lpMeasSmulConst D 𝔽 h𝔽 hind hs hst _ (A k),
      (g.memLp_coeff (P := P) (𝔽.le s) k).coeFn_toLp,
      levyCellMap_jumpIntegrand D s t (g.ind k),
      compensatedProfile_indicator D.N (g.measurableSet_B k) (g.measure_B_ne_top k) hs hst.le]
      with ω h1 h2 h3 h4
    rw [h1, coe_toLpMeas, h2, h3, hprof, h4]
  rw [e1]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun k =>
      S.I (lpMeasSmulConst P (𝔽 s) (jumpIntegrand d ν (g.ind k)) (A k)),
    ae_all_iff.2 hk] with ω h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ => h2 k

include hs hst in
/-- **The compensated integral of an elementary frozen cell mark** is
`∑ₖ aₖ 1_{Aₖ} Ñ((s, t] × Bₖ)`. -/
theorem cellComp_elemMark (g : ElemMark (𝔽 s) ν) :
    cellComp D.N 𝔽 h𝔽N s t g.toFun (g.isCellMark (𝔽.le s)) t
      =ᵐ[P] fun ω => ∑ k, g.coeff k ω * D.N.compensated (Set.Ioc s t ×ˢ g.B k) ω := by
  have hsum := cellComp_finsetSum D.N 𝔽 h𝔽N (s := s) (t := t) Finset.univ
    (u := fun k ω e => g.coeff k ω * (g.B k).indicator (fun _ => (1 : ℝ)) e)
    (fun k => g.isCellMark_term k) (hs.trans_lt hst)
  have hel := fun k => cellComp_elem D.N 𝔽 h𝔽N hs hst (g.stronglyMeasurable_coeff k)
    (g.abs_coeff_le k) (g.measurableSet_B k) (g.measure_B_ne_top k)
  filter_upwards [hsum, ae_all_iff.2 hel] with ω h1 h2
  change cellComp D.N 𝔽 h𝔽N s t
    (fun ω e => ∑ k, g.coeff k ω * (g.B k).indicator (fun _ => (1 : ℝ)) e) _ t ω = _
  rw [h1]
  exact Finset.sum_congr rfl fun k _ => h2 k

include hs hst in
/-- **The jump component of the cell step is the compensated integral over the cell.** For a
cell mark `u` for `𝔽_s` and a square-integrable `𝔽_s`-measurable random mark profile
`a : Ω → L²(ν)` of which `u` is a representative, the increment step of the cell `(s, t]` sends
the jump integrand `(0, a)` to `∫_0^t ∫_E 1_{(s,t]}(r) u(e) Ñ(dr, de)` almost surely. -/
theorem levyL2StepOver_restrict_jump_I_ae_eq_cellComp {u : Ω → E → ℝ}
    (hu : IsCellMark (𝔽 s) P ν u) {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P)
    (ham : StronglyMeasurable[𝔽 s] a) (hau : ∀ᵐ ω ∂P, ⇑(a ω) =ᵐ[ν] u ω) :
    (((levyL2StepOver D 𝔽 h𝔽 hind hs hst).restrict (jumpIntegrand d ν)).I
        (APosteriori.OneStep.toLpMeas (𝔽 s) ha ham) : Ω → ℝ)
      =ᵐ[P] cellComp D.N 𝔽 h𝔽N s t u hu t := by
  set R := ((levyL2StepOver D 𝔽 h𝔽 hind hs hst).restrict (jumpIntegrand d ν)).I with hRdef
  set y := APosteriori.OneStep.toLpMeas (𝔽 s) ha ham with hydef
  obtain ⟨g, hg⟩ := exists_elemMark_tendsto (𝔽.le s) hu
  have herr : Tendsto (fun n => ∫⁻ ω, ∫⁻ e, ‖(g n).toFun ω e - u ω e‖ₑ ^ 2 ∂ν ∂P) atTop
      (𝓝 0) := by
    simpa only [enorm_eq_nnnorm] using hg
  have hy : Tendsto (fun n => (g n).toLpMeas (P := P) (𝔽.le s)) atTop (𝓝 y) := by
    rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine tendsto_zero_of_tendsto_sq ?_
    have heq : ∀ n, eLpNorm (⇑((g n).toLpMeas (P := P) (𝔽.le s) : Lp (Lp ℝ 2 ν) 2 P)
        - ⇑(y : Lp (Lp ℝ 2 ν) 2 P)) 2 P ^ 2
        = ∫⁻ ω, ∫⁻ e, ‖(g n).toFun ω e - u ω e‖ₑ ^ 2 ∂ν ∂P := by
      intro n
      rw [eLpNorm_two_sq_eq_lintegral]
      refine lintegral_congr_ae ?_
      filter_upwards [(g n).coeFn_toLpMeas (P := P) (𝔽.le s), ha.coeFn_toLp, hau]
        with ω h1 h2 h3
      rw [Pi.sub_apply, h1, hydef, coe_toLpMeas, h2]
      refine enorm_sq_Lp_eq _ ?_
      filter_upwards [Lp.coeFn_sub (∑ k, (g n).coeff k ω • (g n).ind k) (a ω),
        (g n).coeFn_sum_smul_ind ω, h3] with e e1 e2 e3
      rw [e1, Pi.sub_apply, e2, e3]
    simp_rw [heq]
    exact herr
  have hR : Tendsto (fun n => R ((g n).toLpMeas (P := P) (𝔽.le s))) atTop (𝓝 (R y)) :=
    (R.continuous.tendsto y).comp hy
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hR
  have ht : 0 < t := hs.trans_lt hst
  have hL : Tendsto (fun n => eLpNorm (cellComp D.N 𝔽 h𝔽N s t (g n).toFun
      ((g n).isCellMark (𝔽.le s)) t - cellComp D.N 𝔽 h𝔽N s t u hu t) 2 P) atTop (𝓝 0) := by
    refine tendsto_zero_of_tendsto_sq ?_
    simp_rw [Brownian.Ito.eLpNorm_sq_eq_lintegral, Pi.sub_apply]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      (fun n => lintegral_sq_cellComp_sub_le D.N 𝔽 h𝔽N _ _ ht)
    have := ENNReal.Tendsto.mul_const hg
      (Or.inr ENNReal.ofReal_ne_top : (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal t ≠ ⊤)
    rwa [zero_mul] at this
  refine (ae_eq_of_tendsto_eLpNorm_sub
    (X' := fun n => cellComp D.N 𝔽 h𝔽N s t (g n).toFun ((g n).isCellMark (𝔽.le s)) t)
    (Y' := fun n => ⇑(R ((g n).toLpMeas (P := P) (𝔽.le s))))
    (stochasticIntegral_memLp D.N 𝔽 h𝔽N _ _ _ _ t).aestronglyMeasurable
    (Lp.aestronglyMeasurable _)
    (fun n => (stochasticIntegral_memLp D.N 𝔽 h𝔽N _ _ _ _ t).aestronglyMeasurable)
    (fun n => (cellComp_elemMark D 𝔽 h𝔽N hs hst (g n)).trans
      (levyL2StepOver_restrict_jump_I_elem D 𝔽 h𝔽 hind hs hst (g n)).symm) hL hR).symm

include hs hst in
/-- **The jump component of the cell step is the increment of the compensated integral.** For a
square-integrable `𝔽_s`-measurable random mark profile `a : Ω → L²(ν)` and a representative
`u` of it measurable for `𝔽_s ⊗ 𝓔`, the increment step of the cell `(s, t]` sends
`(0, a)` to the increment across `(s, t]` of `r ↦ ∫_0^r ∫_E 1_{(s,t]} u dÑ` almost surely. -/
theorem levyL2StepOver_restrict_jump_I_ae_eq_increment {u : Ω → E → ℝ}
    (hum : Measurable[(𝔽 s).prod mE] (Function.uncurry u)) {a : Ω → Lp ℝ 2 ν}
    (ha : MemLp a 2 P) (ham : StronglyMeasurable[𝔽 s] a) (hau : ∀ᵐ ω ∂P, ⇑(a ω) =ᵐ[ν] u ω)
    (hm : Measurable fun p : Ω × ℝ × E => frozenMark s t u p.1 p.2.1 p.2.2)
    (hp : Probability.MarkedProgressivelyMeasurable 𝔽 (frozenMark s t u))
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖frozenMark s t u ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) :
    (((levyL2StepOver D 𝔽 h𝔽 hind hs hst).restrict (jumpIntegrand d ν)).I
        (APosteriori.OneStep.toLpMeas (𝔽 s) ha ham) : Ω → ℝ)
      =ᵐ[P] fun ω => stochasticIntegral D.N 𝔽 h𝔽N (frozenMark s t u) hm hp hq t ω
        - stochasticIntegral D.N 𝔽 h𝔽N (frozenMark s t u) hm hp hq s ω := by
  have hu : IsCellMark (𝔽 s) P ν u := isCellMark_of_ae_eq hum ha hau
  filter_upwards [levyL2StepOver_restrict_jump_I_ae_eq_cellComp D 𝔽 h𝔽 hind h𝔽N hs hst hu ha ham
    hau, cellComp_start D.N 𝔽 h𝔽N (t := t) hs hu] with ω h1 h2
  rw [h1, stochasticIntegral_frozenMark_eq_cellComp D.N 𝔽 h𝔽N hu,
    stochasticIntegral_frozenMark_eq_cellComp D.N 𝔽 h𝔽N hu, h2, Pi.zero_apply, sub_zero]

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
/-- An integrand `(z, a)` is the sum of its Brownian part `(z, 0)` and its jump part `(0, a)`. -/
theorem toLpMeas_levyL2Integrand_eq_add {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : MemLp z 2 P)
    (hzm : StronglyMeasurable[𝔽 s] z) {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P)
    (ham : StronglyMeasurable[𝔽 s] a)
    (hU : MemLp (fun ω => (WithLp.toLp 2 (z ω, a ω) : LevyL2Integrand d ν)) 2 P)
    (hUm : StronglyMeasurable[𝔽 s] fun ω => (WithLp.toLp 2 (z ω, a ω) : LevyL2Integrand d ν)) :
    APosteriori.OneStep.toLpMeas (𝔽 s) hU hUm
      = lpMeasCompL P (𝔽 s) (brownianIntegrand d ν) (APosteriori.OneStep.toLpMeas (𝔽 s) hz hzm)
        + lpMeasCompL P (𝔽 s) (jumpIntegrand d ν) (APosteriori.OneStep.toLpMeas (𝔽 s) ha ham) := by
  refine Subtype.ext (Lp.ext ?_)
  rw [Submodule.coe_add]
  filter_upwards [hU.coeFn_toLp, Lp.coeFn_add
      (lpMeasCompL P (𝔽 s) (brownianIntegrand d ν) (APosteriori.OneStep.toLpMeas (𝔽 s) hz hzm)
        : Lp (LevyL2Integrand d ν) 2 P)
      (lpMeasCompL P (𝔽 s) (jumpIntegrand d ν) (APosteriori.OneStep.toLpMeas (𝔽 s) ha ham)
        : Lp (LevyL2Integrand d ν) 2 P),
    coeFn_lpMeasCompL (brownianIntegrand d ν) (APosteriori.OneStep.toLpMeas (𝔽 s) hz hzm),
    coeFn_lpMeasCompL (jumpIntegrand d ν) (APosteriori.OneStep.toLpMeas (𝔽 s) ha ham),
    hz.coeFn_toLp, ha.coeFn_toLp] with ω h1 h2 h3 h4 h5 h6
  rw [coe_toLpMeas, h1, h2, Pi.add_apply, h3, h4, coe_toLpMeas, coe_toLpMeas, h5, h6,
    brownianIntegrand_apply, jumpIntegrand_apply, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero,
    zero_add]

include hs hst in
/-- **The cell step is the sum of the Brownian and the compensated integrals over the cell.** For
a square-integrable `𝔽_s`-measurable row `z`, a square-integrable `𝔽_s`-measurable random mark
profile `a : Ω → L²(ν)` and a representative `u` of it measurable for `𝔽_s ⊗ 𝓔`, the increment
step of the cell `(s, t]` over `𝔽` sends the integrand `(z, a)` to
`∫_s^t z · dW + ∫_s^t ∫_E u(e) Ñ(dr, de)`, the increments across `(s, t]` of the multidimensional
Itô integral of `r ↦ 1_{(s,t]}(r) z` and of the compensated integral of
`(r, e) ↦ 1_{(s,t]}(r) u(e)`, almost surely. -/
theorem levyL2StepOver_I_ae_eq_increment (h𝔽W : ∀ j, Brownian.IsBrownianFiltration (D.W.W j) 𝔽)
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : MemLp z 2 P) (hzm : StronglyMeasurable[𝔽 s] z)
    {u : Ω → E → ℝ} (hum : Measurable[(𝔽 s).prod mE] (Function.uncurry u))
    {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P) (ham : StronglyMeasurable[𝔽 s] a)
    (hau : ∀ᵐ ω ∂P, ⇑(a ω) =ᵐ[ν] u ω)
    (hU : MemLp (fun ω => (WithLp.toLp 2 (z ω, a ω) : LevyL2Integrand d ν)) 2 P)
    (hUm : StronglyMeasurable[𝔽 s] fun ω => (WithLp.toLp 2 (z ω, a ω) : LevyL2Integrand d ν))
    (hmW : ∀ j, Measurable (Function.uncurry fun ω r => frozenCellVec s t (fun ω j => z ω j) r ω j))
    (hpW : ∀ j, Probability.ProgressivelyMeasurable 𝔽
      fun ω r => frozenCellVec s t (fun ω j => z ω j) r ω j)
    (hqW : ∀ j, ∀ T, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T,
      (‖frozenCellVec s t (fun ω j => z ω j) r ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hmN : Measurable fun p : Ω × ℝ × E => frozenMark s t u p.1 p.2.1 p.2.2)
    (hpN : Probability.MarkedProgressivelyMeasurable 𝔽 (frozenMark s t u))
    (hqN : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖frozenMark s t u ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) :
    ((levyL2StepOver D 𝔽 h𝔽 hind hs hst).I (APosteriori.OneStep.toLpMeas (𝔽 s) hU hUm)
      : Ω → ℝ)
      =ᵐ[P] fun ω => (Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W 𝔽 h𝔽W
            (frozenCellVec s t fun ω j => z ω j) hmW hpW hqW t ω
          - Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W 𝔽 h𝔽W
            (frozenCellVec s t fun ω j => z ω j) hmW hpW hqW s ω)
        + (stochasticIntegral D.N 𝔽 h𝔽N (frozenMark s t u) hmN hpN hqN t ω
          - stochasticIntegral D.N 𝔽 h𝔽N (frozenMark s t u) hmN hpN hqN s ω) := by
  have hzj : ∀ j, MemLp (fun ω => z ω j) 2 P := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hz
  have hzja : ∀ j, StronglyMeasurable[𝔽 s] fun ω => z ω j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
      hzm
  rw [toLpMeas_levyL2Integrand_eq_add 𝔽 hz hzm ha ham hU hUm, map_add]
  filter_upwards [Lp.coeFn_add ((levyL2StepOver D 𝔽 h𝔽 hind hs hst).I
      (lpMeasCompL P (𝔽 s) (brownianIntegrand d ν) (APosteriori.OneStep.toLpMeas (𝔽 s) hz hzm)))
      ((levyL2StepOver D 𝔽 h𝔽 hind hs hst).I
        (lpMeasCompL P (𝔽 s) (jumpIntegrand d ν) (APosteriori.OneStep.toLpMeas (𝔽 s) ha ham))),
    levyL2StepOver_I_brownianIntegrand D 𝔽 h𝔽 hind hs hst
      (APosteriori.OneStep.toLpMeas (𝔽 s) hz hzm), hz.coeFn_toLp,
    multidimStochasticIntegral_frozenCell_sub D.W 𝔽 h𝔽W hs hst hzj hzja hmW hpW hqW,
    levyL2StepOver_restrict_jump_I_ae_eq_increment D 𝔽 h𝔽 hind h𝔽N hs hst hum ha ham hau hmN
      hpN hqN] with ω h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h4]
  change _ + ((levyL2StepOver D 𝔽 h𝔽 hind hs hst).restrict (jumpIntegrand d ν)).I
    (APosteriori.OneStep.toLpMeas (𝔽 s) ha ham) ω = _
  rw [h5, coe_toLpMeas]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h3]

end Step

end APosteriori
