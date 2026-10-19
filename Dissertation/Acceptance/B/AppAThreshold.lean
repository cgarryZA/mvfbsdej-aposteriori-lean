/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.AppAThreshold
import Dissertation.Acceptance.B.Sec3
import Dissertation.Aposteriori.HVecExistence

/-!
# Appendix A.3 of the a-posteriori paper: proof for the threshold of Proposition 3.7

The two-source form of Proposition 3.5 holds with the threshold
`τ_stab = meshOfData (10 L²) T ‖G‖ c_G α β₁ β₂` and the constant
`C_stab = constOfData (10 L²) T ‖G‖ c_G α β₁ β₂` at the rank case `m ≤ n`, as in
`Dissertation.Acceptance.B.prop_pert`. For any functions `τ_stab, C_stab` for which it holds, the
levels `(1 − λ) C_lin + λ C`, `λ ∈ [0, 1]`, of the homotopy satisfy (2.3) and Assumptions 2.2–2.5
with the constants `L' = max(L, β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`, `min(1, α)`, `β₁, β₂` and the matrix `G`,
and Convention 3.1 with `L'`, so below `τ*_stab = τ_stab(L', …, min(1, α), …)` every level is
stable between sources with the constant `max(C_stab(L', …), 0)`, and the continuation gives an
exact discrete solution below `τ_wp ≤ τ*_stab`.

## Main statements

* `Dissertation.Acceptance.B.dataSq_sub_eq` — the data `E|δX₀|² + E|ζ|² + 𝒫` of the difference
  of two perturbation data, written out.
* `Dissertation.Acceptance.B.twoSourceStability_meshOfData` — the two-source form of
  Proposition 3.5 at the explicit threshold and constant.
* `Dissertation.Acceptance.B.standing_interp` — (2.3), Assumption 2.3 with `L'` and
  Assumption 2.5 with `min(1, α)` along the homotopy.
* `Dissertation.Acceptance.B.originValues_interp` — the origin values of Assumption 2.2 along the
  homotopy.
* `Dissertation.Acceptance.B.assumption22_initial` — Assumption 2.2 for the initial value of a
  tuple.
* `Dissertation.Acceptance.B.app_wp_tau_wp` — Proposition 3.7 with `τ₀ = τ_wp`.
-/

open MeasureTheory ProbabilityTheory Dissertation.WellPosedness.System
  Dissertation.WellPosedness.Spec Dissertation.WellPosedness.Enlarged

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori Dissertation.Aposteriori.Spec
  LevyStochCalc.Driver

universe u v w

/-- The data `E|δX₀|² + E|ζ|² + 𝒫` of two tuples and the difference `q − p` of two perturbation
data, written out. -/
theorem dataSq_sub_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Type*} [MeasurableSpace E] {ν : Measure E} {N d : ℕ}
    {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))} {n m : ℕ}
    (Θ Θ' : HVecTuple D n m) (p q : HVecPert D n m) :
    Θ.dataSq Θ' (q - p)
      = ∑ a, ∫ ω, ((Θ.fwd a).X 0 ω - (Θ'.fwd a).X 0 ω) ^ 2 ∂μ
        + ∑ c, ∫ ω, ((q.bwd c).ζ ω - (p.bwd c).ζ ω) ^ 2 ∂μ
        + ∑ i, D.τ * (∑ a, ∫ ω, ((q.fwd a).χ i ω - (p.fwd a).χ i ω) ^ 2 ∂μ
          + ∑ a, ∫ ω, ‖(q.fwd a).γ i ω - (p.fwd a).γ i ω‖ ^ 2 ∂μ
          + ∑ c, ∫ ω, ((q.bwd c).φ i ω - (p.bwd c).φ i ω) ^ 2 ∂μ) := by
  have hX0 : Θ.eX Θ' 0 = ∑ a, ∫ ω, ((Θ.fwd a).X 0 ω - (Θ'.fwd a).X 0 ω) ^ 2 ∂μ :=
    Finset.sum_congr rfl fun a _ => HGridTuple.norm_dX_sq _ _ 0
  have hζ : (q - p).pζ = ∑ c, ∫ ω, ((q.bwd c).ζ ω - (p.bwd c).ζ ω) ^ 2 ∂μ :=
    Finset.sum_congr rfl fun c _ => Dissertation.OneStep.norm_toLp_sq _
  have hχ : ∀ i, (q - p).pχ i = ∑ a, ∫ ω, ((q.fwd a).χ i ω - (p.fwd a).χ i ω) ^ 2 ∂μ :=
    fun i => Finset.sum_congr rfl fun a _ => Dissertation.OneStep.norm_toLp_sq _
  have hφ : ∀ i, (q - p).pφ i = ∑ c, ∫ ω, ((q.bwd c).φ i ω - (p.bwd c).φ i ω) ^ 2 ∂μ :=
    fun i => Finset.sum_congr rfl fun c _ => Dissertation.OneStep.norm_toLp_sq _
  unfold HVecTuple.dataSq HVecPert.normSq HVecPert.pnode
  rw [hX0, hζ]
  simp only [hχ, hφ]
  rfl

/-- The two-source form of Proposition 3.5 at the threshold
`τ_stab = meshOfData (10 L²) T ‖G‖ c_G α β₁ β₂` and the constant
`C_stab = constOfData (10 L²) T ‖G‖ c_G α β₁ β₂`. -/
theorem twoSourceStability_meshOfData :
    PaperSpec.B.TwoSourceStability.{u, v, w}
      (fun L T g cG α β₁ β₂ o => meshOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt)))
      (fun L T g cG α β₁ β₂ o => constOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt))) := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
  dsimp only
  rw [decide_compare_ne_gt]
  refine ⟨meshOfData_pos (by positivity) hT.le
    (inv_pos.mpr (pow_pos (sMin_pos G hG hn.ne' hm.ne') 2)) h25.constants.α_nonneg
    h25.constants.β₂_nonneg, ?_⟩
  intro N _ hτ h31 hτs Θ₁ Θ₂ p₁ p₂ hp₁ hf₁ _ hp₂ hf₂
  rw [← meshOfRank_eq_ofData] at hτs
  rw [← constOfRank_eq_ofData, cand_Dpi_cand_eq]
  have hN := h31.nodeHyps h23.terminal h25.terminalMonotone
  have hD := levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ
  have hNT := (natCast_mul_levyL2GridDriversEnl_τ 𝒢₀ D h𝒢₀ hind₀ hτ).le
  have h := HVecTuple.stability_of_sources hG hm.ne' hn.ne' h25.constants hp₁ hp₂
    (by positivity : (0 : ℝ) ≤ 10 * L ^ 2)
    (HVecTuple.lipschitzDiff_of_follows hT.le hD hN.lipschitz hN.terminalLipschitz hf₁ hf₂)
    (HVecTuple.monotoneDiff_of_follows G hT.le hD hN.monotone hN.terminalMonotone hf₁ hf₂) hNT
    hτs.le
  rw [dataSq_sub_eq] at h
  exact h

section Homotopy

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {ℱ : Filtration ℝ mΩ} {T L α β₁ β₂ : ℝ}
  {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}

/-- Along `(1 − λ) C_lin + λ C`, `λ ∈ [0, 1]`, (2.3), Assumption 2.3 with
`L' = max(L, β₁ ‖G‖, β₂ ‖G‖, ‖G‖)` and Assumption 2.5 with `min(1, α)` hold. -/
theorem standing_interp (hJ : JointBorel T C) (h23 : Assumption23 ℱ P T L C)
    (h25 : Assumption25 ℱ P T G α β₁ β₂ C) {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    JointBorel T ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l)
      ∧ Assumption23 ℱ P T (homConst G L β₁ β₂)
        ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l)
      ∧ Assumption25 ℱ P T G (min 1 α) β₁ β₂
        ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) := by
  obtain ⟨hMI, hMT, hc⟩ := (assumption25_iff hJ h23).mp h25
  have hβ₁ := hc.β₁_nonneg
  have hβ₂ := hc.β₂_nonneg
  obtain ⟨-, hLH, hLT⟩ := assumption23_iff.mp h23
  obtain ⟨hK, hK', hK''⟩ := le_homConst G L β₁ β₂
  have hconv : |1 - l| * max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖ + |l| * L
      ≤ homConst G L β₁ β₂ :=
    (convex_le_max hl hl1).trans (max_le (max_le hK' hK'') hK)
  have hJ₀ : JointBorel T (linearGenerator G β₁ β₂ : Coeffs ν n m d) :=
    jointBorel_linearGenerator G β₁ β₂
  have hJl : JointBorel T ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) :=
    jointBorel_lincomb hJ₀ hJ (1 - l) l
  have hLin₀ : ∀ t, DiagonalLipschitzHAt ℱ P t
      (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖)
      (linearGenerator G β₁ β₂ : Coeffs ν n m d) :=
    diagonalLipschitzHAt_linearGenerator hβ₁ hβ₂ (le_max_left _ _)
  have hLT₀ : TerminalLipschitz ℱ P T
      (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖)
      (linearGenerator G β₁ β₂ : Coeffs ν n m d).g :=
    terminalLipschitz_linearGenerator (le_max_right _ _)
  have h23l : Assumption23 ℱ P T (homConst G L β₁ β₂)
      ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) := by
    refine assumption23_iff.mpr ⟨homConst_nonneg G L β₁ β₂, ?_, ?_⟩
    · refine diagonalLipschitzH_iff_ae_at.mpr ?_
      filter_upwards [diagonalLipschitzH_iff_ae_at.mp hLH] with t ht
      exact ((hLin₀ t).lincomb ht (1 - l) l).mono hconv
    · exact terminalLipschitz_mono (terminalLipschitz_lincomb hLT₀ hLT (1 - l) l) hconv
  refine ⟨hJl, h23l, (assumption25_iff hJl h23l).mpr ⟨?_, ?_, hc.min_one⟩⟩
  · refine diagonalMonotone_iff_ae_at.mpr ?_
    filter_upwards [diagonalLipschitzH_iff_ae_at.mp hLH, diagonalMonotone_iff_ae_at.mp hMI,
      ae_restrict_mem measurableSet_Icc] with t hLt hMt htI
    exact DiagonalMonotoneAt.interp (jointBorel_iff.mp hJ₀).1 (jointBorel_iff.mp hJ).1 htI
      (hLin₀ t) hLt (diagonalMonotoneAt_linearGenerator t) hMt hl hl1
  · exact terminalMonotone_interp (fun ρ => (GX G).continuous.measurable)
      hJ.measurable_g_section hLT₀ hLT terminalMonotone_linearGenerator hMT hl hl1

/-- The origin values of Assumption 2.2 hold along `(1 − λ) C_lin + λ C`: the linear generator
vanishes at the origin. -/
theorem originValues_interp (h : OriginValues T C) (l : ℝ) :
    OriginValues T ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) := by
  obtain ⟨hb, hσ, hh, hf⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (fun t => ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l).b t 0
        (Law.P2.dirac 0)) = l • fun t => C.b t 0 (Law.P2.dirac 0) by
      funext t
      simp [Coeffs.lincomb, linearGenerator]]
    exact hb.const_smul l
  · rw [show (fun t => ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l).σ t 0
        (Law.P2.dirac 0)) = l • fun t => C.σ t 0 (Law.P2.dirac 0) by
      funext t
      simp [Coeffs.lincomb, linearGenerator]]
    exact hσ.const_smul l
  · rw [show (fun t => ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l).h t 0
        (Law.P2.dirac 0)) = l • fun t => C.h t 0 (Law.P2.dirac 0) by
      funext t
      simp [Coeffs.lincomb, linearGenerator]]
    exact hh.const_smul l
  · rw [show (fun t => ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l).f t 0
        (Law.P2.dirac 0)) = l • fun t => C.f t 0 (Law.P2.dirac 0) by
      funext t
      simp [Coeffs.lincomb, linearGenerator]]
    exact hf.const_smul l

end Homotopy

/-- Assumption 2.2 holds for the initial value of a tuple on the grid drivers of the enlarged
filtration, for coefficients with the origin values of Assumption 2.2. -/
theorem assumption22_initial {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {E : Type v} [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
    [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {d : ℕ}
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
    {T : ℝ} {N : ℕ} [NeZero N] (hτ : 0 < T / N) {n m : ℕ} {C : Coeffs ν n m d}
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) (h : OriginValues T C) :
    Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C fun ω => WithLp.toLp 2 fun a => (Θ.fwd a).X 0 ω where
  initial_meas := stronglyMeasurable_iff_forall_coord.mpr fun a => by
    have h0 := (Θ.fwd a).adapted_X 0
    rw [levyL2GridDriversEnl_ℱ_zero] at h0
    exact h0.measurable
  initial_memLp := memLp_iff_forall_coord.mpr fun a => (Θ.fwd a).memLp_X 0
  origin := h

/-- Appendix A.3, Proposition 3.7 with `τ₀ = τ_wp`. -/
theorem app_wp_tau_wp : PaperSpec.B.app_wp_tau_wp.{u, v, w} := by
  refine ⟨⟨_, _, @twoSourceStability_meshOfData.{u, v, w}⟩, ?_⟩
  intro τs Cs hP Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22
    h23 hG h25
  obtain ⟨-, hMT, hc⟩ := (assumption25_iff hJ h23).mp h25
  have hGne : GX G ≠ 0 := by
    intro h0
    have hG0 : G = 0 := by
      ext i j
      have := congrArg (fun f => f (EuclideanSpace.single j 1) i) h0
      simpa [GX, Matrix.mulVec, dotProduct, PiLp.single_apply, Pi.single_apply] using this
    rw [hG0, Matrix.rank_zero] at hG
    omega
  have hGpos : 0 < ‖GX G‖ := norm_pos_iff.mpr hGne
  have hpos : 0 < τs (homConst G L β₁ β₂) T ‖GX G‖ (sMin G ^ 2)⁻¹ (min 1 α) β₁ β₂
      (compare m n) := by
    obtain ⟨hJ1, h231, h251⟩ := standing_interp hJ h23 h25 zero_le_one le_rfl
    exact (hP 𝒢₀ ν n m d P D h𝒢₀ hind₀ hn hm T hT _ _ β₁ β₂ G _ ξ₀ hJ1
      ⟨h22.initial_meas, h22.initial_memLp, originValues_interp h22.origin 1⟩ h231 hG h251).1
  dsimp only
  refine ⟨?_, fun N _ hτ h31 hτs => ?_⟩
  · split_ifs with h
    · exact lt_min hpos one_pos
    · have hb : 0 < β₁ * β₂ :=
        lt_of_le_of_ne (mul_nonneg hc.β₁_nonneg hc.β₂_nonneg) (Ne.symm h)
      exact lt_min (lt_min hpos (one_div_pos.mpr (mul_pos hGpos (Real.sqrt_pos.mpr hb))))
        one_pos
  have hτst : T / N < τs (homConst G L β₁ β₂) T ‖GX G‖ (sMin G ^ 2)⁻¹ (min 1 α) β₁ β₂
      (compare m n) := by
    refine hτs.trans_le ?_
    split_ifs
    · exact min_le_left _ _
    · exact (min_le_left _ _).trans (min_le_left _ _)
  have hT0 : (0 : ℝ) ≤ T := hT.le
  have hN := h31.nodeHyps h23.terminal hMT
  have hD := levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ
  have hNT := (natCast_mul_levyL2GridDriversEnl_τ 𝒢₀ D h𝒢₀ hind₀ hτ).le
  set K := Cs (homConst G L β₁ β₂) T ‖GX G‖ (sMin G ^ 2)⁻¹ (min 1 α) β₁ β₂ (compare m n)
  have hSt : ∀ l, 0 ≤ l → l ≤ 1 → HVecTuple.StableLevel
      (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N)
      ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T (max K 0) := by
    intro l hl hl1 Θ Θ' s₁ s₂ h₁ h₂ h0
    obtain ⟨hNl, hJl⟩ := nodeHyps_interp hT0 hc.β₁_nonneg hc.β₂_nonneg hN hJ hl hl1
    have hCl := hNl.nodeLipschitz hJl
    obtain ⟨-, h23l, h25l⟩ := standing_interp hJ h23 h25 hl hl1
    have hb := (hP 𝒢₀ ν n m d P D h𝒢₀ hind₀ hn hm T hT _ _ β₁ β₂ G _ _ hJl
      (assumption22_initial 𝒢₀ D h𝒢₀ hind₀ hτ Θ (originValues_interp h22.origin l)) h23l hG
      h25l).2 N hτ (hNl.convention31 hT0 hJl) hτst
      (Θ.following hT0 hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz)
      (Θ'.following hT0 hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz) s₁ s₂
      ((HVecTuple.solves_iff hT0 hCl hD).mp h₁) (Θ.follows_following _ _ _ _ _)
      (fun a => Filter.EventuallyEq.of_eq rfl) ((HVecTuple.solves_iff hT0 hCl hD).mp h₂)
      (Θ'.follows_following _ _ _ _ _)
    rw [cand_Dpi_cand_eq] at hb
    have hb' : Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
        ≤ K * (Θ.following hT0 hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz).dataSq
          (Θ'.following hT0 hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz) (s₂ - s₁) := by
      rw [dataSq_sub_eq]
      exact hb
    have hX0 : (Θ.following hT0 hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz).eX
        (Θ'.following hT0 hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz) 0 = 0 :=
      HVecTuple.eX_zero_of_eq fun a => Filter.EventuallyEq.of_eq (h0 a)
    unfold HVecTuple.dataSq at hb'
    rw [hX0, zero_add] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (HVecPert.pζ_nonneg _) (HVecPert.normSq_nonneg _)))
  obtain ⟨Θπ, hs, hf, h0⟩ := HVecTuple.exists_isScheme_follows_of_stableLevel hc.β₁_nonneg
    hc.β₂_nonneg hT0 hN hJ hD hNT (le_max_right K 0) hSt h22.memLp_coord fun a => by
      rw [levyL2GridDriversEnl_ℱ_zero]
      exact h22.stronglyMeasurable_coord a
  exact ⟨Θπ, hs, hf, fun a => Filter.EventuallyEq.of_eq (h0 a)⟩

end Dissertation.Acceptance.B
