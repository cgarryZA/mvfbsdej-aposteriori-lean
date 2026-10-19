/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.AppA
import Dissertation.Acceptance.B.Sec3
import Dissertation.Aposteriori.HVecHomotopy
import Dissertation.Aposteriori.HVecDpiTriangle

/-!
# The continuation of Appendix A.3: the homotopy and the continuation step

Along the homotopy `C_λ = (1 − λ) C_lin + λ C`, `λ ∈ [0, 1]`, from the linear generator, (2.3),
Assumption 2.3 with `L' = max(L, β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`, Assumption 2.5 with `min(1, α)` and
Convention 3.1 with `L'` hold. Below the threshold `wpMesh`, every level is stable between
sources with the constant `C_s = wpConst`, also for solutions whose initial values agree only
almost everywhere, and Lemma A.2 continues the solvability of a level by every step
`c ≤ min(1 / (2 K L_hom), 1 − λ)` with `K = max(1, C_s^{1/2})` and
`L_hom = ((2 L')² (10 max(1, T) + 4))^{1/2}`; a solution is moved onto an initial datum almost
everywhere equal to its own by replacing its initial forward states.

## Main definitions

* `Dissertation.Acceptance.B.withInit` — a vector tuple with its initial forward states replaced.

## Main statements

* `Dissertation.Acceptance.B.app_wp_homotopy` — Appendix A.3(i).
* `Dissertation.Acceptance.B.stable_interp_of_ae` — stability along the homotopy for initial
  values equal almost everywhere.
* `Dissertation.Acceptance.B.solves_withInit` — a solution with its initial forward states
  replaced by almost everywhere equal ones.
* `Dissertation.Acceptance.B.lem_contstep` — Lemma A.2.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Dissertation.Acceptance.B

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec
  Dissertation.WellPosedness.Enlarged Dissertation.Aposteriori
  Dissertation.Aposteriori.Spec Dissertation.CoupledFBSDEJ Dissertation.Law

universe u v w

/-- Appendix A.3(i): along `(1 − λ) C_lin + λ C`, `λ ∈ [0, 1]`, (2.3), Assumption 2.3 with
`L' = max(L, β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`, Assumption 2.5 with `min(1, α)` and Convention 3.1 with `L'`
hold. -/
theorem app_wp_homotopy : PaperSpec.B.app_wp_homotopy.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hrank
    h25 N _ h31 l hl
  dsimp only
  have hc := h25.constants
  have hβ₁ := hc.β₁_nonneg
  have hβ₂ := hc.β₂_nonneg
  obtain ⟨-, hLH, hLT⟩ := assumption23_iff.mp h23
  obtain ⟨hMI, hMT, -⟩ := (assumption25_iff hJ h23).mp h25
  obtain ⟨hK, hK', hK''⟩ := le_homConst G L β₁ β₂
  have hconv : |1 - l| * max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖ + |l| * L
      ≤ homConst G L β₁ β₂ :=
    (convex_le_max hl.1 hl.2).trans (max_le (max_le hK' hK'') hK)
  have hJ₀ : JointBorel T (linearGenerator G β₁ β₂ : Coeffs ν n m d) :=
    jointBorel_linearGenerator G β₁ β₂
  have hJl : JointBorel T ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) :=
    jointBorel_lincomb hJ₀ hJ (1 - l) l
  have hLin₀ : ∀ t, DiagonalLipschitzHAt (enlJoint 𝒢₀ D h𝒢₀) P t
      (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖)
      (linearGenerator G β₁ β₂ : Coeffs ν n m d) :=
    diagonalLipschitzHAt_linearGenerator hβ₁ hβ₂ (le_max_left _ _)
  have hLT₀ : TerminalLipschitz (enlJoint 𝒢₀ D h𝒢₀) P T
      (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖)
      (linearGenerator G β₁ β₂ : Coeffs ν n m d).g :=
    terminalLipschitz_linearGenerator (le_max_right _ _)
  have h23l : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T (homConst G L β₁ β₂)
      ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) := by
    refine assumption23_iff.mpr ⟨homConst_nonneg G L β₁ β₂, ?_, ?_⟩
    · refine diagonalLipschitzH_iff_ae_at.mpr ?_
      filter_upwards [diagonalLipschitzH_iff_ae_at.mp hLH] with t ht
      exact ((hLin₀ t).lincomb ht (1 - l) l).mono hconv
    · exact terminalLipschitz_mono (terminalLipschitz_lincomb hLT₀ hLT (1 - l) l) hconv
  refine ⟨hJl, h23l, ?_, ?_⟩
  · refine (assumption25_iff hJl h23l).mpr ⟨?_, ?_, ?_⟩
    · refine diagonalMonotone_iff_ae_at.mpr ?_
      filter_upwards [diagonalLipschitzH_iff_ae_at.mp hLH, diagonalMonotone_iff_ae_at.mp hMI,
        ae_restrict_mem measurableSet_Icc] with t hLt hMt htI
      exact DiagonalMonotoneAt.interp (jointBorel_iff.mp hJ₀).1 (jointBorel_iff.mp hJ).1 htI
        (hLin₀ t) hLt (diagonalMonotoneAt_linearGenerator t) hMt hl.1 hl.2
    · exact terminalMonotone_interp (fun ρ => (GX G).continuous.measurable)
        hJ.measurable_g_section hLT₀ hLT terminalMonotone_linearGenerator hMT hl.1 hl.2
    · exact
        { α_nonneg := le_min zero_le_one hc.α_nonneg
          β₁_nonneg := hβ₁
          β₂_nonneg := hβ₂
          terminal_or_backward := by
            rcases le_total α 1 with h | h
            · rw [min_eq_right h]
              exact hc.terminal_or_backward
            · rw [min_eq_left h]
              linarith
          backward_or_forward := hc.backward_or_forward
          rank_lt := hc.rank_lt
          rank_gt := fun h => ⟨lt_min one_pos (hc.rank_gt h).1, (hc.rank_gt h).2⟩ }
  · exact (nodeHyps_interp hT.le hβ₁ hβ₂ (h31.nodeHyps h23.terminal hMT) hJ hl.1
      hl.2).1.convention31 hT.le hJl

section ContStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))} {T L : ℝ}
  {ℱ : Filtration ℝ mΩ} {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ : ℝ} {C : Coeffs ν n m d}

open HVecTuple in
/-- Every level of the homotopy is stable between sources for tuples whose initial values agree
almost everywhere. -/
theorem stable_interp_of_ae (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : WellPosedness.Constants n m α β₁ β₂) (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)
    (hNT : (N : ℝ) * D.τ ≤ T) (hN : NodeHyps ℱ μ T N G L α β₁ β₂ C) (hJ : JointBorel T C)
    (hτ : D.τ ≤ wpMesh G L T α β₁ β₂) {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1)
    {Θ Θ' : HVecTuple D n m} {s₁ s₂ : HVecPert D n m}
    (h₁ : Θ.Solves ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T s₁)
    (h₂ : Θ'.Solves ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T s₂)
    (h0 : ∀ a, (Θ.fwd a).X 0 =ᵐ[μ] (Θ'.fwd a).X 0) :
    Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
      ≤ wpConst G L T α β₁ β₂ * ((s₂ - s₁).pζ + (s₂ - s₁).normSq) := by
  obtain ⟨hNl, hJl⟩ := nodeHyps_interp hT hc.β₁_nonneg hc.β₂_nonneg hN hJ hl hl1
  have hCl := hNl.nodeLipschitz hJl
  have p₁ := (solves_iff hT hCl hD).mp h₁
  have p₂ := (solves_iff hT hCl hD).mp h₂
  have hF₁ := Θ.follows_following hT hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz
  have hF₂ := Θ'.follows_following hT hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz
  have hLip := lipschitzDiff_of_follows hT hD hNl.lipschitz hNl.terminalLipschitz hF₁ hF₂
  have hmono := monotoneDiff_of_follows G hT hD hNl.monotone hNl.terminalMonotone hF₁ hF₂
  have hst := stability_of_sources hG hm hn hc.min_one p₁ p₂ (by positivity) hLip hmono hNT hτ
  have hX0 : (Θ.following hT hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz).eX
      (Θ'.following hT hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz) 0 = 0 :=
    eX_zero_of_eq h0
  unfold dataSq at hst
  rw [hX0, zero_add] at hst
  exact hst

/-- The tuple `Θ` with its initial forward states replaced by `ξ₀`. -/
noncomputable def withInit (Θ : HVecTuple D n m) (ξ₀ : Fin n → Ω → ℝ)
    (h2 : ∀ a, MemLp (ξ₀ a) 2 μ) (hm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a)) :
    HVecTuple D n m where
  fwd a :=
    { Θ.fwd a with
      X := fun k => if k = 0 then ξ₀ a else (Θ.fwd a).X k
      memLp_X := fun k => by
        split_ifs
        · exact h2 a
        · exact (Θ.fwd a).memLp_X k
      adapted_X := fun k => by
        split_ifs with h
        · subst h
          exact hm a
        · exact (Θ.fwd a).adapted_X k }
  bwd := Θ.bwd

/-- Replacing the initial forward states of a solution by almost everywhere equal ones gives a
solution with the same source. -/
theorem solves_withInit {C' : Coeffs ν n m d} {s : HVecPert D n m} {Θ : HVecTuple D n m}
    (h : Θ.Solves C' T s) (ξ₀ : Fin n → Ω → ℝ) (h2 : ∀ a, MemLp (ξ₀ a) 2 μ)
    (hm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a)) (h0 : ∀ a, (Θ.fwd a).X 0 =ᵐ[μ] ξ₀ a) :
    (withInit Θ ξ₀ h2 hm).Solves C' T s := by
  have hX : ∀ a k, ((withInit Θ ξ₀ h2 hm).fwd a).X k =ᵐ[μ] (Θ.fwd a).X k := fun a k => by
    by_cases hk : k = 0
    · subst hk
      simpa [withInit] using (h0 a).symm
    · simp [withInit, hk]
  have hst : (withInit Θ ξ₀ h2 hm).StateAEEq Θ :=
    ⟨hX, fun _ _ => Filter.EventuallyEq.rfl, fun _ _ => Filter.EventuallyEq.rfl⟩
  refine ⟨fun i a => ?_, fun i c => ?_, fun c => ?_⟩
  · obtain ⟨S, hS, hXs⟩ := h.forward i a
    refine ⟨S, hS.trans (HVecTuple.evalS_congr hst i a).symm, ?_⟩
    filter_upwards [hX a i.succ, hX a i.castSucc, hXs, HVecTuple.evalB_congr (C := C') hst i a]
      with ω e1 e2 e3 e4
    rw [e1, e3, e2, e4]
  · filter_upwards [h.backward i c, HVecTuple.evalF_congr (C := C') hst i c] with ω e1 e2
    exact e1.trans (by rw [e2]; rfl)
  · filter_upwards [h.terminal c, HVecTuple.evalG_congr (C := C') hst c] with ω e1 e2
    exact e1.trans (by rw [e2])

end ContStep

/-- The stability constant along the homotopy as a function of the structural data. -/
theorem wpConst_eq_ofData {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (L T α β₁ β₂ : ℝ) :
    wpConst G L T α β₁ β₂ = constOfData (10 * homConstOfData ‖GX G‖ L β₁ β₂ ^ 2) T ‖GX G‖
      (sMin G ^ 2)⁻¹ (min 1 α) β₁ β₂ (decide (m ≤ n)) := by
  unfold wpConst
  rw [constOfRank_eq_ofData]
  rfl

/-- Lemma A.2: below the threshold `wpMesh`, every level of the homotopy is stable between
sources with `K² ≥ C_s`, and a solvable level stays solvable after a step of size at most
`1 / (2 K L_hom)`. -/
theorem lem_contstep : PaperSpec.B.lem_contstep.{u, v, w} := by
  refine ⟨fun L T g cG α β₁ β₂ o => wpMeshOfData L T g cG α β₁ β₂ (decide (o ≠ .gt)),
    fun L T g cG α β₁ β₂ o => max 1 (Real.sqrt (constOfData (10 * homConstOfData g L β₁ β₂ ^ 2)
      T g cG (min 1 α) β₁ β₂ (decide (o ≠ .gt)))), ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
  dsimp only
  rw [decide_compare_ne_gt, ← wpMesh_eq_ofData, ← wpConst_eq_ofData]
  obtain ⟨hMI, hMT, hc⟩ := (assumption25_iff hJ h23).mp h25
  have hW0 : 0 ≤ wpConst G L T α β₁ β₂ := wpConst_nonneg hG hm.ne' hn.ne' hT.le hc
  set K := max 1 (Real.sqrt (wpConst G L T α β₁ β₂)) with hK
  have hK1 : (1 : ℝ) ≤ K := le_max_left _ _
  have hKs : Real.sqrt (wpConst G L T α β₁ β₂) ≤ K := le_max_right _ _
  have hWK : wpConst G L T α β₁ β₂ ≤ K ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hKs 2
    rwa [Real.sq_sqrt hW0] at h
  have hGne : GX G ≠ 0 := by
    intro h0
    have hG0 : G = 0 := by
      ext i j
      have := congrArg (fun f => f (EuclideanSpace.single j 1) i) h0
      simpa [GX, Matrix.mulVec, dotProduct, PiLp.single_apply, Pi.single_apply] using this
    rw [hG0, Matrix.rank_zero] at hG
    omega
  have hGpos : 0 < ‖GX G‖ := norm_pos_iff.mpr hGne
  have hfac : 0 < 10 * max 1 T + 4 := by
    have := le_max_left 1 T
    linarith
  have hlinEq : linLip G β₁ β₂ = ‖GX G‖ * max 1 (max β₁ β₂) := by
    unfold linLip
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_max_of_nonneg _ _ (norm_nonneg _), mul_one,
      mul_comm (‖GX G‖) β₁, mul_comm (‖GX G‖) β₂, max_comm]
  have hlin0 : 0 ≤ linLip G β₁ β₂ := (norm_nonneg _).trans (le_max_right _ _)
  set Lh := (L + ‖GX G‖ * max 1 (max β₁ β₂)) * Real.sqrt (10 * max 1 T + 4) with hLh
  have hLhpos : 0 < Lh := by
    have hl : 0 < ‖GX G‖ * max 1 (max β₁ β₂) :=
      mul_pos hGpos (one_pos.trans_le (le_max_left _ _))
    exact mul_pos (by linarith [h23.nonneg]) (Real.sqrt_pos.mpr hfac)
  refine ⟨wpMesh_pos hG hm.ne' hn.ne' hT.le hc, one_pos.trans_le hK1, hLhpos, ?_⟩
  intro N _ hτ h31 hτs
  have hN := h31.nodeHyps h23.terminal hMT
  have hD := levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ
  have hNT := (natCast_mul_levyL2GridDriversEnl_τ 𝒢₀ D h𝒢₀ hind₀ hτ).le
  have hst : ∀ l ∈ Set.Icc (0 : ℝ) 1,
      ∀ (s s' : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
        (Θ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
      Θ.Solves ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T s →
      Θ'.Solves ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T s' →
      (∀ a, (Θ.fwd a).X 0 =ᵐ[P] (Θ'.fwd a).X 0) →
      Θ.cand.Dpi Θ'.cand ≤ K ^ 2 * ((s' - s).pζ + (s' - s).normSq) := by
    intro l hl s s' Θ Θ' h1 h2 h0
    rw [cand_Dpi_cand_eq]
    refine (stable_interp_of_ae hG hm.ne' hn.ne' hc hT.le hD hNT hN hJ hτs.le hl.1 hl.2 h1 h2
      h0).trans (mul_le_mul_of_nonneg_right hWK ?_)
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (HVecPert.normSq_nonneg _)
  refine ⟨hst, fun l hl hWP c hc0 hcle => ?_⟩
  have hc1 : c ≤ 1 - l := hcle.trans (min_le_right _ _)
  have hcK : c ≤ 1 / (2 * K * Lh) := hcle.trans (min_le_left _ _)
  have hWPl : HVecTuple.WellPosedFor (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N)
      ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T := by
    intro s ξ h2 hξm
    obtain ⟨Θ, hΘ, h0, -⟩ := hWP s ξ h2 hξm
    exact ⟨withInit Θ ξ h2 hξm, solves_withInit hΘ ξ h2 hξm h0,
      fun a => by simp [withInit]⟩
  have hcs : ENNReal.ofReal c ≤ contStep G L T α β₁ β₂ := by
    unfold contStep
    set x := Real.sqrt (wpConst G L T α β₁ β₂ * homLip (linLip G β₁ β₂) L T) with hx
    by_cases hx0 : x = 0
    · rw [hx0, ENNReal.ofReal_zero, mul_zero, ENNReal.inv_zero]
      exact le_top
    · have h : 0 < x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hx0)
      rw [show (2 * ENNReal.ofReal x)⁻¹ = ENNReal.ofReal (1 / (2 * x)) by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]]
      refine ENNReal.ofReal_le_ofReal (hcK.trans (one_div_le_one_div_of_le (by positivity) ?_))
      have hxle : x ≤ K * Lh := by
        have hhom : Real.sqrt (homLip (linLip G β₁ β₂) L T) = Lh := by
          rw [homLip, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [h23.nonneg]),
            hlinEq, add_comm]
        rw [hx, Real.sqrt_mul hW0, hhom]
        exact mul_le_mul_of_nonneg_right hKs hLhpos.le
      linarith
  obtain ⟨hWP2, -⟩ := HVecTuple.continuation_step_levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ hG
    hm.ne' hn.ne' hc hN hJ hτs.le hl.1 hl.2 hWPl hc0 hc1 hcs
  have hl' : l + c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hl.1], by linarith⟩
  intro s ξ h2 hξm
  obtain ⟨Θ, hΘ, h0⟩ := hWP2 s ξ h2 hξm
  refine ⟨Θ, hΘ, fun a => Filter.EventuallyEq.of_eq (h0 a), fun Θ' hΘ' h0' => ?_⟩
  refine le_antisymm ?_ (HVecCand.Dpi_nonneg _ _)
  have := hst (l + c) hl' s s Θ Θ' hΘ hΘ'
    fun a => (Filter.EventuallyEq.of_eq (h0 a)).trans (h0' a).symm
  rwa [HVecPert.data_sub_self, mul_zero] at this

end Dissertation.Acceptance.B
