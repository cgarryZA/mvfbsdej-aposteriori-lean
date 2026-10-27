/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppA
import APosteriori.HVecHomotopyInit
import APosteriori.HVecHomotopyData
import APosteriori.Acceptance.Sec3
import APosteriori.HVecSourceNorm

/-!
# The continuation of Appendix A.3: the homotopy and the continuation step

Along the homotopy `C_λ = (1 − λ) C_lin + λ C`, `λ ∈ [0, 1]`, from the linear generator, the joint
Borel measurability of §2.2, Assumption 2.3 with `L' = max(L, β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`, Assumption 2.5
with `min(1, α)` and Convention 3.1 with `L'` hold. For every threshold `τ_stab` and constant
`C_stab` of the two-source form of Proposition 3.5, the levels of the homotopy satisfy its
hypotheses with `L'` and `min(1, α)` (Assumption 2.2 at the initial value of either tuple), so
below `τ*_stab = τ_stab(L', …, min(1, α), …)` every level is stable between sources with
`max(C_stab(L', …), 0) = K⋆_stab²`, also for solutions whose initial values agree only almost
everywhere, and Lemma A.1 continues the solvability of a level at a datum by every step
`c ≤ 1 − λ` with `2 K⋆_stab L_hom c ≤ 1`; a solution is moved onto an initial datum almost
everywhere equal to its own by replacing its initial forward states.

## Main statements

* `APosteriori.Acceptance.app_wp_homotopy` — Appendix A.3(i).
* `APosteriori.Acceptance.lem_contstep` — Lemma A.1.
* `APosteriori.Acceptance.app_wp_hom_source_lip` — Appendix A.3(iii), (A.10).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Appendix A.3(i): along `(1 − λ) C_lin + λ C`, `λ ∈ [0, 1]`, the joint Borel measurability of
§2.2, Assumption 2.3 with `L' = max(L, β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`, Assumption 2.5 with `min(1, α)` and
Convention 3.1 with `L'` hold. -/
theorem app_wp_homotopy : APosteriori.PaperSpec.app_wp_homotopy.{u, v, w} := by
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

/-- Lemma A.1: for every `τ_stab, C_stab` of the two-source form of Proposition 3.5, below
`τ*_stab` every level of the homotopy satisfies the estimate of Proposition 3.5 with
`K⋆_stab² = max(C_stab, 0)`, and a level well posed at a datum stays well posed there after a step
`c` with `2 K⋆_stab L_hom c ≤ 1`. -/
theorem lem_contstep : APosteriori.PaperSpec.lem_contstep.{u, v, w} := by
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
  have hfac : 0 < 10 * max 1 T + 4 := by
    have := le_max_left 1 T
    linarith
  have hlinEq : linLip G β₁ β₂ = ‖GX G‖ * max 1 (max β₁ β₂) := by
    unfold linLip
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_max_of_nonneg _ _ (norm_nonneg _), mul_one,
      mul_comm (‖GX G‖) β₁, mul_comm (‖GX G‖) β₂, max_comm]
  have hL' : max L (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖) = homConst G L β₁ β₂ := rfl
  dsimp only
  rw [hL']
  set Lh := (L + ‖GX G‖ * max 1 (max β₁ β₂)) * Real.sqrt (10 * max 1 T + 4) with hLh
  have hLhpos : 0 < Lh := by
    have hl : 0 < ‖GX G‖ * max 1 (max β₁ β₂) :=
      mul_pos hGpos (one_pos.trans_le (le_max_left _ _))
    exact mul_pos (by linarith [h23.nonneg]) (Real.sqrt_pos.mpr hfac)
  have hhom : homLip (linLip G β₁ β₂) L T = Lh ^ 2 := by
    rw [hLh, homLip, mul_pow, Real.sq_sqrt hfac.le, hlinEq, add_comm]
  set K := Cs (homConst G L β₁ β₂) T ‖GX G‖ (sMin G ^ 2)⁻¹ (min 1 α) β₁ β₂ (compare m n)
    with hK
  have hK2 : Real.sqrt K ^ 2 = max K 0 := by
    rcases le_total 0 K with h | h
    · rw [Real.sq_sqrt h, max_eq_left h]
    · rw [Real.sqrt_eq_zero_of_nonpos h, max_eq_right h]
      ring
  refine ⟨hpos, hLhpos, fun N _ hτ h31 hτs => ?_⟩
  have hT0 : (0 : ℝ) ≤ T := hT.le
  have hN := h31.nodeHyps h23.terminal hMT
  have hD := levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ
  have hNT := (natCast_mul_levyL2GridDriversEnl_τ 𝒢₀ D h𝒢₀ hind₀ hτ).le
  have hst : ∀ l ∈ Set.Icc (0 : ℝ) 1,
      ∀ (s₁ s₂ : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
        (Θ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
      Θ.Solves ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T s₁ →
      Θ'.Solves ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T s₂ →
      Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
        ≤ max K 0 * (∑ a, ∫ ω, ((Θ.fwd a).X 0 ω - (Θ'.fwd a).X 0 ω) ^ 2 ∂P
          + (s₂ - s₁).pζ + (s₂ - s₁).normSq) := by
    intro l hl s₁ s₂ Θ Θ' h₁ h₂
    obtain ⟨hNl, hJl⟩ := nodeHyps_interp hT0 hc.β₁_nonneg hc.β₂_nonneg hN hJ hl.1 hl.2
    have hCl := hNl.nodeLipschitz hJl
    obtain ⟨-, h23l, h25l⟩ := standing_interp hJ h23 h25 hl.1 hl.2
    have hb := (hP 𝒢₀ ν n m d P D h𝒢₀ hind₀ hn hm T hT _ _ β₁ β₂ G _ _ hJl
      (assumption22_initial 𝒢₀ D h𝒢₀ hind₀ hτ Θ (originValues_interp h22.origin l)) h23l hG
      h25l).2 N hτ (hNl.convention31 hT0 hJl) hτs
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
        (Θ'.following hT0 hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz) 0
          = ∑ a, ∫ ω, ((Θ.fwd a).X 0 ω - (Θ'.fwd a).X 0 ω) ^ 2 ∂P :=
      Finset.sum_congr rfl fun a _ => HGridTuple.norm_dX_sq _ _ 0
    unfold HVecTuple.dataSq at hb'
    rw [hX0] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        (HVecPert.pζ_nonneg _)) (HVecPert.normSq_nonneg _)))
  refine ⟨fun l hl s s' Θ Θ' h1 h2 => ?_, fun l hl c hc0 hc1 hcK ξ hξ hξm hWP => ?_⟩
  · rw [cand_Dpi_cand_eq, hK2]
    exact hst l hl s s' Θ Θ' h1 h2
  have hSt : HVecTuple.StableLevel (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N)
      ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T (max K 0) := by
    intro Θ Θ' s₁ s₂ h₁ h₂ h0
    have h := hst l hl s₁ s₂ Θ Θ' h₁ h₂
    have hQ : ∑ a, ∫ ω, ((Θ.fwd a).X 0 ω - (Θ'.fwd a).X 0 ω) ^ 2 ∂P = 0 := by simp [h0]
    rwa [hQ, zero_add] at h
  have hWPl : ∀ s : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
      ∃ Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
        Θ.Solves ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T s ∧
          ∀ a, (Θ.fwd a).X 0 = ξ a := fun s => by
    obtain ⟨Θ, hΘ, h0, -⟩ := hWP s
    exact ⟨withInit Θ ξ hξ hξm, solves_withInit hΘ ξ hξ hξm h0, fun a => by simp [withInit]⟩
  have hsmall : c ^ 2 * (max K 0 * homLip (linLip G β₁ β₂) L T) < 1 := by
    rw [← hK2, hhom]
    have h0 : 0 ≤ Real.sqrt K * Lh * c := by positivity
    have h1 : Real.sqrt K * Lh * c ≤ 1 / 2 := by linarith
    nlinarith
  have hC₀ := nodeLipschitz_linearGenerator (ℱ := enlJoint 𝒢₀ D h𝒢₀) (P := P) (T := T) (N := N)
    (ν := ν) (d := d) G hc.β₁_nonneg hc.β₂_nonneg
  have hC₁ := hN.nodeLipschitz hJ
  have hl' : l + c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hl.1], by linarith⟩
  intro s
  obtain ⟨Θ, hΘ, h0⟩ := HVecTuple.continuation_step_at hT0 hD hNT _ C hC₀ hC₁ l c
    (le_max_right K 0) hWPl hSt hsmall s
  refine ⟨Θ, hΘ, fun a => Filter.EventuallyEq.of_eq (h0 a), fun Θ' hΘ' h0' => ?_⟩
  refine le_antisymm ?_ (HVecCand.Dpi_nonneg _ _)
  have := hst (l + c) hl' s s Θ Θ' hΘ hΘ'
  have hQ : ∑ a, ∫ ω, ((Θ.fwd a).X 0 ω - (Θ'.fwd a).X 0 ω) ^ 2 ∂P = 0 :=
    Finset.sum_eq_zero fun a _ => by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
      filter_upwards [(Filter.EventuallyEq.of_eq (h0 a)).trans (h0' a).symm] with ω hω
      simp [hω]
  rw [cand_Dpi_cand_eq]
  rwa [hQ, zero_add, HVecPert.data_sub_self, mul_zero] at this


/-- Appendix A.3(iii), (A.10): the source-increment map is Lipschitz with `L_hom`. -/
theorem app_wp_hom_source_lip : APosteriori.PaperSpec.app_wp_hom_source_lip.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
    N _ hτ h31 C₀ Llin Lhom Q ζ Θ Θ'
  obtain ⟨-, hMT, hc⟩ := (assumption25_iff hJ h23).mp h25
  have hT0 : (0 : ℝ) ≤ T := hT.le
  have hN := h31.nodeHyps h23.terminal hMT
  have hD := levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ
  have hNT := (natCast_mul_levyL2GridDriversEnl_τ 𝒢₀ D h𝒢₀ hind₀ hτ).le
  have hC₀ := nodeLipschitz_linearGenerator (ℱ := enlJoint 𝒢₀ D h𝒢₀) (P := P) (T := T) (N := N)
    (ν := ν) (d := d) G hc.β₁_nonneg hc.β₂_nonneg
  have hC₁ := hN.nodeLipschitz hJ
  have hδ := hC₀.lincomb hC₁ (-1) 1
  have key := HVecTuple.data_sourceOf_sub_le_Dpi hT0 hD hδ Θ.toTuple Θ'.toTuple hNT
  have hlinEq : max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖ = Llin := by
    change _ = ‖GX G‖ * max 1 (max β₁ β₂)
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_max_of_nonneg _ _ (norm_nonneg _), mul_one,
      mul_comm (‖GX G‖) β₁, mul_comm (‖GX G‖) β₂, max_comm]
  have hfac : 0 ≤ 10 * max 1 T + 4 := by
    have := le_max_left 1 T
    linarith
  have hK : (|(-1 : ℝ)| * max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖ + |(1 : ℝ)| * L) ^ 2
      * (10 * max 1 T + 4)
      = Lhom ^ 2 := by
    simp only [Lhom]
    rw [mul_pow, Real.sq_sqrt hfac, hlinEq, abs_neg, abs_one, one_mul, one_mul, add_comm]
  rw [hK, HVecTuple.pζ_sourceOf_sub_eq, HVecPert.normSq] at key
  simp only [HVecTuple.pnode_sourceOf_sub_eq] at key
  refine le_of_eq_of_le ?_ key
  rw [add_comm]
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [ζ, Coeffs.lincomb]
    rw [norm_neg_one_smul_add_sub]
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Q, Coeffs.lincomb]
    rw [norm_neg_one_smul_add_sub, norm_neg_one_smul_add_sub, norm_neg_one_smul_add_sub,
      norm_neg_one_smul_add_sub']

end APosteriori.Acceptance
