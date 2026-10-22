/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppAThreshold
import APosteriori.HVecHomotopyData
import APosteriori.Acceptance.Sec3

/-!
# Appendix A.3 of the a-posteriori paper: proof for the threshold of Proposition 3.7

The two-source form of Proposition 3.5 holds with the threshold
`τ_stab = meshOfData (10 L²) T ‖G‖ c_G α β₁ β₂` and the constant
`C_stab = constOfData (10 L²) T ‖G‖ c_G α β₁ β₂` at the rank case `m ≤ n`, as in
`APosteriori.Acceptance.prop_pert`. For any functions `τ_stab, C_stab` for which it holds, the
levels `(1 − λ) C_lin + λ C`, `λ ∈ [0, 1]`, of the homotopy satisfy the joint Borel measurability of
§2.3 and Assumptions 2.2–2.5 with the constants `L' = max(L, β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`, `min(1, α)`,
`β₁, β₂` and the matrix `G`, and Convention 3.1 with `L'`, so below
`τ*_stab = τ_stab(L', …, min(1, α), …)` every level is stable between sources with the constant
`max(C_stab(L', …), 0)`, and the continuation gives an exact discrete solution below
`τ_wp ≤ τ*_stab`.

## Main statements

* `APosteriori.Acceptance.app_wp_tau_wp` — Proposition 3.7 with `τ₀ = τ_wp`.
-/

open MeasureTheory ProbabilityTheory MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori APosteriori.Spec
  LevyStochCalc.Driver

universe u v w

/-- Appendix A.3, Proposition 3.7 with `τ₀ = τ_wp`. -/
theorem app_wp_tau_wp : APosteriori.PaperSpec.app_wp_tau_wp.{u, v, w} := by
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

end APosteriori.Acceptance
