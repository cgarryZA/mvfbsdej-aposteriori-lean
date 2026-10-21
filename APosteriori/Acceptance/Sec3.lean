/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec3
import APosteriori.HVecDpiTuple
import APosteriori.Acceptance.Sec4

/-!
# Section 3 of the a-posteriori paper: proofs of stability and discrete well-posedness

The constants of Proposition 3.5 and Corollary 3.6 are the threshold
`τ_stab = meshOfData (10 L²) T ‖G‖ c_G α β₁ β₂` and the constant
`C_stab = constOfData (10 L²) T ‖G‖ c_G α β₁ β₂` at the rank case `m ≤ n`; the thresholds of
Proposition 3.7 and Theorem 3.8 are `CoupledFBSDEJ.wpMesh` and `CoupledFBSDEJ.apostMesh`. The
data of Proposition 3.5 are the data `E|δX₀|² + E|ζ|² + 𝒫` of the implementation
(`CoupledFBSDEJ.HVecTuple.dataSq`) written out.

## Main statements

* `APosteriori.Acceptance.prop_pert` — Proposition 3.5.
* `APosteriori.Acceptance.cor_uniq` — Corollary 3.6.
* `APosteriori.Acceptance.prop_wp_exist` — Proposition 3.7.
* `APosteriori.Acceptance.thm_wp` — Theorem 3.8.
-/

open MeasureTheory ProbabilityTheory MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori APosteriori.Spec
  LevyStochCalc.Driver

universe u v w

/-- Proposition 3.5 (coefficient-perturbation stability). -/
theorem prop_pert : APosteriori.PaperSpec.prop_pert.{u, v, w} := by
  refine ⟨fun L T g cG α β₁ β₂ o => meshOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt)),
    fun L T g cG α β₁ β₂ o => constOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt)), ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
  dsimp only
  rw [decide_compare_ne_gt]
  refine ⟨meshOfData_pos (by positivity) hT.le
    (inv_pos.mpr (pow_pos (sMin_pos G hG hn.ne' hm.ne') 2)) h25.constants.α_nonneg
    h25.constants.β₂_nonneg, ?_⟩
  intro N _ hτ h31 hτs Θπ Θ' pert hπs hπ hξ hp hΘ'
  rw [← meshOfRank_eq_ofData] at hτs
  rw [← constOfRank_eq_ofData, cand_Dpi_cand_eq]
  have h := stability_of_assumptions D h𝒢₀ hind₀ hn hm hτ hJ h22 h23 hG h25 h31 hπs hπ hξ hp
    hΘ' hτs.le
  have hX0 : Θπ.eX Θ' 0 = ∑ a, ∫ ω, ((Θπ.fwd a).X 0 ω - (Θ'.fwd a).X 0 ω) ^ 2 ∂P :=
    Finset.sum_congr rfl fun a _ => HGridTuple.norm_dX_sq _ _ 0
  have hζ : pert.pζ = ∑ c, ∫ ω, (pert.bwd c).ζ ω ^ 2 ∂P :=
    Finset.sum_congr rfl fun c _ => APosteriori.OneStep.norm_toLp_sq _
  have hχ : ∀ i, pert.pχ i = ∑ a, ∫ ω, (pert.fwd a).χ i ω ^ 2 ∂P := fun i =>
    Finset.sum_congr rfl fun a _ => APosteriori.OneStep.norm_toLp_sq _
  have hφ : ∀ i, pert.pφ i = ∑ c, ∫ ω, (pert.bwd c).φ i ω ^ 2 ∂P := fun i =>
    Finset.sum_congr rfl fun c _ => APosteriori.OneStep.norm_toLp_sq _
  have hdata : Θπ.dataSq Θ' pert
      = ∑ a, ∫ ω, ((Θπ.fwd a).X 0 ω - (Θ'.fwd a).X 0 ω) ^ 2 ∂P
        + ∑ c, ∫ ω, (pert.bwd c).ζ ω ^ 2 ∂P
        + ∑ i, T / N * (∑ a, ∫ ω, (pert.fwd a).χ i ω ^ 2 ∂P
          + ∑ a, ∫ ω, ‖(pert.fwd a).γ i ω‖ ^ 2 ∂P + ∑ c, ∫ ω, (pert.bwd c).φ i ω ^ 2 ∂P) := by
    unfold HVecTuple.dataSq HVecPert.normSq HVecPert.pnode
    rw [hX0, hζ]
    simp only [hχ, hφ]
    rfl
  rw [hdata] at h
  exact h

/-- Corollary 3.6 (initial-datum stability and uniqueness). -/
theorem cor_uniq : APosteriori.PaperSpec.cor_uniq.{u, v, w} := by
  refine ⟨fun L T g cG α β₁ β₂ o => meshOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt)),
    fun L T g cG α β₁ β₂ o => constOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt)), ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
  dsimp only
  rw [decide_compare_ne_gt]
  refine ⟨meshOfData_pos (by positivity) hT.le
    (inv_pos.mpr (pow_pos (sMin_pos G hG hn.ne' hm.ne') 2)) h25.constants.α_nonneg
    h25.constants.β₂_nonneg, ?_⟩
  intro N _ hτ h31 hτs Θπ Θ' hπs hπ hξ hs' hΘ'
  rw [← meshOfRank_eq_ofData] at hτs
  rw [← constOfRank_eq_ofData]
  obtain ⟨h1, h2⟩ := initial_datum_stability_of_assumptions D h𝒢₀ hind₀ hn hm hτ hJ h22 h23 hG
    h25 h31 hπs hπ hξ hs' hΘ' hτs.le
  have hX0 : Θπ.eX Θ' 0 = ∑ a, ∫ ω, ((Θπ.fwd a).X 0 ω - (Θ'.fwd a).X 0 ω) ^ 2 ∂P :=
    Finset.sum_congr rfl fun a _ => HGridTuple.norm_dX_sq _ _ 0
  refine ⟨?_, fun h0 => ?_⟩
  · rw [cand_Dpi_cand_eq, ← hX0]
    exact h1
  · obtain ⟨hX, hY, hM, hZ⟩ := h2 fun a => (hξ a).trans (h0 a).symm
    exact ⟨fun a k => (hX a k).symm, fun c k => (hY c k).symm, fun c i => (hZ c i).symm,
      fun c k => (hM c k).symm⟩

/-- Proposition 3.7 (existence by continuation). -/
theorem prop_wp_exist : APosteriori.PaperSpec.prop_wp_exist.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
  refine ⟨wpMesh G L T α β₁ β₂, wpMesh_pos hG hm.ne' hn.ne' hT.le h25.constants, ?_⟩
  intro N _ hτ h31 hτs
  obtain ⟨Θπ, hs, hf, h0⟩ := exists_isScheme_follows_of_assumptions D h𝒢₀ hind₀ hn hm hτ hJ h22
    h23 hG h25 h31 hτs.le
  exact ⟨Θπ, hs, hf, fun a => Filter.EventuallyEq.of_eq (h0 a)⟩

/-- Theorem 3.8 (discrete well-posedness). -/
theorem thm_wp : APosteriori.PaperSpec.thm_wp.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
  refine ⟨apostMesh G L T α β₁ β₂, apostMesh_pos hG hm.ne' hn.ne' hT.le h25.constants, ?_⟩
  intro N _ hτ h31 hτs
  obtain ⟨Θπ, hs, hf, h0, huniq, -⟩ := wellPosed_two_sided_of_assumptions D h𝒢₀ hind₀ hn hm hτ hJ
    h22 h23 hG h25 h31 hτs.le
  refine ⟨Θπ, hs, hf, fun a => Filter.EventuallyEq.of_eq (h0 a), fun Θ' hs' hf' h0' => ?_⟩
  obtain ⟨hX, hY, hM, hZ⟩ := huniq Θ' hs' hf' h0'
  exact ⟨hX, hY, hZ, hM⟩

end APosteriori.Acceptance
