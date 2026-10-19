/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec3
import Dissertation.Acceptance.B.Sec4

/-!
# Section 3 of the a-posteriori paper: proofs of stability and discrete well-posedness

The constants of Proposition 3.5 and Corollary 3.6 are the threshold
`τ_stab = meshOfData (10 L²) T ‖G‖ c_G α β₁ β₂` and the constant
`C_stab = constOfData (10 L²) T ‖G‖ c_G α β₁ β₂` at the rank case `m ≤ n`; the thresholds of
Proposition 3.7 and Theorem 3.8 are `wpMesh` and `apostMesh`. The data of Proposition 3.5 are the
data `E|δX₀|² + E|ζ|² + 𝒫` of the implementation (`HVecTuple.dataSq`) written out.

## Main statements

* `Dissertation.Acceptance.B.cand_Dpi_cand_eq` — the true discrete error of one tuple against
  another is the sum of the aggregates of the stability estimate.
* `Dissertation.Acceptance.B.prop_pert` — Proposition 3.5.
* `Dissertation.Acceptance.B.cor_uniq` — Corollary 3.6.
* `Dissertation.Acceptance.B.prop_wp_exist` — Proposition 3.7.
* `Dissertation.Acceptance.B.thm_wp` — Theorem 3.8.
-/

open MeasureTheory ProbabilityTheory Dissertation.WellPosedness.System
  Dissertation.WellPosedness.Spec Dissertation.WellPosedness.Enlarged

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori Dissertation.Aposteriori.Spec
  LevyStochCalc.Driver

universe u v w

/-- The true discrete error of a tuple against another,
`max_k E|δX_k|² + max_k E|δY_k|² + ∑ᵢ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|²`. -/
theorem cand_Dpi_cand_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {N : ℕ} {HB HJ : Type*} [NormedAddCommGroup HB]
    [InnerProductSpace ℝ HB] [NormedAddCommGroup HJ] [InnerProductSpace ℝ HJ]
    {D : HGridDrivers μ N (WithLp 2 (HB × HJ))} {n m : ℕ} (Θ Θ' : HVecTuple D n m) :
    Θ.cand.Dpi Θ'.cand = Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ' := by
  rw [← HVecTuple.Dpi_apostOf]
  change Finset.univ.sup' Finset.univ_nonempty (Θ.eX Θ')
      + Finset.univ.sup' Finset.univ_nonempty (Θ.eY Θ')
      + (∑ i, D.τ * (Θ.eZ Θ' i + Θ.eU Θ' i)) + Θ.eMN Θ' = _
  simp only [HVecTuple.eZ_add_eU]
  rfl

/-- Proposition 3.5 (coefficient-perturbation stability). -/
theorem prop_pert : PaperSpec.B.prop_pert.{u, v, w} := by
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
    Finset.sum_congr rfl fun c _ => Dissertation.OneStep.norm_toLp_sq _
  have hχ : ∀ i, pert.pχ i = ∑ a, ∫ ω, (pert.fwd a).χ i ω ^ 2 ∂P := fun i =>
    Finset.sum_congr rfl fun a _ => Dissertation.OneStep.norm_toLp_sq _
  have hφ : ∀ i, pert.pφ i = ∑ c, ∫ ω, (pert.bwd c).φ i ω ^ 2 ∂P := fun i =>
    Finset.sum_congr rfl fun c _ => Dissertation.OneStep.norm_toLp_sq _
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
theorem cor_uniq : PaperSpec.B.cor_uniq.{u, v, w} := by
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
theorem prop_wp_exist : PaperSpec.B.prop_wp_exist.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
  refine ⟨wpMesh G L T α β₁ β₂, wpMesh_pos hG hm.ne' hn.ne' hT.le h25.constants, ?_⟩
  intro N _ hτ h31 hτs
  obtain ⟨Θπ, hs, hf, h0⟩ := exists_isScheme_follows_of_assumptions D h𝒢₀ hind₀ hn hm hτ hJ h22
    h23 hG h25 h31 hτs.le
  exact ⟨Θπ, hs, hf, fun a => Filter.EventuallyEq.of_eq (h0 a)⟩

/-- Theorem 3.8 (discrete well-posedness). -/
theorem thm_wp : PaperSpec.B.thm_wp.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
  refine ⟨apostMesh G L T α β₁ β₂, apostMesh_pos hG hm.ne' hn.ne' hT.le h25.constants, ?_⟩
  intro N _ hτ h31 hτs
  obtain ⟨Θπ, hs, hf, h0, huniq, -⟩ := wellPosed_two_sided_of_assumptions D h𝒢₀ hind₀ hn hm hτ hJ
    h22 h23 hG h25 h31 hτs.le
  refine ⟨Θπ, hs, hf, fun a => Filter.EventuallyEq.of_eq (h0 a), fun Θ' hs' hf' h0' => ?_⟩
  obtain ⟨hX, hY, hM, hZ⟩ := huniq Θ' hs' hf' h0'
  exact ⟨hX, hY, hZ, hM⟩

end Dissertation.Acceptance.B
