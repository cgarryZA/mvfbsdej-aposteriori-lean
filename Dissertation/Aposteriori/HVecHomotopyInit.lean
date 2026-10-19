/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecDpiTuple
import Dissertation.Aposteriori.HVecContinuationStep
import Dissertation.Aposteriori.HVecCandSub
import Dissertation.Aposteriori.HVecLinearBaseBound
import Dissertation.Aposteriori.BenchmarkInstances

/-!
# The homotopy of the continuation with almost everywhere equal initial values

Along the homotopy `(1 − λ) C_lin + λ C`, `λ ∈ [0, 1]`, of the continuation method, every level
is stable between sources for tuples whose initial values agree almost everywhere. Replacing the
initial forward states of a solution by almost everywhere equal ones gives a solution with the
same source.

## Main definitions

* `withInit` — a tuple with its initial forward states replaced.

## Main statements

* `stable_interp_of_ae` — stability of every level for almost everywhere equal initial values.
* `solves_withInit` — the replaced tuple solves the scheme with the same source.
* `wpConst_eq_ofData` — the stability constant along the homotopy in terms of the structural
  data.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Dissertation.Aposteriori

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec
  Dissertation.WellPosedness.Enlarged Dissertation.Aposteriori.Spec Dissertation.CoupledFBSDEJ
  Dissertation.Law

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

end Dissertation.Aposteriori
