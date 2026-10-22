/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecDpiTuple
import APosteriori.HVecContinuationStep
import APosteriori.HVecCandSub
import APosteriori.HVecRiccati
import APosteriori.BenchmarkInstances

/-!
# Replacing the initial value of a solution

Replacing the initial forward states of a solution of the scheme by almost everywhere equal ones
gives a solution with the same source.

## Main definitions

* `withInit` — a tuple with its initial forward states replaced.

## Main statements

* `solves_withInit` — the replaced tuple solves the scheme with the same source.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

section ContStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))} {T L : ℝ}
  {ℱ : Filtration ℝ mΩ} {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ : ℝ} {C : Coeffs ν n m d}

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

end APosteriori
