/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec9RankRange
import APosteriori.RangeResponse
import APosteriori.Acceptance.AppDCertificates

/-!
# §7.1.2 of the a-posteriori paper: range perturbations, proofs

## Main statements

* `APosteriori.Acceptance.sec9_rank_range_state` — a state perturbation in `ran Gᵀ`.
* `APosteriori.Acceptance.sec9_rank_range_state_hypotheses` — the constant perturbation
  `(1, 1/2) = Gᵀ 1` at the `m < n` matrix `G = (1 1/2)` of the vector rank cases of Remark D.1, with
  `ā = c̄ = Ḡ = 3/20`.
* `APosteriori.Acceptance.sec9_rank_range_state_respond_det` — a deterministic state
  perturbation in `ran Gᵀ` changes the drift, the driver and the terminal value where it is
  nonzero.
* `APosteriori.Acceptance.sec9_rank_range_state_respond_det_hypotheses` — the constant
  perturbation `(1, 1/2) = Gᵀ 1` at the same matrix and couplings, which changes all three.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver

universe u v w

/-- §7.1.2, a state perturbation in `ran Gᵀ`. -/
theorem sec9_rank_range_state : APosteriori.PaperSpec.sec9_rank_range_state.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n m G abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Θπ Θ
    _ _ _ hran hY _ _
  obtain ⟨hb, hf, hg⟩ := HVecCand.eval_bench_range (abar := abar) (cbar := cbar) (Gbar := Gbar)
    (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) (T := T) Θπ Θ hran hY
  exact ⟨hb, hf, hg, fun _ hy => transpose_mulVec_eq_zero hy⟩

/-- **The hypotheses hold, with a nonzero perturbation of nonzero mean.** At an exact solution
(`bench_instance_rank_coupled`) of the linear benchmark for the `m < n` rank-case matrix
`G = (1 1/2)` (`m = 1 < n = 2`), `ā = c̄ = Ḡ = 3/20`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 0`, `ν = δ₀`,
`T = 1`, which meets the determinant condition of Remark D.1 (`tab_certcard_rank_geometry`), the
candidate whose states are shifted by `(1, 1/2) = Gᵀ 1 ∈ ran Gᵀ` has the backward states, the
integrands and the martingale of the exact solution, and its perturbation is `(1, 1/2)` at every
node and sample point. -/
theorem sec9_rank_range_state_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (Θπ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 2 1)
      (Θ : HVecCand (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 2 1),
      Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2] (3 / 20) (3 / 20)
          (3 / 20) 1 1 0 0) 1
      ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] (fun _ _ => (0 : ℝ)) a)
      ∧ (∀ k, ∀ᵐ ω ∂P, ∃ y : Fin 1 → ℝ,
          (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = (!![(1 : ℝ), 1 / 2])ᵀ *ᵥ y)
      ∧ (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k) ∧ (∀ c i, Θ.Z c i =ᵐ[P] (Θπ.bwd c).Z i)
      ∧ (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k)
      ∧ ∀ k ω, (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = ![1, 1 / 2] := by
  obtain ⟨hr, -, -, hd, -, -⟩ := tab_certcard_rank_geometry
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θπ, hs, hf, h0⟩ :=
    bench_instance_rank_coupled two_ne_zero one_ne_zero !![(1 : ℝ), 1 / 2] (hr.trans rfl)
      (abar := 3 / 20) (cbar := 3 / 20) (Gbar := 3 / 20) (by norm_num) hd
  have hδ : ∀ k ω, (fun a => (Θπ.cand.shiftXVec ![1, 1 / 2]).X a k ω - (Θπ.fwd a).X k ω)
      = ![1, 1 / 2] := fun k ω => by
    change (fun a => ((Θπ.fwd a).X k ω + ![1, 1 / 2] a) - (Θπ.fwd a).X k ω) = _
    simp only [add_sub_cancel_left]
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θπ,
    Θπ.cand.shiftXVec ![1, 1 / 2], hs, hf, fun a => EventuallyEq.of_eq (h0 a),
    fun k => Eventually.of_forall fun ω => ⟨![1], ?_⟩, fun _ _ => EventuallyEq.rfl,
    fun _ _ => EventuallyEq.rfl, fun _ _ => EventuallyEq.rfl, hδ⟩
  rw [hδ]
  ext a
  fin_cases a <;> simp [Matrix.mulVec, dotProduct]

/-- §7.1.2, "whereas all three coefficients respond to deterministic perturbations along
`ran(G*)`". -/
theorem sec9_rank_range_state_respond_det :
    APosteriori.PaperSpec.sec9_rank_range_state_respond_det.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n m G abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Θπ Θ δ
    habar hf hg _ _ _ hδ hX hY _ _
  exact HVecCand.bench_range_det_respond Θπ Θ hδ hX hY habar hf hg

/-- **The hypotheses hold, and all three coefficients change.** At the exact solution and the
candidate of `sec9_rank_range_state_hypotheses` (`G = (1 1/2)`, `ā = c̄ = Ḡ = 3/20`,
`β₁ = β₂ = 1`), the couplings satisfy `ā ≠ 0`, `β₂ + c̄ ≠ 0` and `1 + Ḡ ≠ 0`, the perturbation is
the deterministic `δₖ = (1, 1/2) = Gᵀ 1 ≠ 0` at every node, and the drift, the driver and the
terminal value read along the candidate all differ from those read along the exact solution. -/
theorem sec9_rank_range_state_respond_det_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (Θπ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 2 1)
      (Θ : HVecCand (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 2 1),
      (3 / 20 : ℝ) ≠ 0 ∧ (1 : ℝ) + 3 / 20 ≠ 0 ∧ (1 : ℝ) + 3 / 20 ≠ 0
      ∧ Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2] (3 / 20) (3 / 20)
          (3 / 20) 1 1 0 0) 1
      ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] (fun _ _ => (0 : ℝ)) a)
      ∧ (∃ y : Fin 1 → ℝ, ![(1 : ℝ), 1 / 2] = (!![(1 : ℝ), 1 / 2])ᵀ *ᵥ y)
      ∧ (∀ k, ∀ᵐ ω ∂P, (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = ![1, 1 / 2])
      ∧ (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k) ∧ (∀ c i, Θ.Z c i =ᵐ[P] (Θπ.bwd c).Z i)
      ∧ (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k)
      ∧ ![(1 : ℝ), 1 / 2] ≠ 0
      ∧ (∀ i, (¬ ∀ a, Θ.toTuple.evalB (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2]
            (3 / 20) (3 / 20) (3 / 20) 1 1 0 0) 1 i a
          =ᵐ[P] Θπ.evalB (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2]
            (3 / 20) (3 / 20) (3 / 20) 1 1 0 0) 1 i a)
        ∧ ¬ ∀ c, Θ.toTuple.evalF (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2]
            (3 / 20) (3 / 20) (3 / 20) 1 1 0 0) 1 i c
          =ᵐ[P] Θπ.evalF (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2]
            (3 / 20) (3 / 20) (3 / 20) 1 1 0 0) 1 i c)
      ∧ ¬ ∀ c, Θ.toTuple.evalG (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2]
            (3 / 20) (3 / 20) (3 / 20) 1 1 0 0) c
          =ᵐ[P] Θπ.evalG (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2]
            (3 / 20) (3 / 20) (3 / 20) 1 1 0 0) c := by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θπ, Θ, hs, hf, h0, -, hY, hZ, hM, hδ⟩ :=
    sec9_rank_range_state_hypotheses
  have hy : ∃ y : Fin 1 → ℝ, ![(1 : ℝ), 1 / 2] = (!![(1 : ℝ), 1 / 2])ᵀ *ᵥ y := ⟨![1], by
    ext a
    fin_cases a <;> simp [Matrix.mulVec, dotProduct]⟩
  have hX : ∀ k, ∀ᵐ ω ∂P, (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = ![1, 1 / 2] :=
    fun k => Eventually.of_forall (hδ k)
  have hne : ![(1 : ℝ), 1 / 2] ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  obtain ⟨hbf, hg⟩ := HVecCand.bench_range_det_respond (abar := 3 / 20) (cbar := 3 / 20)
    (Gbar := 3 / 20) (β₁ := 1) (β₂ := 1) (σ₀ := 0) (h₀ := 0) (T := 1) Θπ Θ
    (δ := fun _ => ![1, 1 / 2]) (fun _ => hy) hX hY (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θπ, Θ,
    by norm_num, by norm_num, by norm_num, hs, hf, h0, hy, hX, hY, hZ, hM, hne,
    fun i => hbf i hne, hg hne⟩

end APosteriori.Acceptance
