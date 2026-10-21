/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec9RankRange
import Dissertation.Aposteriori.RangeEffectivity
import Dissertation.Acceptance.B.AppDCertificates

/-!
# §9.1.2 of the a-posteriori paper: range perturbations, proofs

## Main statements

* `Dissertation.Acceptance.B.sec9_rank_range_state` — a state perturbation in `ran Gᵀ`.
* `Dissertation.Acceptance.B.sec9_rank_range_state_hypotheses` — the constant perturbation
  `(1, 1/2) = Gᵀ 1` at the `m < n` matrix `G = (1 1/2)` of Table 10's rank row, with
  `ā = c̄ = Ḡ = 3/20`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori LevyStochCalc.Driver

universe u v w

/-- §9.1.2, a state perturbation in `ran Gᵀ`. -/
theorem sec9_rank_range_state : PaperSpec.B.sec9_rank_range_state.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n m G abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Θπ Θ
    _ _ _ hran hY _ _
  obtain ⟨hb, hf, hg⟩ := HVecCand.eval_bench_range (abar := abar) (cbar := cbar) (Gbar := Gbar)
    (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) (T := T) Θπ Θ hran hY
  exact ⟨hb, hf, hg, fun _ hy => transpose_mulVec_eq_zero hy⟩

/-- **The hypotheses hold, with a nonzero perturbation of nonzero mean.** At an exact solution
(`bench_instance_rank_coupled`) of the linear benchmark for the `m < n` rank-case matrix
`G = (1 1/2)` (`m = 1 < n = 2`), `ā = c̄ = Ḡ = 3/20`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 0`, `ν = δ₀`,
`T = 1`, which meets the determinant condition of Remark D.2 (`tab_certcard_rank_geometry`), the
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

end Dissertation.Acceptance.B
