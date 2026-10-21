/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec9RankRange
import APosteriori.RangeResponse
import APosteriori.Acceptance.AppDCertificates

/-!
# §9.1.2 of the a-posteriori paper: range perturbations, proofs

## Main statements

* `APosteriori.Acceptance.sec9_rank_range_state` — a state perturbation in `ran Gᵀ`.
* `APosteriori.Acceptance.sec9_rank_range_state_hypotheses` — the constant perturbation
  `(1, 1/2) = Gᵀ 1` at the `m < n` matrix `G = (1 1/2)` of Table 10's rank row, with
  `ā = c̄ = Ḡ = 3/20`.
* `APosteriori.Acceptance.sec9_rank_range_state_respond_hypotheses` — at the same matrix and
  couplings, a perturbation `(1, 1/2) ξ` along `ran Gᵀ` with `ξ` of mean zero, not almost surely
  zero, that leaves the drift unchanged at every node and changes the driver and the terminal
  value.
* `APosteriori.Acceptance.not_sec9_rank_range_state_respond` — not every state perturbation
  along `ran Gᵀ` changes the drift.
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

/-- §9.1.2, a state perturbation in `ran Gᵀ`. -/
theorem sec9_rank_range_state : APosteriori.PaperSpec.sec9_rank_range_state.{u, v, w} := by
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

/-- **A range perturbation of mean zero leaves the drift unchanged.** At an exact solution
(`bench_instance_rank_coupled_gt`) of the linear benchmark on a grid of `N ≥ 2` steps for the
`m < n` rank-case matrix `G = (1 1/2)` (`m = 1 < n = 2`), `ā = c̄ = Ḡ = 3/20`, `β₁ = β₂ = 1`,
`σ₀ = h₀ = 0`, `ν = δ₀`, `T = 1`, which meets the determinant condition of Remark D.2
(`tab_certcard_rank_geometry`), let `ξ` be the increment over the first step of a nonzero
deterministic integrand: square integrable, of mean zero, measurable at `t₁` and not almost surely
zero. The candidate with the backward states, the integrands and the martingale of the exact
solution and states shifted by `δXₖ = (1, 1/2) ξ = Gᵀ ξ ∈ ran Gᵀ` at the nodes `k ≥ 1` (and
`δX₀ = 0`) meets the hypotheses of `sec9_rank_range_state_respond`, with `ā ≠ 0`, `β₂ ≠ 0`,
`β₂ + c̄ ≠ 0` and `1 + Ḡ ≠ 0`; its perturbation has mean zero at every node and is not almost
surely zero at the node `t₁ < T`; and the drift read along it is almost surely the drift read
along the exact solution at every node, while the driver at that node and the terminal value
change. -/
theorem sec9_rank_range_state_respond_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (Θπ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 2 1)
      (Θ : HVecCand (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 2 1) (i : Fin N),
      (1 : ℕ) < 2 ∧ (3 / 20 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ (1 : ℝ) + 3 / 20 ≠ 0
      ∧ (1 : ℝ) + 3 / 20 ≠ 0
      ∧ Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2] (3 / 20) (3 / 20)
          (3 / 20) 1 1 0 0) 1
      ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] (fun _ _ => (0 : ℝ)) a)
      ∧ (∀ k, ∀ᵐ ω ∂P, ∃ y : Fin 1 → ℝ,
          (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = (!![(1 : ℝ), 1 / 2])ᵀ *ᵥ y)
      ∧ (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k) ∧ (∀ c i, Θ.Z c i =ᵐ[P] (Θπ.bwd c).Z i)
      ∧ (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k)
      ∧ (∀ a k, ∫ ω, (Θ.X a k ω - (Θπ.fwd a).X k ω) ∂P = 0)
      ∧ (¬ ∀ᵐ ω ∂P, (fun a => Θ.X a i.castSucc ω - (Θπ.fwd a).X i.castSucc ω) = 0)
      ∧ (∀ j a, Θ.toTuple.evalB (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2]
            (3 / 20) (3 / 20) (3 / 20) 1 1 0 0) 1 j a
          =ᵐ[P] Θπ.evalB (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2]
            (3 / 20) (3 / 20) (3 / 20) 1 1 0 0) 1 j a)
      ∧ (¬ ∀ c, Θ.toTuple.evalF (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2]
            (3 / 20) (3 / 20) (3 / 20) 1 1 0 0) 1 i c
          =ᵐ[P] Θπ.evalF (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2]
            (3 / 20) (3 / 20) (3 / 20) 1 1 0 0) 1 i c)
      ∧ ¬ ∀ c, Θ.toTuple.evalG (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2]
            (3 / 20) (3 / 20) (3 / 20) 1 1 0 0) c
          =ᵐ[P] Θπ.evalG (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 1 / 2]
            (3 / 20) (3 / 20) (3 / 20) 1 1 0 0) c := by
  obtain ⟨hr, -, -, hd, -, -⟩ := tab_certcard_rank_geometry
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θπ, hN, hs, hf, h0⟩ :=
    bench_instance_rank_coupled_gt 1 two_ne_zero one_ne_zero !![(1 : ℝ), 1 / 2] (hr.trans rfl)
      (abar := 3 / 20) (cbar := 3 / 20) (Gbar := 3 / 20) (by norm_num) hd
  have hN0 : 0 < N := NeZero.pos N
  obtain ⟨ξ, hξm, hξL, hξ0, hξne⟩ :=
    (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N).exists_increment ⟨0, hN0⟩
  let δ : Fin 2 → Fin (N + 1) → Ω → ℝ := fun a k ω =>
    if k = 0 then 0 else ![(1 : ℝ), 1 / 2] a * ξ ω
  have hδL : ∀ a k, MemLp (δ a k) 2 P := fun a k => by
    by_cases hk : k = 0
    · simp only [δ, hk, if_true]
      exact MemLp.zero
    · simp only [δ, hk, if_false]
      exact hξL.const_mul _
  have hδm : ∀ a k, StronglyMeasurable[(levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N).ℱ k]
      (δ a k) := fun a k => by
    by_cases hk : k = 0
    · simp only [δ, hk, if_true]
      exact stronglyMeasurable_const
    · simp only [δ, hk, if_false]
      have hle : (⟨0, hN0⟩ : Fin N).succ ≤ k := by
        have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext (by simpa using h))
        rw [Fin.le_iff_val_le_val]
        simp only [Fin.val_succ]
        omega
      exact (hξm.mono ((levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N).mono hle)).const_mul _
  set Θ := Θπ.cand.shiftX δ hδL hδm with hΘ
  have hdiff : ∀ a k ω, Θ.X a k ω - (Θπ.fwd a).X k ω = δ a k ω := fun a k ω =>
    add_sub_cancel_left _ _
  have hran : ∀ k, ∀ᵐ ω ∂P, ∃ y : Fin 1 → ℝ,
      (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = (!![(1 : ℝ), 1 / 2])ᵀ *ᵥ y := fun k =>
    Eventually.of_forall fun ω => ⟨![if k = 0 then 0 else ξ ω], by
      funext a
      rw [hdiff]
      by_cases hk : k = 0 <;> fin_cases a <;> simp [δ, hk, Matrix.mulVec, dotProduct]⟩
  have hmean : ∀ a k, ∫ ω, (Θ.X a k ω - (Θπ.fwd a).X k ω) ∂P = 0 := fun a k => by
    simp only [hdiff]
    by_cases hk : k = 0
    · simp [δ, hk]
    · simp only [δ, hk, if_false]
      rw [integral_const_mul, hξ0, mul_zero]
  obtain ⟨hb, hf', hg'⟩ := HVecCand.eval_bench_range (abar := 3 / 20) (cbar := 3 / 20)
    (Gbar := 3 / 20) (β₁ := 1) (β₂ := 1) (σ₀ := 0) (h₀ := 0) (T := 1) Θπ Θ hran
    (fun _ _ => EventuallyEq.rfl)
  have hGδ : ∀ k ω, k ≠ 0 →
      (!![(1 : ℝ), 1 / 2] *ᵥ fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) 0 = 5 / 4 * ξ ω :=
    fun k ω hk => by
      simp only [hdiff, δ, hk, if_false]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  have hGm : ∀ k, (!![(1 : ℝ), 1 / 2] *ᵥ fun a => ∫ ω, (Θ.X a k ω - (Θπ.fwd a).X k ω) ∂P) = 0 :=
    fun k => by
      simp only [hmean]
      exact Matrix.mulVec_zero _
  have hξne' : ¬ (fun ω => 5 / 4 * ξ ω) =ᵐ[P] 0 := fun h => hξne (by
    filter_upwards [h] with ω hω
    simpa using hω)
  have h1 : (1 : ℕ) < N := hN
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θπ, Θ, ⟨1, h1⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hs, hf,
    fun a => EventuallyEq.of_eq (h0 a), hran, fun _ _ => EventuallyEq.rfl,
    fun _ _ => EventuallyEq.rfl, fun _ _ => EventuallyEq.rfl, hmean, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hξne
    filter_upwards [h] with ω hω
    have := congrFun hω 0
    rw [hdiff] at this
    have hk : (⟨1, h1⟩ : Fin N).castSucc ≠ 0 := by
      rw [Ne, Fin.ext_iff]
      simp
    simpa [δ, hk] using this
  · intro j a
    filter_upwards [hb j a] with ω hω
    rw [hω, hmean, mul_zero, add_zero]
  · intro h
    apply hξne'
    have hk : (⟨1, h1⟩ : Fin N).castSucc ≠ 0 := by
      rw [Ne, Fin.ext_iff]
      simp
    filter_upwards [hf' ⟨1, h1⟩ 0, h 0] with ω hω hω'
    rw [hω', hGδ _ _ hk, hGm] at hω
    simpa using hω
  · intro h
    apply hξne'
    have hk : Fin.last N ≠ 0 := by
      rw [Ne, Fin.ext_iff]
      simp
      omega
    filter_upwards [hg' 0, h 0] with ω hω hω'
    rw [hω', hGδ _ _ hk, hGm] at hω
    simpa using hω

/-- §9.1.2, "whereas all three coefficients respond along `ran(G*)`", read as: every state
perturbation along `ran Gᵀ` changes the drift, the driver and the terminal value. The perturbation
of mean zero of `sec9_rank_range_state_respond_hypotheses` leaves the drift unchanged. -/
theorem not_sec9_rank_range_state_respond :
    ¬ APosteriori.PaperSpec.sec9_rank_range_state_respond.{0, 0, w} := fun h => by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θπ, Θ, i, hnm, ha, hβ, hβc, hG, hs, hf, h0, hran, hY,
    hZ, hM, -, hi, hb, -, -⟩ := sec9_rank_range_state_respond_hypotheses.{w}
  exact ((h ⊥ (Measure.dirac (0 : ℝ)) P D bot_le hind₀ 1 N hτ !![(1 : ℝ), 1 / 2] (3 / 20)
    (3 / 20) (3 / 20) 1 1 0 0 (fun _ _ => 0) Θπ Θ hnm ha hβ hβc hG hs hf h0 hran hY hZ
    hM).1 i hi).1 (hb i)

/-- §9.1.2, "whereas all three coefficients respond along `ran(G*)`", for deterministic
perturbations. -/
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
