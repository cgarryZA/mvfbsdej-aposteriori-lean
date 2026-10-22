/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec9Rank
import APosteriori.BenchmarkRank

/-!
# §7.1.2 of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.sec9_rank_kernel_state` — a state perturbation in `ker G`.
* `APosteriori.Acceptance.sec9_rank_kernel_value` — a value perturbation in `ker Gᵀ`.
* `APosteriori.Acceptance.sec9_rank_kernel_state_hypotheses`,
  `APosteriori.Acceptance.sec9_rank_kernel_value_hypotheses` — nonzero kernel perturbations at
  `G = (1 0)` (`m = 1 < n = 2`) and `G = (1 0)ᵀ` (`m = 2 > n = 1`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver

universe u v w

/-- §7.1.2, a state perturbation in `ker G`. -/
theorem sec9_rank_kernel_state : APosteriori.PaperSpec.sec9_rank_kernel_state.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n m G abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Θπ Θ
    hπ hfπ hξ hker hY hZ hM
  have hX : ∀ k, ∀ᵐ ω ∂P, G *ᵥ (fun a => Θ.X a k ω) = G *ᵥ fun a => (Θπ.fwd a).X k ω :=
    fun k => (hker k).mono fun ω h => by
      rw [← sub_eq_zero, ← Matrix.mulVec_sub]
      exact h
  have hY' : ∀ k, ∀ᵐ ω ∂P, Gᵀ *ᵥ (fun c => Θ.Y c k ω) = Gᵀ *ᵥ fun c => (Θπ.bwd c).Y k ω :=
    fun k => by
      filter_upwards [ae_all_iff.mpr fun c => hY c k] with ω hω
      rw [show (fun c => Θ.Y c k ω) = fun c => (Θπ.bwd c).Y k ω from funext hω]
  obtain ⟨hb, hf, hg⟩ := HVecCand.eval_bench_ker (abar := abar) (cbar := cbar) (Gbar := Gbar)
    (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) (T := T) Θπ Θ hX hY'
  obtain ⟨hD, hE⟩ := HVecCand.Dpi_Epi_bench_ker (pos_of_div_pos_natCast hτ).le
    (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ) hπ hfπ hξ Θ hX hY' hZ hM
  have h0 : ∀ k, ∑ c, ∫ ω, (Θ.Y c k ω - (Θπ.bwd c).Y k ω) ^ 2 ∂P = 0 := fun k =>
    Finset.sum_eq_zero fun c _ => by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
      filter_upwards [hY c k] with ω hω
      rw [hω, sub_self]
      ring
  have h1 : ∀ i : Fin N, ∑ c, ∫ ω, ((Θ.Y c i.succ ω - (Θπ.bwd c).Y i.succ ω)
      - (Θ.Y c 0 ω - (Θπ.bwd c).Y 0 ω)) ^ 2 ∂P = 0 := fun i =>
    Finset.sum_eq_zero fun c _ => by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
      filter_upwards [hY c i.succ, hY c 0] with ω h1 h2
      rw [h1, h2, sub_self, sub_self, sub_self]
      ring
  refine ⟨hb, hf, hg, ?_, ?_⟩
  · rw [hE, h0, Finset.sup'_congr Finset.univ_nonempty rfl fun i _ => h1 i, Finset.sup'_const]
    ring
  · rw [hD, Finset.sup'_congr Finset.univ_nonempty rfl fun k _ => h0 k, Finset.sup'_const,
      add_zero]

/-- §7.1.2, a value perturbation in `ker Gᵀ`. -/
theorem sec9_rank_kernel_value : APosteriori.PaperSpec.sec9_rank_kernel_value.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n m G abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Θπ Θ
    hπ hfπ hξ hker hX hZ hM
  have hX' : ∀ k, ∀ᵐ ω ∂P, G *ᵥ (fun a => Θ.X a k ω) = G *ᵥ fun a => (Θπ.fwd a).X k ω :=
    fun k => by
      filter_upwards [ae_all_iff.mpr fun a => hX a k] with ω hω
      rw [show (fun a => Θ.X a k ω) = fun a => (Θπ.fwd a).X k ω from funext hω]
  have hY : ∀ k, ∀ᵐ ω ∂P, Gᵀ *ᵥ (fun c => Θ.Y c k ω) = Gᵀ *ᵥ fun c => (Θπ.bwd c).Y k ω :=
    fun k => (hker k).mono fun ω h => by
      rw [← sub_eq_zero, ← Matrix.mulVec_sub]
      exact h
  obtain ⟨hb, hf, hg⟩ := HVecCand.eval_bench_ker (abar := abar) (cbar := cbar) (Gbar := Gbar)
    (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) (T := T) Θπ Θ hX' hY
  obtain ⟨hD, hE⟩ := HVecCand.Dpi_Epi_bench_ker (pos_of_div_pos_natCast hτ).le
    (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ) hπ hfπ hξ Θ hX' hY hZ hM
  have h0 : ∀ k, ∑ a, ∫ ω, (Θ.X a k ω - (Θπ.fwd a).X k ω) ^ 2 ∂P = 0 := fun k =>
    Finset.sum_eq_zero fun a _ => by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
      filter_upwards [hX a k] with ω hω
      rw [hω, sub_self]
      ring
  have h1 : ∀ i : Fin N, ∑ a, ∫ ω, ((Θ.X a i.succ ω - (Θπ.fwd a).X i.succ ω)
      - (Θ.X a 0 ω - (Θπ.fwd a).X 0 ω)) ^ 2 ∂P = 0 := fun i =>
    Finset.sum_eq_zero fun a _ => by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
      filter_upwards [hX a i.succ, hX a 0] with ω h1 h2
      rw [h1, h2, sub_self, sub_self, sub_self]
      ring
  refine ⟨hb, hf, hg, ?_, ?_⟩
  · rw [hE, h0, Finset.sup'_congr Finset.univ_nonempty rfl fun i _ => h1 i, Finset.sup'_const]
    ring
  · rw [hD, Finset.sup'_congr Finset.univ_nonempty rfl fun k _ => h0 k, Finset.sup'_const,
      zero_add]

/-- **The hypotheses of the state case hold, with a nonzero perturbation.** At the exact solution
of `bench_instance_rank` for `G = (1 0)` (`m = 1 < n = 2`), the candidate whose state is shifted by
`e₂ ∈ ker G` has the backward states, the integrands and the martingale of the exact solution, and
`E|δX₀|² = 1`. -/
theorem sec9_rank_kernel_state_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (Θπ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 2 1)
      (Θ : HVecCand (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 2 1),
      Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ), 0] 0 (1 / 5) (1 / 5) 1 1 0 0)
          1
      ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] (fun _ _ => (0 : ℝ)) a)
      ∧ (∀ k, ∀ᵐ ω ∂P, !![(1 : ℝ), 0] *ᵥ (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = 0)
      ∧ (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k) ∧ (∀ c i, Θ.Z c i =ᵐ[P] (Θπ.bwd c).Z i)
      ∧ (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k)
      ∧ ∑ a, ∫ ω, (Θ.X a 0 ω - (Θπ.fwd a).X 0 ω) ^ 2 ∂P = 1 := by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θπ, hs, hf, h0⟩ :=
    bench_instance_rank two_ne_zero one_ne_zero _ rank_row
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θπ,
    Θπ.cand.shiftXVec ![0, 1], hs, hf, fun a => EventuallyEq.of_eq (h0 a),
    fun k => Eventually.of_forall fun ω => ?_, fun _ _ => EventuallyEq.rfl,
    fun _ _ => EventuallyEq.rfl, fun _ _ => EventuallyEq.rfl, ?_⟩
  · change !![(1 : ℝ), 0] *ᵥ (fun a => ((Θπ.fwd a).X k ω + ![0, 1] a) - (Θπ.fwd a).X k ω) = 0
    simp only [add_sub_cancel_left]
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change ∑ a, ∫ ω, (((Θπ.fwd a).X 0 ω + ![0, 1] a) - (Θπ.fwd a).X 0 ω) ^ 2 ∂P = 1
    simp [Fin.sum_univ_two]

/-- **The hypotheses of the value case hold, with a nonzero perturbation.** At the exact solution
of `bench_instance_rank` for `G = (1 0)ᵀ` (`m = 2 > n = 1`), the candidate whose backward state is
shifted by `e₂ ∈ ker Gᵀ` has the forward states, the integrands and the martingale of the exact
solution, and `E|δY_N|² = 1`. -/
theorem sec9_rank_kernel_value_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (Θπ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 2)
      (Θ : HVecCand (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 2),
      Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) !![(1 : ℝ); 0] 0 (1 / 5) (1 / 5) 1 1 0 0)
          1
      ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] (fun _ _ => (0 : ℝ)) a)
      ∧ (∀ k, ∀ᵐ ω ∂P, (!![(1 : ℝ); 0])ᵀ *ᵥ (fun c => Θ.Y c k ω - (Θπ.bwd c).Y k ω) = 0)
      ∧ (∀ a k, Θ.X a k =ᵐ[P] (Θπ.fwd a).X k) ∧ (∀ c i, Θ.Z c i =ᵐ[P] (Θπ.bwd c).Z i)
      ∧ (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k)
      ∧ ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - (Θπ.bwd c).Y (Fin.last N) ω) ^ 2 ∂P = 1 := by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θπ, hs, hf, h0⟩ :=
    bench_instance_rank one_ne_zero two_ne_zero _ rank_col
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θπ,
    Θπ.cand.shiftYVec ![0, 1], hs, hf, fun a => EventuallyEq.of_eq (h0 a),
    fun k => Eventually.of_forall fun ω => ?_, fun _ _ => EventuallyEq.rfl,
    fun _ _ => EventuallyEq.rfl, fun _ _ => EventuallyEq.rfl, ?_⟩
  · change (!![(1 : ℝ); 0])ᵀ *ᵥ (fun c => ((Θπ.bwd c).Y k ω + ![0, 1] c) - (Θπ.bwd c).Y k ω)
      = 0
    simp only [add_sub_cancel_left]
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change ∑ c, ∫ ω, (((Θπ.bwd c).Y (Fin.last N) ω + ![0, 1] c)
      - (Θπ.bwd c).Y (Fin.last N) ω) ^ 2 ∂P = 1
    simp [Fin.sum_univ_two]

end APosteriori.Acceptance
