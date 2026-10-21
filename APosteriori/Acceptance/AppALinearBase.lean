/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppA
import APosteriori.HVecLinearUniqueness

/-!
# The linear base case of Appendix A.3(ii) for every coupling matrix

The scheme of the linear generator `C_lin = (−β₁ Gᵀy, −β₁ Gᵀz, −β₁ Gᵀu, β₂ Gx, Gx)`, `β₁, β₂ ≥ 0`,
has at most one solution for a given source and initial value, for every `G`, without a rank
condition. The difference of two solutions solves the scheme with zero source and zero initial
value. Along it the backward state is decoupled by the matrix Riccati iterates, `Yᵢ = Pᵢ Xᵢ`:
taking conditional expectations of the two Euler relations gives
`(I + β₁τ P_{i+1} Gᵀ) Yᵢ = (P_{i+1} + β₂τ G) Xᵢ` with an invertible left factor. The martingale
parts then give `Iᵢ((I + β₁ P_{i+1} Gᵀ) Zᵢ) + ΔMᵢ = 0` with `ΔMᵢ` orthogonal to the increments,
so `ΔMᵢ = 0` and, `I + β₁ P_{i+1} Gᵀ` being invertible, `Zᵢ = 0`; the forward relation then
propagates `X₀ = 0` to every node. With the existence and the bound of the Riccati construction
this is Appendix A.3(ii).

## Main statements

* `APosteriori.Acceptance.app_wp_linear_base` — Appendix A.3(ii).
-/

open MeasureTheory ProbabilityTheory Filter Matrix

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec
  APosteriori.CoupledFBSDEJ APosteriori APosteriori.OneStep

universe u v w

/-- Appendix A.3(ii): for every coupling matrix and `β₁, β₂ ≥ 0`, on every grid with `τ ≤ 1` and
`τ ‖G‖ (β₁ β₂)^{1/2} ≤ 1`, the scheme of the linear generator is well posed for every source and
every initial datum, and every solution satisfies the source/datum bound uniform in the mesh. -/
theorem app_wp_linear_base : APosteriori.PaperSpec.app_wp_linear_base.{u, v, w} := by
  refine ⟨fun g β₁ β₂ T => max 1 (linBaseConst g β₁ β₂ T), ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT G β₁ β₂ hβ₁ hβ₂
  refine ⟨one_pos.trans_le (le_max_left _ _), ?_⟩
  intro N _ hτ hτ1 hmesh
  have hNT := (natCast_mul_levyL2GridDriversEnl_τ 𝒢₀ D h𝒢₀ hind₀ hτ).le
  have huniq : ∀ (s : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
      (Θ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
      Θ.Solves (linearGenerator G β₁ β₂ : Coeffs ν n m d) T s →
      Θ'.Solves (linearGenerator G β₁ β₂ : Coeffs ν n m d) T s →
      (∀ a, (Θ.fwd a).X 0 =ᵐ[P] (Θ'.fwd a).X 0) →
      (∀ a k, (Θ.fwd a).X k =ᵐ[P] (Θ'.fwd a).X k) ∧ (∀ c k, (Θ.bwd c).Y k =ᵐ[P] (Θ'.bwd c).Y k)
        ∧ (∀ c i, (Θ.bwd c).Z i =ᵐ[P] (Θ'.bwd c).Z i)
        ∧ ∀ c k, (Θ.bwd c).M k =ᵐ[P] (Θ'.bwd c).M k := by
    intro s Θ Θ' h h' h0
    have hs : (s - s).AEEq HVecPert.zero :=
      ⟨fun a i => Eventually.of_forall fun ω => by simp [HVecPert.zero, HFwdPert.zero],
        fun a i => Eventually.of_forall fun ω => by simp [HVecPert.zero, HFwdPert.zero],
        fun c i => Eventually.of_forall fun ω => by simp [HVecPert.zero, HBwdPert.zero],
        fun c => Eventually.of_forall fun ω => by simp [HVecPert.zero, HBwdPert.zero]⟩
    have hz := (HVecTuple.solves_sub_linearGenerator h h').congr_source hs
    obtain ⟨hX, hY, hZ, hM⟩ := eq_zero_of_solves_zero hz hβ₁ hβ₂ fun a => by
      filter_upwards [h0 a] with ω hω
      change (Θ.fwd a).X 0 ω - (Θ'.fwd a).X 0 ω = 0
      rw [hω, sub_self]
    refine ⟨fun a k => ?_, fun c k => ?_, fun c i => ?_, fun c k => ?_⟩
    · filter_upwards [hX a k] with ω hω
      exact sub_eq_zero.mp hω
    · filter_upwards [hY c k] with ω hω
      exact sub_eq_zero.mp hω
    · filter_upwards [hZ c i] with ω hω
      exact sub_eq_zero.mp hω
    · filter_upwards [hM c k] with ω hω
      exact sub_eq_zero.mp hω
  refine ⟨fun s ξ h2 hξm => ?_, fun s Θ h => ?_⟩
  · obtain ⟨Θ, hΘ, -, h0⟩ := HVecTuple.exists_solves_linearGenerator G T hβ₁ hβ₂ s h2 hξm
    refine ⟨Θ, hΘ, fun a => Filter.EventuallyEq.of_eq (h0 a), fun Θ' hΘ' h0' => ?_⟩
    obtain ⟨hX, hY, hZ, hM⟩ := huniq s Θ Θ' hΘ hΘ'
      fun a => (Filter.EventuallyEq.of_eq (h0 a)).trans (h0' a).symm
    exact cand_Dpi_eq_zero_of_ae hX hY hZ fun c => hM c _
  · obtain ⟨Θ₀, hs₀, -, h0₀, hbd⟩ := HVecTuple.exists_solves_linearGenerator_le G hβ₁ hβ₂ s
      (fun a => (Θ.fwd a).memLp_X 0) (fun a => (Θ.fwd a).adapted_X 0) hτ1 hmesh hNT
    obtain ⟨hX, hY, hZ, hM⟩ := huniq s Θ Θ₀ h hs₀ fun a => Filter.EventuallyEq.of_eq (h0₀ a).symm
    have eX : (fun k => ∑ a, ∫ ω, (Θ.fwd a).X k ω ^ 2 ∂P)
        = fun k => ∑ a, ∫ ω, (Θ₀.fwd a).X k ω ^ 2 ∂P := funext fun k =>
      Finset.sum_congr rfl fun a _ => integral_congr_ae ((hX a k).fun_comp (· ^ 2))
    have eY : (fun k => ∑ c, ∫ ω, (Θ.bwd c).Y k ω ^ 2 ∂P)
        = fun k => ∑ c, ∫ ω, (Θ₀.bwd c).Y k ω ^ 2 ∂P := funext fun k =>
      Finset.sum_congr rfl fun c _ => integral_congr_ae ((hY c k).fun_comp (· ^ 2))
    have eZ : ∀ i, ∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂P = ∑ c, ∫ ω, ‖(Θ₀.bwd c).Z i ω‖ ^ 2 ∂P :=
      fun i => Finset.sum_congr rfl fun c _ =>
        integral_congr_ae ((hZ c i).fun_comp fun z => ‖z‖ ^ 2)
    have eM : ∑ c, ∫ ω, (Θ.bwd c).M (Fin.last N) ω ^ 2 ∂P
        = ∑ c, ∫ ω, (Θ₀.bwd c).M (Fin.last N) ω ^ 2 ∂P :=
      Finset.sum_congr rfl fun c _ => integral_congr_ae ((hM c _).fun_comp (· ^ 2))
    have hdata : 0 ≤ ∑ a, ∫ ω, (Θ.fwd a).X 0 ω ^ 2 ∂P + s.pζ + s.normSq :=
      add_nonneg (add_nonneg (Finset.sum_nonneg fun a _ => integral_nonneg fun _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (HVecPert.normSq_nonneg _)
    rw [eX, eY, eM]
    simp only [eZ]
    exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdata)

end APosteriori.Acceptance
