/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppALinearBase
import APosteriori.HVecHomotopyData
import APosteriori.HVecLinearUniqueness

/-!
# Appendix A.3(ii) of the a-posteriori paper: proof for the linear base case

The scheme of the linear generator `C_lin = (−β₁ Gᵀy, −β₁ Gᵀz, −β₁ Gᵀu, β₂ Gx, Gx)`,
`β₁, β₂ ≥ 0`, has on every grid a solution for every square-integrable adapted source and every
square-integrable `ℱ₀`-measurable initial datum, from the Riccati construction. For a given
source and initial value the solution is unique up to almost sure agreement: the difference of
two solutions solves the scheme with zero source and zero initial value, along it the backward
state is decoupled by the matrix Riccati iterates, `Yᵢ = Pᵢ Xᵢ`, the martingale parts force
`Zᵢ = 0` and `ΔMᵢ = 0`, and the forward relation propagates `X₀ = 0` to every node. In particular
every solution with zero source and zero initial value vanishes almost surely.

The level `λ = 0` of the homotopy `(1 − λ) C_lin + λ C` is `C_lin`. It satisfies the joint Borel
measurability of §2.2, the origin values of Assumption 2.2, Assumptions 2.3 and 2.5 with the
constants `L' = max(L, β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`, `min(1, α)`, `β₁, β₂` and the matrix `G`, and
Convention 3.1 with `L'` on every grid on which `C` satisfies Convention 3.1. Below `τ*_stab`, the
two-source form of Proposition 3.5 for `C_lin`, applied to a solution with zero source and zero
initial value and to a solution `Θ` with source `s`, bounds the true discrete error of the first
against `Θ`, which is the `𝒮_π`-norm energy of `Θ`, by `C_stab (E|X₀|² + E|ζ|² + 𝒫(s))`.

## Main statements

* `APosteriori.Acceptance.gridWP_linearGenerator` — the scheme of the linear generator is well
  posed on every grid.
* `APosteriori.Acceptance.app_wp_linear_base_stab` — Appendix A.3(ii).
-/

open MeasureTheory ProbabilityTheory Filter MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
        MVFBSDEJ.WellPosedness.Enlarged

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori APosteriori.Spec LevyStochCalc.Driver

universe u v w

/-- Perturbation data minus the zero perturbation data are the perturbation data. -/
private theorem sub_zero_hVecPert {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N n m : ℕ}
    {D : HGridDrivers μ N H} (s : HVecPert D n m) : s - HVecPert.zero = s := by
  obtain ⟨f, b⟩ := s
  change HVecPert.mk (fun a => f a - HFwdPert.zero) (fun c => b c - HBwdPert.zero) = ⟨f, b⟩
  congr 1
  · funext a
    obtain ⟨χ, γ, _, _, _, _⟩ := f a
    change HFwdPert.mk (fun i => χ i - 0) (fun i => γ i - 0) _ _ _ _ = _
    congr 1 <;> funext i <;> exact sub_zero _
  · funext c
    obtain ⟨φ, ζ, _, _, _, _⟩ := b c
    change HBwdPert.mk (fun i => φ i - 0) (ζ - 0) _ _ _ _ = _
    congr 1
    · funext i
      exact sub_zero _
    · exact sub_zero _

/-- The scheme of the linear generator `(−β₁ Gᵀy, −β₁ Gᵀz, −β₁ Gᵀu, β₂ Gx, Gx)`, `β₁, β₂ ≥ 0`,
is well posed on every grid of the enlarged filtration: it has a solution for every
square-integrable adapted source and every square-integrable `ℱ₀`-measurable initial datum, and two
solutions with the same source and initial value agree almost surely. -/
theorem gridWP_linearGenerator {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {E : Type v} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
    {T : ℝ} {N : ℕ} [NeZero N] (hτ : 0 < T / N) (G : Matrix (Fin m) (Fin n) ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    APosteriori.PaperSpec.GridWP (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N)
      (linearGenerator G β₁ β₂ : Coeffs ν n m d) T := by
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
  intro s ξ h2 hξm
  obtain ⟨Θ, hΘ, -, h0⟩ := HVecTuple.exists_solves_linearGenerator G T hβ₁ hβ₂ s h2 hξm
  refine ⟨Θ, hΘ, fun a => Filter.EventuallyEq.of_eq (h0 a), fun Θ' hΘ' h0' => ?_⟩
  obtain ⟨hX, hY, hZ, hM⟩ := huniq s Θ Θ' hΘ hΘ'
    fun a => (Filter.EventuallyEq.of_eq (h0 a)).trans (h0' a).symm
  exact cand_Dpi_eq_zero_of_ae hX hY hZ fun c => hM c _

/-- Appendix A.3(ii), the linear base case. -/
theorem app_wp_linear_base_stab : APosteriori.PaperSpec.app_wp_linear_base_stab.{u, v, w} := by
  intro τs Cs hP Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22
    h23 hG h25
  obtain ⟨-, hMT, hc⟩ := (assumption25_iff hJ h23).mp h25
  have hβ₁ := hc.β₁_nonneg
  have hβ₂ := hc.β₂_nonneg
  dsimp only
  intro N _ hτ
  refine ⟨fun s ξ h2 hξm => ?_, fun h31 hτs =>
    ⟨gridWP_linearGenerator 𝒢₀ D h𝒢₀ hind₀ hτ G hβ₁ hβ₂, fun s Θ h => ?_⟩⟩
  · obtain ⟨Θ, hΘ, -, h0⟩ := HVecTuple.exists_solves_linearGenerator G T hβ₁ hβ₂ s h2 hξm
    exact ⟨Θ, hΘ, fun a => Filter.EventuallyEq.of_eq (h0 a)⟩
  -- The zero solution, with zero source and zero initial value.
  obtain ⟨Θ₀, hs₀, -, h0₀⟩ := HVecTuple.exists_solves_linearGenerator G T hβ₁ hβ₂
    (HVecPert.zero : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
    (ξ₀ := fun _ _ => 0) (fun _ => MemLp.zero) (fun _ => stronglyMeasurable_const)
  obtain ⟨hX₀, hY₀, hZ₀, hM₀⟩ := eq_zero_of_solves_zero hs₀ hβ₁ hβ₂ fun a =>
    Filter.EventuallyEq.of_eq (h0₀ a)
  -- The standing assumptions at the level `λ = 0` of the homotopy.
  have hT0 : (0 : ℝ) ≤ T := hT.le
  have hN := h31.nodeHyps h23.terminal hMT
  have hD := levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ
  have e0 := Coeffs.interp_zero (linearGenerator G β₁ β₂ : Coeffs ν n m d) C
  obtain ⟨hN0, hJ0⟩ := nodeHyps_interp hT0 hβ₁ hβ₂ hN hJ (l := 0) le_rfl zero_le_one
  obtain ⟨-, h230, h250⟩ := standing_interp hJ h23 h25 (l := 0) le_rfl zero_le_one
  have hO0 := originValues_interp (G := G) (β₁ := β₁) (β₂ := β₂) h22.origin 0
  rw [e0] at hN0 hJ0 h230 h250 hO0
  have hC0 := hN0.nodeLipschitz hJ0
  -- Proposition 3.5 for the zero solution and `Θ`.
  have hb := (hP 𝒢₀ ν n m d P D h𝒢₀ hind₀ hn hm T hT _ _ β₁ β₂ G _ _ hJ0
    (assumption22_initial 𝒢₀ D h𝒢₀ hind₀ hτ Θ₀ hO0) h230 hG h250).2 N hτ
    (hN0.convention31 hT0 hJ0) hτs
    (Θ₀.following hT0 hC0.jointBorel hD hC0.lipschitz hC0.terminalLipschitz)
    (Θ.following hT0 hC0.jointBorel hD hC0.lipschitz hC0.terminalLipschitz) HVecPert.zero s
    ((HVecTuple.solves_iff hT0 hC0 hD).mp hs₀) (Θ₀.follows_following _ _ _ _ _)
    (fun a => Filter.EventuallyEq.of_eq rfl) ((HVecTuple.solves_iff hT0 hC0 hD).mp h)
    (Θ.follows_following _ _ _ _ _)
  have hb' : Θ₀.cand.Dpi Θ.cand
      ≤ Cs (homConst G L β₁ β₂) T ‖GX G‖ (sMin G ^ 2)⁻¹ (min 1 α) β₁ β₂ (compare m n)
        * (Θ₀.following hT0 hC0.jointBorel hD hC0.lipschitz hC0.terminalLipschitz).dataSq
          (Θ.following hT0 hC0.jointBorel hD hC0.lipschitz hC0.terminalLipschitz)
          (s - HVecPert.zero) := by
    rw [dataSq_sub_eq]
    exact hb
  rw [sub_zero_hVecPert] at hb'
  unfold HVecTuple.dataSq at hb'
  -- The energies of the zero solution against `Θ` are those of `Θ`.
  have eX : ∀ a k, ∫ ω, ((Θ₀.fwd a).X k ω - (Θ.fwd a).X k ω) ^ 2 ∂P
      = ∫ ω, (Θ.fwd a).X k ω ^ 2 ∂P := fun a k =>
    integral_congr_ae ((hX₀ a k).mono fun ω hω => by simp [hω])
  have eY : ∀ c k, ∫ ω, ((Θ₀.bwd c).Y k ω - (Θ.bwd c).Y k ω) ^ 2 ∂P
      = ∫ ω, (Θ.bwd c).Y k ω ^ 2 ∂P := fun c k =>
    integral_congr_ae ((hY₀ c k).mono fun ω hω => by simp [hω])
  have eZ : ∀ c i, ∫ ω, ‖(Θ₀.bwd c).Z i ω - (Θ.bwd c).Z i ω‖ ^ 2 ∂P
      = ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂P := fun c i =>
    integral_congr_ae ((hZ₀ c i).mono fun ω hω => by simp [hω])
  have eM : ∀ c, ∫ ω, ((Θ₀.bwd c).M (Fin.last N) ω - (Θ.bwd c).M (Fin.last N) ω) ^ 2 ∂P
      = ∫ ω, (Θ.bwd c).M (Fin.last N) ω ^ 2 ∂P := fun c =>
    integral_congr_ae ((hM₀ c (Fin.last N)).mono fun ω hω => by simp [hω])
  have hX0 : (Θ₀.following hT0 hC0.jointBorel hD hC0.lipschitz hC0.terminalLipschitz).eX
      (Θ.following hT0 hC0.jointBorel hD hC0.lipschitz hC0.terminalLipschitz) 0
      = ∑ a, ∫ ω, (Θ.fwd a).X 0 ω ^ 2 ∂P :=
    Finset.sum_congr rfl fun a _ => (HGridTuple.norm_dX_sq _ _ 0).trans (eX a 0)
  rw [hX0] at hb'
  refine le_trans (le_of_eq ?_) hb'
  unfold HVecCand.Dpi
  simp only [HVecTuple.cand, eX, eY, eZ, eM, levyL2GridDriversEnl_τ]

end APosteriori.Acceptance
