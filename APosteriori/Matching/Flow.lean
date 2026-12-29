/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Matching.Field
import APosteriori.Matching.MonotoneInverse

/-!
# The decoupling flow and the change of state

For admissible matching data on `[0, T]` there are maps `u_s` and `v_s`, `s ∈ [0, T]`, Lipschitz
with one constant, such that `Y_s = u_s(X_s)` and `Y_s = v_s(X_s + κ Gᵀ Y_s)` almost surely along
every solution. The second form is read off the state `S = X + κ Gᵀ Y`, whose noise is additive.

## Main definitions

* `MatchingData.IsFlow` — the maps `u` and `v`.

## Main statements

* `MatchingData.Admissible.exists_isFlow` — existence.
* `MatchingData.IsFlow.ae_eq_u`, `MatchingData.IsFlow.ae_eq_v` — the two representations of `Y`.
* `MatchingData.IsFlow.shift`, `MatchingData.SolvesEnl.restart` — restarting at a time `s`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.BrownianPoisson
open MVFBSDEJ.WellPosedness.Stability APosteriori.WellPosedness.Spec
open APosteriori.WellPosedness.System

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {T L α β₁ β₂ s : ℝ}
  {M : MatchingData ν n m d}

namespace MatchingData

section Restart

variable {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {ξ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **Restarting a solution at the time `s`**: the past up to `s` is the new initial σ-algebra. -/
theorem SolvesEnl.restart (h : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hs : 0 ≤ s)
    (hsT : s ≤ T) :
    (M.shift s).SolvesEnl (D.shift s hs) ((enlJoint 𝒢₀ D h𝒢₀).le s)
      (indep_enlJoint_iSup_shift h𝒢₀ hind₀ hs) (T - s) (fun i => X i s) (shiftState s X)
      (shiftState s Y) (shiftMart s Z) (shiftMark s U) (shiftMark s γ) :=
  Solves.restart h hs hsT (shiftFiltration_enlJoint h𝒢₀ hind₀ hs) _ _

omit mΩ in
theorem stateVec_shiftState {k : ℕ} (V : Fin k → ℝ → Ω → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    stateVec (shiftState s V) r = stateVec V (s + r) := by
  funext ω
  simp only [stateVec, shiftState, max_eq_left hr]

end Restart

/-- The maps `u_s`, `v_s`, `s ∈ [0, T]`, are Lipschitz with constant `K`, `u_s` gives the value of
`Y_s` from `X_s` for every solution of the system read from `s` on, and `v_s` is `u_s` read in the
variable `x + κ Gᵀ u_s(x)`. -/
structure IsFlow (M : MatchingData ν n m d) (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν)
    (T : ℝ) (K : ℝ≥0)
    (u v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop where
  lip_u : ∀ s ∈ Set.Icc 0 T, LipschitzWith K (u s)
  lip_v : ∀ s ∈ Set.Icc 0 T, LipschitzWith K (v s)
  field : ∀ s (hs : 0 ≤ s), s ≤ T → (M.shift s).IsField (D.shift s hs) (T - s) (u s)
  v_apply : ∀ s ∈ Set.Icc 0 T, ∀ x, v s (x + M.κ • GX M.Gᵀ (u s x)) = u s x
  u_apply : ∀ s ∈ Set.Icc 0 T, ∀ y, u s (y - M.κ • GX M.Gᵀ (v s y)) = v s y

/-- **Existence of the decoupling flow** for admissible data. -/
theorem Admissible.exists_isFlow (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) :
    ∃ (K : ℝ≥0) (u v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      M.IsFlow D T K u v := by
  obtain ⟨A, hA0, hA⟩ := exists_aprioriConst_le T (10 * (2 * Admissible.lipConst M L) ^ 2)
    (4 * (2 * Admissible.lipConst M L) ^ 2) ‖GX M.G‖ (sMin M.G ^ 2)⁻¹ α β₁ β₂ 1
  set K : ℝ≥0 := max (Real.toNNReal √A) (Real.toNNReal L)
  have hu : ∀ s, ∃ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      s ∈ Set.Icc 0 T → LipschitzWith K u
        ∧ (∀ x x', 0 ≤ inner ℝ (u x - u x') (GX M.G (x - x')))
        ∧ ∀ hs : 0 ≤ s, (M.shift s).IsField (D.shift s hs) (T - s) u := by
    intro s
    by_cases hsI : s ∈ Set.Icc 0 T
    swap
    · exact ⟨0, fun h' => absurd h' hsI⟩
    rcases hsI.2.lt_or_eq with hsT | rfl
    · obtain ⟨u, hu1, hu2, hu3⟩ := (h.shift hsI.1).exists_isField (sub_pos.2 hsT)
        (D.shift s hsI.1)
      refine ⟨u, fun _ => ⟨hu1.weaken (le_max_of_le_left ?_), hu2, fun _ => hu3⟩⟩
      exact Real.toNNReal_le_toNNReal (Real.sqrt_le_sqrt
        (hA (T - s) ⟨sub_nonneg.2 hsT.le, by linarith [hsI.1]⟩))
    · refine ⟨M.g, fun _ => ⟨h.g_lipschitz.weaken (le_max_right _ _), fun x x' => ?_,
        fun hs 𝒢 hind ξ X Y Z U γ hsol => ?_⟩⟩
      · exact (mul_nonneg h.constants.α_nonneg (sq_nonneg _)).trans (h.mono_g x x')
      · have := hsol.terminal_ae_eq (sub_self s).ge
        simp only [sub_self] at this
        exact this
  choose u hu using hu
  have hinv : ∀ s, ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      s ∈ Set.Icc 0 T → LipschitzWith K v ∧ (∀ x, v (x + M.κ • GX M.Gᵀ (u s x)) = u s x)
        ∧ ∀ y, u s (y - M.κ • GX M.Gᵀ (v y)) = v y := by
    intro s
    by_cases hsI : s ∈ Set.Icc 0 T
    swap
    · exact ⟨0, fun h' => absurd h' hsI⟩
    obtain ⟨h1, h2, -⟩ := hu s hsI
    have hΦ : LipschitzWith (1 + ‖M.κ • GX M.Gᵀ‖₊ * K) fun x => x + M.κ • GX M.Gᵀ (u s x) :=
      LipschitzWith.id.add ((M.κ • GX M.Gᵀ).lipschitz.comp h1)
    obtain ⟨χ, hχ1, hχ2, hχ3⟩ := exists_lipschitz_inverse hΦ fun x x' => by
      have e : x + M.κ • GX M.Gᵀ (u s x) - (x' + M.κ • GX M.Gᵀ (u s x'))
          = (x - x') + M.κ • GX M.Gᵀ (u s x - u s x') := by
        rw [map_sub, smul_sub]; abel
      rw [e, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left, ← adjoint_GX,
        ContinuousLinearMap.adjoint_inner_left]
      exact le_add_of_nonneg_right (mul_nonneg h.κ_nonneg (h2 x x'))
    refine ⟨u s ∘ χ, fun _ => ⟨by simpa using h1.comp hχ1, fun x => ?_, fun y => ?_⟩⟩
    · simp only [Function.comp_apply, hχ3]
    · simp only [Function.comp_apply]
      conv_lhs => rw [← hχ2 y]
      rw [hχ3, add_sub_cancel_right]
  choose v hv using hinv
  exact ⟨K, u, v, fun s hs => (hu s hs).1, fun s hs => (hv s hs).1,
    fun s hs hsT => (hu s ⟨hs, hsT⟩).2.2 hs, fun s hs => (hv s hs).2.1, fun s hs => (hv s hs).2.2⟩

namespace IsFlow

variable {K : ℝ≥0} {u v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {ξ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **The flow read from the time `s` on** is the flow of the restarted system. -/
theorem shift (h : M.IsFlow D T K u v) (hs : 0 ≤ s) :
    (M.shift s).IsFlow (D.shift s hs) (T - s) K (fun r => u (s + r)) fun r => v (s + r) where
  lip_u r hr := h.lip_u _ ⟨add_nonneg hs hr.1, by linarith [hr.2]⟩
  lip_v r hr := h.lip_v _ ⟨add_nonneg hs hr.1, by linarith [hr.2]⟩
  field r hr hrT := by
    have := h.field (s + r) (add_nonneg hs hr) (by linarith)
    rwa [← M.shift_shift, ← D.shift_shift hs hr, ← sub_sub] at this
  v_apply r hr := h.v_apply _ ⟨add_nonneg hs hr.1, by linarith [hr.2]⟩
  u_apply r hr := h.u_apply _ ⟨add_nonneg hs hr.1, by linarith [hr.2]⟩

/-- **`Y_t = u_t(X_t)`** along every solution. -/
theorem ae_eq_u (h : M.IsFlow D T K u v) (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : ∀ᵐ ω ∂P, stateVec Y t ω = u t (stateVec X t ω) := by
  have := h.field t ht.1 ht.2 ⟨_, (enlJoint 𝒢₀ D h𝒢₀).le t⟩ _ _ _ _ _ _ _
    (hsol.restart ht.1 ht.2)
  simpa only [stateVec_shiftState _ le_rfl, add_zero] using this

/-- **`Y_t = v_t(X_t + κ Gᵀ Y_t)`** along every solution. -/
theorem ae_eq_v (h : M.IsFlow D T K u v) (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    ∀ᵐ ω ∂P, stateVec Y t ω = v t (stateVec X t ω + M.κ • GX M.Gᵀ (stateVec Y t ω)) := by
  filter_upwards [h.ae_eq_u hsol ht] with ω hω
  rw [hω, h.v_apply t ht]

end IsFlow

end MatchingData

end APosteriori
