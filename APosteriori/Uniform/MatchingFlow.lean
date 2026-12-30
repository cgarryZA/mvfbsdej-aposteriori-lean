/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Matching.ShiftEnergy
import MVFBSDEJ.WellPosedness.Robustness.CouplingNorm

/-!
# The decoupling flow with constants depending on the data only

The Lipschitz constant of the decoupling flow of admissible matching data and the constant of the
first-order estimate of its shifted differences are bounded in terms of the dimensions, the horizon,
the constants `L, α, β₁, β₂`, the matrix `G` and the feedback coefficient `κ` alone.

## Main statements

* `MatchingData.exists_stabConst_le_uniform` — the stability constants on the horizons `s ≤ T`.
* `MatchingData.Admissible.exists_isFlow_of_le` — the flow with an explicit Lipschitz constant.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.BrownianPoisson
open MVFBSDEJ.WellPosedness.Stability APosteriori.WellPosedness.Spec
open APosteriori.WellPosedness.System

universe u v w

namespace MatchingData

/-- **The stability constants are bounded by the data**: one `A` bounds them on all horizons
`s ∈ [0, T]` for all mark spaces and all matching data with the matrix `G` and the feedback
coefficient `κ`. -/
theorem exists_stabConst_le_uniform.{v'} {n m : ℕ} (d : ℕ) (T L α β₁ β₂ κ : ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (hL : 0 ≤ L) (hκ : 0 ≤ κ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {E : Type v'} [MeasurableSpace E] {ν : Measure E}
      (M : MatchingData ν n m d), M.G = G → M.κ = κ →
      ∀ s ∈ Set.Icc 0 T, Admissible.stabConst M s L α β₁ β₂ ≤ A := by
  have hc : Continuous fun p : ℝ × ℝ => aprioriConst p.1 (10 * (2 * p.2) ^ 2)
      (4 * (2 * p.2) ^ 2) ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ 1 := by
    unfold aprioriConst supConst closureConst absorbConst forwardConst backwardConst
    fun_prop
  set B : ℝ := L + κ * ‖GZ (d := d) Gᵀ‖ + κ * ‖GX Gᵀ‖
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.continuousOn (s := Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) B))
  refine ⟨max A 0, le_max_right _ _, fun {E} _ {ν} M hG hκ' s hs => ?_⟩
  subst hG hκ'
  have h0 : 0 ≤ Admissible.lipConst M L := by
    unfold Admissible.lipConst
    positivity
  have h1 : Admissible.lipConst M L ≤ B := by
    unfold Admissible.lipConst
    simp only [B]
    gcongr
    exact norm_GU_le _ ν
  exact ((le_abs_self _).trans (hA (s, Admissible.lipConst M L) ⟨hs, h0, h1⟩)).trans
    (le_max_left _ _)

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {T L α β₁ β₂ : ℝ}
  {M : MatchingData ν n m d}

/-- **The decoupling flow with an explicit Lipschitz constant**: `max √A L` for a bound `A` of the
stability constants on the horizons `s ∈ [0, T]`. -/
theorem Admissible.exists_isFlow_of_le (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) {A : ℝ}
    (hA : ∀ s ∈ Set.Icc 0 T, Admissible.stabConst M s L α β₁ β₂ ≤ A) :
    ∃ u v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      M.IsFlow D T (max (Real.toNNReal √A) (Real.toNNReal L)) u v := by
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
  exact ⟨u, v, fun s hs => (hu s hs).1, fun s hs => (hv s hs).1,
    fun s hs hsT => (hu s ⟨hs, hsT⟩).2.2 hs, fun s hs => (hv s hs).2.1, fun s hs => (hv s hs).2.2⟩

end MatchingData

end APosteriori
