/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.SlopeStep.Difference

/-!
# Uniform bounds of the iterated implicit Gaussian step

The fields `W_0 = g`, `W_{n+1}` the implicit step of `W_n` at the time `(n + 1) τ`, are defined as
long as `(n + 1) τ ≤ T`, for `τ` below a threshold depending only on the coefficients and on the
Lipschitz constant `ℓ` of `g'`. Their increments are at most `K̄ τ` and their curvatures at the
scale `√τ` at most `B̄`, with

`K̄ = ℓ exp(c T)`, `c = 6 (C / m)⁴ + 26 C / m`, `B̄ = ℓ + (29 / m) K̄`.

## Main definitions

* `fieldIter` — the iterated step.

## Main statements

* `fieldIter_bounds` — the bounds of the iterated fields.
* `exists_step_threshold` — a threshold for the step.
-/

namespace APosteriori.Slope

open Set MeasureTheory ProbabilityTheory LevyStochCalc.Probability
open scoped NNReal

variable {T : ℝ} (S : SlopeCoeff T) {τ : ℝ} {g g' : ℝ → ℝ} {ℓ : ℝ≥0}

/-- **The iterated implicit step** with its derivative, from the field `g`. -/
noncomputable def fieldIter (τ : ℝ) (g g' : ℝ → ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (g, g')
  | n + 1 => (stepV S (((n : ℝ) + 1) * τ) τ (fieldIter τ g g' n).1 (fieldIter τ g g' n).2,
      stepV' S (((n : ℝ) + 1) * τ) τ (fieldIter τ g g' n).2)

namespace SlopeCoeff

/-- The growth rate `c = 6 (C / m)⁴ + 26 C / m` of the increments. -/
noncomputable def growthRate : ℝ := 6 * (S.C / S.m) ^ 4 + 26 * (S.C / S.m)

/-- The bound `K̄ = ℓ exp(c T)` of the increments per unit of time. -/
noncomputable def incrBound (ℓ : ℝ≥0) : ℝ := ℓ * Real.exp (S.growthRate * T)

/-- The bound `B̄ = ℓ + (29 / m) K̄` of the curvatures. -/
noncomputable def curvBound (ℓ : ℝ≥0) : ℝ := ℓ + 29 / S.m * S.incrBound ℓ

theorem growthRate_nonneg : 0 ≤ S.growthRate := by
  have := S.m_pos
  have := S.C_nonneg
  unfold growthRate
  positivity

theorem incrBound_nonneg (ℓ : ℝ≥0) : 0 ≤ S.incrBound ℓ := by unfold incrBound; positivity

theorem curvBound_nonneg (ℓ : ℝ≥0) : 0 ≤ S.curvBound ℓ := by
  have := S.m_pos
  have := S.incrBound_nonneg ℓ
  unfold curvBound
  positivity

end SlopeCoeff

/-- **A threshold for the step**, depending only on the coefficients and `ℓ`. -/
theorem exists_step_threshold (B : ℝ) (hB : 0 ≤ B) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧
    ∀ τ, 0 ≤ τ → τ ≤ τ₀ → 17 * (S.stepC * B * √τ) ≤ 1 / 2 ∧ B ^ 4 * τ ≤ 1 := by
  have hc := S.stepC_nonneg
  set D : ℝ := 1 + 34 * (S.stepC * B) + B ^ 4 with hD
  have h1 : 0 ≤ S.stepC * B := mul_nonneg hc hB
  have h2 : 0 ≤ B ^ 4 := by positivity
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  refine ⟨(1 / D) ^ 2, by positivity,
    pow_le_one₀ (by positivity) ((div_le_one hD0).2 hD1), fun τ hτ hle => ?_⟩
  have h3 : √τ ≤ 1 / D := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / D)]
    exact Real.sqrt_le_sqrt hle
  have h4 : √τ * D ≤ 1 := (le_div_iff₀ hD0).1 h3
  have h5 := Real.sqrt_nonneg τ
  have h6 : √τ ≤ 1 := h3.trans ((div_le_one hD0).2 hD1)
  have h7 : τ ≤ √τ := by nlinarith [Real.mul_self_sqrt hτ]
  have e : √τ * D = √τ + 34 * (S.stepC * B * √τ) + B ^ 4 * √τ := by rw [hD]; ring
  have h8 : B ^ 4 * τ ≤ B ^ 4 * √τ := mul_le_mul_of_nonneg_left h7 h2
  have h9 : 0 ≤ B ^ 4 * √τ := mul_nonneg h2 h5
  have h10 : 0 ≤ S.stepC * B * √τ := mul_nonneg h1 h5
  constructor <;> linarith

variable {S}

section Bounds

variable (hτ : 0 < τ) (hg : IsSlopeField g g') (hℓ : LipschitzWith ℓ g')
  (hs : 17 * (S.stepC * S.curvBound ℓ * √τ) ≤ 1 / 2) (hs' : S.curvBound ℓ ^ 4 * τ ≤ 1)

theorem mem_Icc_of_step (hτ : 0 < τ) {n : ℕ} (hn : ((n : ℝ) + 1) * τ ≤ T) :
    ((n : ℝ) + 1) * τ ∈ Icc 0 T := ⟨by positivity, hn⟩

theorem pow_growth_le (S : SlopeCoeff T) (hτ : 0 < τ) (ℓ : ℝ≥0) {n : ℕ} (hn : (n : ℝ) * τ ≤ T) :
    ℓ * (1 + S.growthRate * τ) ^ n ≤ S.incrBound ℓ := by
  have hc := S.growthRate_nonneg
  refine mul_le_mul_of_nonneg_left ?_ ℓ.coe_nonneg
  calc (1 + S.growthRate * τ) ^ n ≤ Real.exp (S.growthRate * τ) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (S.growthRate * τ)]) n
    _ = Real.exp (S.growthRate * (n * τ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hn hc)

include hs in
theorem small_of_curvBound : S.stepC * S.curvBound ℓ * √τ ≤ 1 / 2 := by
  have := S.stepC_nonneg
  have := S.curvBound_nonneg ℓ
  have : 0 ≤ S.stepC * S.curvBound ℓ * √τ := by positivity
  linarith

include hτ hs in
/-- The step of an iterated field whose curvature is at most `B̄`. -/
theorem isStepOf_fieldIter {n : ℕ} (hn : ((n : ℝ) + 1) * τ ≤ T)
    (hf : IsSlopeField (fieldIter S τ g g' n).1 (fieldIter S τ g g' n).2)
    (hb : ∀ y, |gaussD2 (S.baseVar τ) (fieldIter S τ g g' n).1 y| ≤ S.curvBound ℓ) :
    IsStepOf S (((n : ℝ) + 1) * τ) τ (fieldIter S τ g g' n).1 (fieldIter S τ g g' n).2
      (fieldIter S τ g g' (n + 1)).1 (fieldIter S τ g g' (n + 1)).2
      (stepP S (((n : ℝ) + 1) * τ) τ (fieldIter S τ g g' n).2)
      (stepR S (((n : ℝ) + 1) * τ) τ (fieldIter S τ g g' n).2)
      (stepE S (((n : ℝ) + 1) * τ) τ (fieldIter S τ g g' n).2) :=
  isStepOf_step (mem_Icc_of_step hτ hn) hτ hf hb (small_of_curvBound hs)

include hτ hg hℓ hs hs' in
/-- **The bounds of the iterated fields**: slope fields with curvature at most `B̄` at the scale
`√τ` and increments at most `ℓ (1 + c τ)ⁿ τ`. -/
theorem fieldIter_bounds (n : ℕ) (hn : (n : ℝ) * τ ≤ T) :
    IsSlopeField (fieldIter S τ g g' n).1 (fieldIter S τ g g' n).2 ∧
    (∀ y, |gaussD2 (S.baseVar τ) (fieldIter S τ g g' n).1 y| ≤ S.curvBound ℓ) ∧
    (((n : ℝ) + 1) * τ ≤ T → ∀ y, |(fieldIter S τ g g' (n + 1)).1 y
      - (fieldIter S τ g g' n).1 y| ≤ ℓ * (1 + S.growthRate * τ) ^ n * τ) := by
  have hm := S.m_pos
  have hC := S.C_nonneg
  have hc := S.growthRate_nonneg
  have hK := S.incrBound_nonneg ℓ
  induction n with
  | zero =>
    have hb : ∀ y, |gaussD2 (S.baseVar τ) (fieldIter S τ g g' 0).1 y| ≤ S.curvBound ℓ := fun y => by
      refine (abs_gaussD2_le_of_lipschitz_deriv (S.baseVar_ne_zero hτ) hg.growth hg.deriv hℓ
        y).trans ?_
      have : 0 ≤ 29 / S.m * S.incrBound ℓ := by positivity
      unfold SlopeCoeff.curvBound
      linarith
    refine ⟨hg, hb, fun h1 y => ?_⟩
    rw [pow_zero, mul_one]
    exact abs_step_sub_le_of_lipschitz (mem_Icc_of_step hτ h1) hτ hg
      (isStepOf_fieldIter hτ hs h1 hg hb) hℓ y
  | succ n ih =>
    push_cast at hn ⊢
    obtain ⟨hf, hb, hd⟩ := ih (by nlinarith)
    have hd := hd hn
    have H₁ := isStepOf_fieldIter hτ hs hn hf hb
    have hh₁ := mem_Icc_of_step hτ hn
    have hf₁ := H₁.isSlopeField hh₁ hτ hf
    set K := ℓ * (1 + S.growthRate * τ) ^ n with hKdef
    have hK0 : 0 ≤ K := by positivity
    have hKK : K ≤ S.incrBound ℓ := pow_growth_le S hτ ℓ (by nlinarith)
    -- the sharp curvature bound of the previous field
    have hsharp := abs_gaussD2_le_of_step hh₁ hτ hf H₁ hb hs hd
    have hle1 : 26 / S.m * K + 3 / S.m * K ≤ S.curvBound ℓ := by
      have h1 : 29 / S.m * K ≤ 29 / S.m * S.incrBound ℓ := by gcongr
      have h2 : 26 / S.m * K + 3 / S.m * K = 29 / S.m * K := by ring
      have := ℓ.coe_nonneg
      unfold SlopeCoeff.curvBound
      linarith
    have hle2 : 26 / S.m * K ≤ S.curvBound ℓ :=
      (le_add_of_nonneg_right (by positivity)).trans hle1
    have hb₁ : ∀ y, |gaussD2 (S.baseVar τ) (fieldIter S τ g g' (n + 1)).1 y| ≤ S.curvBound ℓ :=
      fun y => (abs_gaussD2_step_le hτ hf hf₁ hsharp hd y).trans hle1
    refine ⟨hf₁, hb₁, fun h2 y => ?_⟩
    have h2' : (((n + 1 : ℕ) : ℝ) + 1) * τ ≤ T := by push_cast; exact h2
    have H₂ := isStepOf_fieldIter hτ hs h2' hf₁ hb₁
    have hsm : S.stepC * (26 / S.m * K) * √τ ≤ 1 / 2 := by
      have := S.stepC_nonneg
      exact (by gcongr : S.stepC * (26 / S.m * K) * √τ ≤ S.stepC * S.curvBound ℓ * √τ).trans
        (small_of_curvBound hs)
    have key := abs_step_sub_step_le (mem_Icc_of_step hτ h2') hh₁
      (by push_cast; rw [← sub_mul]; simp [abs_of_pos hτ]) hτ hf hf₁ H₁ H₂ hsharp hsm hd y
    refine key.trans ?_
    have h4 : (26 / S.m * K) ^ 4 * τ ≤ 1 :=
      (by gcongr : (26 / S.m * K) ^ 4 * τ ≤ S.curvBound ℓ ^ 4 * τ).trans hs'
    have h5 : 6 * (26 / S.m * K * S.C / S.m) ^ 4 * τ ^ 2 ≤ 6 * (S.C / S.m) ^ 4 * τ := by
      calc _ = 6 * (S.C / S.m) ^ 4 * τ * ((26 / S.m * K) ^ 4 * τ) := by ring
        _ ≤ 6 * (S.C / S.m) ^ 4 * τ * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := mul_one _
    calc K * τ * (1 + 6 * (26 / S.m * K * S.C / S.m) ^ 4 * τ ^ 2)
          + S.C * (26 / S.m * K) * τ ^ 2
        ≤ K * τ * (1 + 6 * (S.C / S.m) ^ 4 * τ) + S.C * (26 / S.m * K) * τ ^ 2 := by gcongr
      _ = K * (1 + S.growthRate * τ) * τ := by unfold SlopeCoeff.growthRate; ring
      _ = _ := by rw [hKdef]; ring

end Bounds

end APosteriori.Slope
