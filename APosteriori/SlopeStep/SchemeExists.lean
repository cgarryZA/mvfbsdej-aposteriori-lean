/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.SlopeChain.Scheme
import APosteriori.SlopeStep.Drift
import APosteriori.SlopeStep.Uniform

/-!
# Existence of slope schemes and their drift inequality

For a terminal slope field `g` with an `ℓ`-Lipschitz derivative, the iterated implicit Gaussian
step is a slope scheme on every uniform grid whose step is below a threshold; the constant of its
bounds and the threshold depend only on the coefficients and `ℓ`. Every slope scheme with step at
most `1` satisfies the one-step drift inequality.

## Main statements

* `SlopeScheme.driftBound` — the drift inequality of a slope scheme.
* `exists_slopeScheme` — existence of slope schemes with uniform bounds.
* `exists_slopeScheme_driftBound` — both, with constants uniform in the grid and in `g`.
-/

namespace APosteriori.SlopeChain

open Set MeasureTheory ProbabilityTheory LevyStochCalc.Probability APosteriori.Slope
open scoped NNReal

variable {T : ℝ} {S : SlopeCoeff T}

/-- The slope of a scheme satisfies the bounds of the drift inequality. -/
theorem SlopeScheme.slopeBounds {N : ℕ} {g : ℝ → ℝ} {B : ℝ} (𝒮 : SlopeScheme S N g B) {i : ℕ}
    (hi : i < N) : SlopeBounds B (T / N) (𝒮.p i) (𝒮.r i) (𝒮.e i) where
  mem := 𝒮.p_mem i hi
  deriv := 𝒮.hasDerivAt_p i hi
  r_cont := 𝒮.continuous_r i hi
  e_cont := 𝒮.continuous_e i hi
  abs_r_le := 𝒮.abs_r_le i hi
  abs_e_le x := (𝒮.abs_e_le i hi x).trans (min_le_left _ _)
  abs_e_le' x := (𝒮.abs_e_le i hi x).trans (min_le_right _ _)

/-- **The one-step drift inequality of a slope scheme** with step at most `1`. -/
theorem SlopeScheme.driftBound {N : ℕ} {g : ℝ → ℝ} {B : ℝ} (𝒮 : SlopeScheme S N g B)
    (hT : 0 < T) (hτ : T / N ≤ 1) : 𝒮.DriftBound (S.driftConst B) := by
  intro i hi y
  have hi' : i < N := (Nat.lt_succ_self i).trans hi
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (i.zero_le.trans_lt hi')
  have hs := timeLeft_succ T N i
  have hτ0 : 0 < T / N := div_pos hT hN
  exact S.drift_le (timeLeft_mem hT.le hi'.le) (timeLeft_mem hT.le hi.le) (by linarith)
    (by linarith) hτ0 hτ (𝒮.slopeBounds hi) (𝒮.V'_eq (i + 1) hi) (𝒮.p_mem i hi' y)
    (𝒮.p_eq i hi' y)

variable (S)

/-- The bound of the slope scheme of a terminal field with an `ℓ`-Lipschitz derivative. -/
noncomputable def schemeBound (ℓ : ℝ≥0) : ℝ := (1 + S.stepC) * S.curvBound ℓ + S.incrBound ℓ

theorem schemeBound_nonneg (ℓ : ℝ≥0) : 0 ≤ schemeBound S ℓ :=
  add_nonneg (mul_nonneg (add_nonneg zero_le_one S.stepC_nonneg) (S.curvBound_nonneg ℓ))
    (S.incrBound_nonneg ℓ)

/-- **Existence of slope schemes with uniform bounds**: the constant and the threshold of the step
depend only on the coefficients and on the Lipschitz constant `ℓ` of `g'`. -/
theorem exists_slopeScheme (hT : 0 < T) (ℓ : ℝ≥0) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧
    ∀ g g' : ℝ → ℝ, IsSlopeField g g' → LipschitzWith ℓ g' → ∀ N : ℕ, 0 < N → T / N ≤ τ₀ →
      ∃ 𝒮 : SlopeScheme S N g (schemeBound S ℓ), 𝒮.V' N = g' := by
  have hc := S.stepC_nonneg
  have hB := S.curvBound_nonneg ℓ
  have hK := S.incrBound_nonneg ℓ
  have hcB := mul_nonneg hc hB
  have hm := S.m_pos
  have hBe : schemeBound S ℓ = S.curvBound ℓ + S.stepC * S.curvBound ℓ + S.incrBound ℓ := by
    unfold schemeBound; ring
  obtain ⟨τ₀, h0, h1, H⟩ := exists_step_threshold S (S.curvBound ℓ) hB
  refine ⟨τ₀, h0, h1, fun g g' hg hℓ N hN hle => ?_⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hτ : 0 < T / N := div_pos hT hN'
  obtain ⟨hs, hs'⟩ := H _ hτ.le hle
  set τ := T / N with hτdef
  have hNτ : (N : ℝ) * τ = T := mul_div_cancel₀ T hN'.ne'
  have hmono : ∀ {n : ℕ}, n ≤ N → (n : ℝ) * τ ≤ T := fun {n} hn => by
    rw [← hNτ]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hτ.le
  have bd : ∀ n ≤ N, _ := fun n hn => fieldIter_bounds hτ hg hℓ hs hs' n (hmono hn)
  -- the step from the level `N - (i + 1)` to the level `N - i`
  have lev : ∀ i < N, N - i = N - (i + 1) + 1 := fun i hi => by omega
  have tl : ∀ i < N, timeLeft T N i = (((N - (i + 1) : ℕ) : ℝ) + 1) * τ := fun i hi => by
    rw [timeLeft, Nat.cast_sub hi]; push_cast; ring
  have tle : ∀ i < N, (((N - (i + 1) : ℕ) : ℝ) + 1) * τ ≤ T := fun i hi => by
    rw [← tl i hi]; exact (timeLeft_mem hT.le hi.le).2
  set W := fieldIter S τ g g' with hW
  have st : ∀ i < N, IsStepOf S (timeLeft T N i) τ (W (N - (i + 1))).1 (W (N - (i + 1))).2
      (W (N - i)).1 (W (N - i)).2 (stepP S (timeLeft T N i) τ (W (N - (i + 1))).2)
      (stepR S (timeLeft T N i) τ (W (N - (i + 1))).2)
      (stepE S (timeLeft T N i) τ (W (N - (i + 1))).2) := fun i hi => by
    obtain ⟨hf, hb, -⟩ := bd (N - (i + 1)) (Nat.sub_le _ _)
    rw [lev i hi, tl i hi]
    exact isStepOf_fieldIter hτ hs (tle i hi) hf hb
  refine ⟨{
    V := fun i => (W (N - i)).1
    V' := fun i => (W (N - i)).2
    p := fun i => stepP S (timeLeft T N i) τ (W (N - (i + 1))).2
    r := fun i => stepR S (timeLeft T N i) τ (W (N - (i + 1))).2
    e := fun i => stepE S (timeLeft T N i) τ (W (N - (i + 1))).2
    V_last := by simp [hW, fieldIter]
    hasDerivAt_V := fun i _ => (bd (N - i) (Nat.sub_le _ _)).1.deriv
    continuous_V' := fun i _ => (bd (N - i) (Nat.sub_le _ _)).1.cont
    V'_mem := fun i _ => (bd (N - i) (Nat.sub_le _ _)).1.mem
    lip_last := fun x y => ?_
    p_mem := fun i hi => (st i hi).p_mem
    p_eq := fun i hi => (st i hi).p_eq
    V_eq := fun i hi => (st i hi).V_eq
    hasDerivAt_p := fun i hi => (st i hi).p_deriv
    continuous_r := fun i hi => (st i hi).r_cont
    continuous_e := fun i hi => (st i hi).e_cont
    V'_eq := fun i hi y => ?_
    abs_r_le := fun i hi y => ?_
    abs_e_le := fun i hi y => ?_
    abs_V_sub_le := fun i hi y => ?_ }, by simp [hW, fieldIter]⟩
  · have h2 := hℓ.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at h2
    simp only [hW, Nat.sub_self, fieldIter]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    have h3 : (ℓ : ℝ) ≤ S.curvBound ℓ := by
      unfold SlopeCoeff.curvBound
      exact le_add_of_nonneg_right (by positivity)
    linarith
  · rw [(st i hi).V'_eq, abs_of_nonpos
      (S.Sq_nonpos _ (timeLeft_mem hT.le hi.le) _ ((st i hi).p_mem y))]
    ring
  · obtain ⟨hf, hb, -⟩ := bd (N - (i + 1)) (Nat.sub_le _ _)
    exact ((st i hi).abs_r_le (timeLeft_mem hT.le hi.le) hτ hf hb y).trans (by linarith)
  · obtain ⟨hf, hb, -⟩ := bd (N - (i + 1)) (Nat.sub_le _ _)
    refine le_min ((st i hi).abs_e_le y)
      (((st i hi).abs_e_le_mul (timeLeft_mem hT.le hi.le) hτ hf hb y).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · obtain ⟨-, -, hd⟩ := bd (N - (i + 1)) (Nat.sub_le _ _)
    have h2 := hd (tle i hi) y
    rw [← lev i hi] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hτ.le)
    have := pow_growth_le S hτ ℓ (hmono (Nat.sub_le N (i + 1)))
    linarith

/-- **Slope schemes with uniform bounds and the drift inequality.** -/
theorem exists_slopeScheme_driftBound (hT : 0 < T) (ℓ : ℝ≥0) : ∃ B K τ₀ : ℝ,
    0 ≤ K ∧ 0 < τ₀ ∧ τ₀ ≤ 1 ∧
    ∀ g g' : ℝ → ℝ, IsSlopeField g g' → LipschitzWith ℓ g' → ∀ N : ℕ, 0 < N → T / N ≤ τ₀ →
      ∃ 𝒮 : SlopeScheme S N g B, 𝒮.V' N = g' ∧ 𝒮.DriftBound K := by
  obtain ⟨τ₀, h0, h1, H⟩ := exists_slopeScheme S hT ℓ
  refine ⟨schemeBound S ℓ, S.driftConst (schemeBound S ℓ), τ₀,
    S.driftConst_nonneg (schemeBound_nonneg S ℓ), h0, h1, fun g g' hg hℓ N hN hle => ?_⟩
  obtain ⟨𝒮, h𝒮⟩ := H g g' hg hℓ N hN hle
  exact ⟨𝒮, h𝒮, 𝒮.driftBound hT (hle.trans h1)⟩

end APosteriori.SlopeChain
