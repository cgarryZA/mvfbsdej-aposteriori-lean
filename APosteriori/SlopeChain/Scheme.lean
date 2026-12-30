/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Slope.Coeff
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Backward Gaussian schemes for a field and its slope

Let `Σ`, `G`, `λ` be slope coefficients on `[0, T]`, `τ = T / N` and `h_i = (N − i) τ`. A slope
scheme with terminal field `g` consists of fields `V_i` and slopes `p_i` with `V_N = g` and

`p_i(y) = E V_{i+1}'(y + w)`,  `V_i(y) = E V_{i+1}(y + w)`,  `w ∼ N(0, τ Σ(h_i, p_i(y)))`,

the variance depending on the unknown slope. With `r_i(y)` the derivative in `y` of the average of
`V_{i+1}'` at a fixed variance and `e_i(y)` the derivative of `q ↦ E V_{i+1}'(y + w)`,
`w ∼ N(0, τ Σ(h_i, q))`, at `q = p_i(y)`,

`p_i' = r_i / (1 − e_i)`,  `V_i' = p_i + (τ / 2) Σ_q(h_i, p_i) r_i² / (1 − e_i)`.

## Main definitions

* `timeLeft` — the time `h_i` between the node `i` and the horizon.
* `stepVar` — the variance `τ Σ(h_i, q)` of a step.
* `SlopeScheme` — a slope scheme with bounds by one constant.
* `SlopeScheme.DriftBound` — the one-step inequality for the drift of `G(h_i, p_i)`.

## Main statements

* `SlopeScheme.abs_V_le` — linear growth of the fields, uniformly in the grid.
* `SlopeScheme.abs_p_sub`, `SlopeScheme.abs_V'_sub_p` — the slopes `p_i` are Lipschitz and differ
  from `V_i'` by a term of the order of the step.
-/

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace APosteriori.SlopeChain

open APosteriori.Slope

/-- The time `h_i = (N − i) T / N` left at the node `i` of the uniform grid. -/
noncomputable def timeLeft (T : ℝ) (N i : ℕ) : ℝ := ((N : ℝ) - i) * (T / N)

section Time

variable {T : ℝ} {N i : ℕ}

@[simp]
theorem timeLeft_last (T : ℝ) (N : ℕ) : timeLeft T N N = 0 := by simp [timeLeft]

theorem timeLeft_zero (T : ℝ) (hN : 0 < N) : timeLeft T N 0 = T := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp [timeLeft, mul_div_cancel₀ T this]

theorem timeLeft_succ (T : ℝ) (N i : ℕ) : timeLeft T N (i + 1) = timeLeft T N i - T / N := by
  simp only [timeLeft, Nat.cast_add, Nat.cast_one]
  ring

theorem timeLeft_mem (hT : 0 ≤ T) (hi : i ≤ N) : timeLeft T N i ∈ Icc 0 T := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa [timeLeft] using hT
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hi' : (i : ℝ) ≤ N := Nat.cast_le.2 hi
  refine ⟨mul_nonneg (sub_nonneg.2 hi') (div_nonneg hT hN'.le), ?_⟩
  calc timeLeft T N i ≤ N * (T / N) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hT hN'.le)
        linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    _ = T := mul_div_cancel₀ T hN'.ne'

/-- A uniform step is at most the horizon. -/
theorem step_le (hT : 0 ≤ T) (N : ℕ) : T / N ≤ T := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hT
  · exact div_le_self hT (Nat.one_le_cast.2 hN)

theorem step_nonneg (hT : 0 ≤ T) (N : ℕ) : 0 ≤ T / N := div_nonneg hT (Nat.cast_nonneg N)

end Time

variable {T : ℝ} (S : SlopeCoeff T)

/-- The variance `τ Σ(h_i, q)` of the step at the node `i`. -/
noncomputable def stepVar (N i : ℕ) (q : ℝ) : ℝ≥0 := (T / N * S.Sg (timeLeft T N i) q).toNNReal

/-- **A slope scheme** on the uniform grid with `N` steps, with terminal field `g` and bounds by
the constant `B`: fields `V_i` with derivatives `V_i'`, slopes `p_i`, and the two terms `r_i`,
`e_i` of the derivative of the slopes. -/
structure SlopeScheme (N : ℕ) (g : ℝ → ℝ) (B : ℝ) where
  /-- The fields. -/
  V : ℕ → ℝ → ℝ
  /-- The derivatives of the fields. -/
  V' : ℕ → ℝ → ℝ
  /-- The slopes. -/
  p : ℕ → ℝ → ℝ
  /-- The derivative of the average of `V_{i+1}'` at a fixed variance. -/
  r : ℕ → ℝ → ℝ
  /-- The derivative of the average of `V_{i+1}'` in the slope through the variance. -/
  e : ℕ → ℝ → ℝ
  V_last : V N = g
  hasDerivAt_V : ∀ i ≤ N, ∀ y, HasDerivAt (V i) (V' i y) y
  continuous_V' : ∀ i ≤ N, Continuous (V' i)
  V'_mem : ∀ i ≤ N, ∀ y, V' i y ∈ Icc (0 : ℝ) 1
  /-- The terminal slope is Lipschitz. -/
  lip_last : ∀ x y, |V' N x - V' N y| ≤ B * |x - y|
  p_mem : ∀ i < N, ∀ y, p i y ∈ Icc (0 : ℝ) 1
  /-- The implicit equation of the slope. -/
  p_eq : ∀ i < N, ∀ y, p i y = ∫ w, V' (i + 1) (y + w) ∂gaussianReal 0 (stepVar S N i (p i y))
  /-- The step of the field. -/
  V_eq : ∀ i < N, ∀ y, V i y = ∫ w, V (i + 1) (y + w) ∂gaussianReal 0 (stepVar S N i (p i y))
  hasDerivAt_p : ∀ i < N, ∀ y, HasDerivAt (p i) (r i y / (1 - e i y)) y
  continuous_r : ∀ i < N, Continuous (r i)
  continuous_e : ∀ i < N, Continuous (e i)
  /-- The derivative of the field against the slope. -/
  V'_eq : ∀ i < N, ∀ y, V' i y
    = p i y + T / N / 2 * S.Sq (timeLeft T N i) (p i y) * r i y ^ 2 / (1 - e i y)
  abs_r_le : ∀ i < N, ∀ y, |r i y| ≤ B
  abs_e_le : ∀ i < N, ∀ y, |e i y| ≤ min (1 / 2) (B * √(T / N))
  abs_V_sub_le : ∀ i < N, ∀ y, |V i y - V (i + 1) y| ≤ B * (T / N)

namespace SlopeScheme

variable {S} {N : ℕ} {g : ℝ → ℝ} {B : ℝ} (𝒮 : SlopeScheme S N g B)

/-- The observable `Z_i(y) = G(h_i, p_i(y))`. -/
noncomputable def obs (i : ℕ) (y : ℝ) : ℝ := S.G (timeLeft T N i) (𝒮.p i y)

/-- **The one-step drift inequality** with constant `K`: for `w ∼ N(0, τ Σ(h_i, p_i(y)))`,
`E Z_{i+1}(y + w) ≥ Z_i(y) − (λ(h_i) − λ(h_{i+1})) − K τ^{3/2}` whenever `i + 1 < N`. -/
def DriftBound (K : ℝ) : Prop :=
  ∀ i, i + 1 < N → ∀ y,
    𝒮.obs i y - (S.lam (timeLeft T N i) - S.lam (timeLeft T N (i + 1)))
        - K * (T / N * √(T / N))
      ≤ ∫ w, 𝒮.obs (i + 1) (y + w) ∂gaussianReal 0 (stepVar S N i (𝒮.p i y))

section Bounds

include 𝒮 in
theorem B_nonneg : 0 ≤ B := by
  have := (abs_nonneg _).trans (𝒮.lip_last 1 0)
  simpa using this

variable {i : ℕ}

theorem abs_V_sub (hi : i ≤ N) (x y : ℝ) : |𝒮.V i x - 𝒮.V i y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (f := 𝒮.V i)
    (f' := 𝒮.V' i) (C := 1) (fun z _ => (𝒮.hasDerivAt_V i hi z).hasDerivWithinAt)
    (fun z _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (𝒮.V'_mem i hi z).1]
      exact (𝒮.V'_mem i hi z).2) convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

theorem continuous_V (hi : i ≤ N) : Continuous (𝒮.V i) :=
  continuous_iff_continuousAt.2 fun y => (𝒮.hasDerivAt_V i hi y).continuousAt

theorem monotone_V (hi : i ≤ N) : Monotone (𝒮.V i) :=
  monotone_of_hasDerivAt_nonneg (𝒮.hasDerivAt_V i hi) fun y => (𝒮.V'_mem i hi y).1

theorem continuous_p (hi : i < N) : Continuous (𝒮.p i) :=
  continuous_iff_continuousAt.2 fun y => (𝒮.hasDerivAt_p i hi y).continuousAt

theorem abs_V_zero_le (hT : 0 ≤ T) (hi : i ≤ N) : |𝒮.V i 0| ≤ |g 0| + T * B := by
  have h1 : |𝒮.V i 0| ≤ |g 0| + timeLeft T N i * B := by
    induction hi using Nat.decreasingInduction with
    | self => simp [𝒮.V_last]
    | of_succ j hj ih =>
      have h2 := 𝒮.abs_V_sub_le j hj 0
      have h3 := abs_sub_abs_le_abs_sub (𝒮.V j 0) (𝒮.V (j + 1) 0)
      rw [timeLeft_succ] at ih
      linarith
  have h4 := mul_le_mul_of_nonneg_right (timeLeft_mem hT hi).2 𝒮.B_nonneg
  linarith

/-- The fields have linear growth, uniformly in the grid. -/
theorem abs_V_le (hT : 0 ≤ T) (hi : i ≤ N) (y : ℝ) : |𝒮.V i y| ≤ |g 0| + T * B + |y| := by
  have h1 := 𝒮.abs_V_zero_le hT hi
  have h2 := 𝒮.abs_V_sub hi y 0
  have h3 := abs_sub_abs_le_abs_sub (𝒮.V i y) (𝒮.V i 0)
  rw [sub_zero] at h2
  linarith

theorem half_le_one_sub_e (hi : i < N) (y : ℝ) : 1 / 2 ≤ 1 - 𝒮.e i y := by
  have := (le_abs_self _).trans ((𝒮.abs_e_le i hi y).trans (min_le_left _ _))
  linarith

theorem abs_p_sub (hi : i < N) (x y : ℝ) : |𝒮.p i x - 𝒮.p i y| ≤ 2 * B * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (f := 𝒮.p i)
    (f' := fun y => 𝒮.r i y / (1 - 𝒮.e i y)) (C := 2 * B)
    (fun z _ => (𝒮.hasDerivAt_p i hi z).hasDerivWithinAt)
    (fun z _ => by
      have h1 := 𝒮.half_le_one_sub_e hi z
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 - 𝒮.e i z),
        div_le_iff₀ (by linarith)]
      nlinarith [𝒮.abs_r_le i hi z, 𝒮.B_nonneg]) convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

theorem abs_V'_sub_p (hT : 0 ≤ T) (hi : i < N) (y : ℝ) :
    |𝒮.V' i y - 𝒮.p i y| ≤ S.C * B ^ 2 * (T / N) := by
  have h1 := 𝒮.half_le_one_sub_e hi y
  have h2 : 0 < 1 - 𝒮.e i y := by linarith
  have h3 := S.abs_Sq_le _ (timeLeft_mem hT hi.le) _ (𝒮.p_mem i hi y)
  have h4 : 𝒮.r i y ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (𝒮.abs_r_le i hi y) 2
  have h5 := step_nonneg hT N
  rw [𝒮.V'_eq i hi y, add_sub_cancel_left, abs_div, abs_of_pos h2, div_le_iff₀ h2, abs_mul,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ T / N / 2), abs_of_nonneg (sq_nonneg (𝒮.r i y))]
  calc T / N / 2 * |S.Sq (timeLeft T N i) (𝒮.p i y)| * 𝒮.r i y ^ 2
      ≤ T / N / 2 * S.C * B ^ 2 := by
        have := S.C_nonneg
        gcongr
    _ = S.C * B ^ 2 * (T / N) * (1 / 2) := by ring
    _ ≤ S.C * B ^ 2 * (T / N) * (1 - 𝒮.e i y) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg S.C_nonneg (sq_nonneg _)) h5)

/-- The derivatives of the fields are Lipschitz up to an error of the order of the step. -/
theorem abs_V'_sub (hT : 0 ≤ T) (hi : i ≤ N) (x y : ℝ) :
    |𝒮.V' i x - 𝒮.V' i y| ≤ 2 * (S.C * B ^ 2 * (T / N)) + 2 * B * |x - y| := by
  have hB := 𝒮.B_nonneg
  have h5 := step_nonneg hT N
  have h0 : 0 ≤ S.C * B ^ 2 * (T / N) := mul_nonneg (mul_nonneg S.C_nonneg (sq_nonneg _)) h5
  rcases hi.lt_or_eq with hi | rfl
  · have h1 := abs_le.1 (𝒮.abs_V'_sub_p hT hi x)
    have h2 := abs_le.1 (𝒮.abs_V'_sub_p hT hi y)
    have h3 := abs_le.1 (𝒮.abs_p_sub hi x y)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2, h3.1], by linarith [h1.2, h2.1, h3.2]⟩
  · have := 𝒮.lip_last x y
    nlinarith [abs_nonneg (x - y), mul_nonneg hB (abs_nonneg (x - y))]

end Bounds

end SlopeScheme

end APosteriori.SlopeChain
