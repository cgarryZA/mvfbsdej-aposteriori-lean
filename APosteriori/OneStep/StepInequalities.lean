/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.CellNoise

/-!
# The one-step inequalities

Two states `x, x'` and two pairs `(y, k)`, `(y', k')` that are projections of `V, V'` give the
states after one step `U = x + τ b + N_X s`, `U'`. Write `δ` for differences,
`s² = |δy|² + ‖δk‖²` and `y⁰ = y + τ f(x, y, k)`. For coefficients with Lipschitz bound `Λ` and
monotonicity constants `β, γ`:

* `E⟪G δU, δV⟫ ≤ ⟪G δx, δy⁰⟫ − τ β s² − τ γ |δx|²`;
* `|δx|² − 2 τ √Λ |δx| (|δx| + s) ≤ E|δU|² ≤ (1 + (1 + 2Λ) τ) |δx|² + (1 + 2Λ) τ s²`;
* `|δy⁰|² ≤ (1 + (6Λ + 2) τ) |δy|² + (6Λ + 2) τ |δx|² + τ ‖δk‖² / 2`;
* `|δy|² ≤ 4 |δy⁰|² + 4 τ² Λ (|δx|² + ‖δk‖²)`.

## Main statements

* `CellNoise.inner_next_sub_le` — the pairing step.
* `CellNoise.norm_next_sub_sq_le`, `CellNoise.le_norm_next_sub_sq` — the energy of the state.
* `PtCoeffs.LipSq.norm_value_sq_le`, `PtCoeffs.LipSq.norm_value_sq_le_crude`,
  `PtCoeffs.LipSq.norm_sq_le_value` — the driver step.
-/

namespace APosteriori.OneStep

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {X Y A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {P : Measure Ω} [IsProbabilityMeasure P] {G : X →L[ℝ] Y} {τ Λ β γ : ℝ}
  {c : PtCoeffs X Y A B} {x x' : X} {y y' : Y} {k k' : B}

/-- The value `y + τ f(x, y, k)` of the next field. -/
def PtCoeffs.value (c : PtCoeffs X Y A B) (τ : ℝ) (x : X) (y : Y) (k : B) : Y :=
  y + τ • c.f x y k

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [CompleteSpace Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] in
theorem PtCoeffs.value_sub (c : PtCoeffs X Y A B) (τ : ℝ) :
    c.value τ x y k - c.value τ x' y' k' = (y - y') + τ • (c.f x y k - c.f x' y' k') := by
  simp only [value, smul_sub]; abel

/-! ### The Lipschitz bound of the single coefficients -/

namespace PtCoeffs.LipSq

variable (hc : c.LipSq Λ)
include hc

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [InnerProductSpace ℝ A] [InnerProductSpace ℝ B] in
theorem b_le : ‖c.b x y k - c.b x' y' k'‖ ^ 2
    ≤ Λ * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2) := by
  have := hc x x' y y' k k'
  nlinarith [sq_nonneg ‖c.s x y k - c.s x' y' k'‖, sq_nonneg ‖c.f x y k - c.f x' y' k'‖]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [InnerProductSpace ℝ A] [InnerProductSpace ℝ B] in
theorem f_le : ‖c.f x y k - c.f x' y' k'‖ ^ 2
    ≤ Λ * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2) := by
  have := hc x x' y y' k k'
  nlinarith [sq_nonneg ‖c.s x y k - c.s x' y' k'‖, sq_nonneg ‖c.b x y k - c.b x' y' k'‖]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [InnerProductSpace ℝ A] [InnerProductSpace ℝ B] in
theorem b_add_s_le : ‖c.b x y k - c.b x' y' k'‖ ^ 2 + ‖c.s x y k - c.s x' y' k'‖ ^ 2
    ≤ Λ * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2) := by
  have := hc x x' y y' k k'
  nlinarith [sq_nonneg ‖c.f x y k - c.f x' y' k'‖]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [CompleteSpace Y] [InnerProductSpace ℝ A]
  [InnerProductSpace ℝ B] in
/-- `|δy⁰|² ≤ (1 + (1 + 2Λ) τ) |δy|² + (1 + 2Λ) τ (|δx|² + ‖δk‖²)`. -/
theorem norm_value_sq_le_crude (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ‖c.value τ x y k - c.value τ x' y' k'‖ ^ 2
      ≤ (1 + (1 + 2 * Λ) * τ) * ‖y - y'‖ ^ 2
        + (1 + 2 * Λ) * τ * (‖x - x'‖ ^ 2 + ‖k - k'‖ ^ 2) := by
  have hf := hc.f_le (x := x) (x' := x') (y := y) (y' := y') (k := k) (k' := k')
  rw [c.value_sub]
  set a := y - y'
  set q := c.f x y k - c.f x' y' k'
  have h1 : ‖a + τ • q‖ ^ 2 ≤ (1 + τ) * ‖a‖ ^ 2 + 2 * τ * ‖q‖ ^ 2 := by
    have h2 : ‖a + τ • q‖ ≤ ‖a‖ + τ * ‖q‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hτ]
    have h3 : ‖a + τ • q‖ ^ 2 ≤ (‖a‖ + τ * ‖q‖) ^ 2 := by gcongr
    nlinarith [mul_nonneg hτ (sq_nonneg (‖a‖ - ‖q‖)),
      mul_nonneg (mul_nonneg hτ (sub_nonneg.2 hτ1)) (sq_nonneg ‖q‖)]
  have h4 := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2 * τ)
  nlinarith [mul_nonneg hτ (sq_nonneg ‖x - x'‖), mul_nonneg hτ (sq_nonneg ‖k - k'‖)]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [CompleteSpace Y] [InnerProductSpace ℝ A]
  [InnerProductSpace ℝ B] in
/-- `|δy⁰|² ≤ (1 + (6Λ + 2) τ) |δy|² + (6Λ + 2) τ |δx|² + τ ‖δk‖² / 2` for `4Λτ ≤ 1`. -/
theorem norm_value_sq_le (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ) (hτΛ : 4 * Λ * τ ≤ 1) :
    ‖c.value τ x y k - c.value τ x' y' k'‖ ^ 2
      ≤ (1 + (6 * Λ + 2) * τ) * ‖y - y'‖ ^ 2 + (6 * Λ + 2) * τ * ‖x - x'‖ ^ 2
        + τ / 2 * ‖k - k'‖ ^ 2 := by
  have hf := hc.f_le (x := x) (x' := x') (y := y) (y' := y') (k := k) (k' := k')
  rw [c.value_sub]
  set a := y - y'
  set q := c.f x y k - c.f x' y' k'
  set S := ‖x - x'‖ ^ 2 + ‖a‖ ^ 2 + ‖k - k'‖ ^ 2
  have hS : 0 ≤ S := by positivity
  have h1 : 2 * inner ℝ a q ≤ 4 * Λ * ‖a‖ ^ 2 + S / 4 := by
    have h2 : ‖q‖ ≤ Real.sqrt Λ * Real.sqrt S := by
      rw [← Real.sqrt_mul hΛ]; exact Real.le_sqrt_of_sq_le hf
    have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg a)
    have h4 := real_inner_le_norm a q
    nlinarith [sq_nonneg (2 * Real.sqrt Λ * ‖a‖ - Real.sqrt S / 2), Real.sq_sqrt hΛ,
      Real.sq_sqrt hS]
  have h5 : τ ^ 2 * ‖q‖ ^ 2 ≤ τ / 4 * S := by
    have h6 := mul_le_mul_of_nonneg_left hf (sq_nonneg τ)
    nlinarith [mul_le_mul_of_nonneg_right hτΛ (mul_nonneg hτ hS)]
  have h7 : ‖a + τ • q‖ ^ 2 = ‖a‖ ^ 2 + τ * (2 * inner ℝ a q) + τ ^ 2 * ‖q‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have h8 := mul_le_mul_of_nonneg_left h1 hτ
  have e1 : 0 ≤ τ * ‖a‖ ^ 2 := by positivity
  have e2 : 0 ≤ τ * ‖x - x'‖ ^ 2 := by positivity
  have e3 := mul_nonneg hΛ e1
  have e4 := mul_nonneg hΛ e2
  rw [h7]
  simp only [S] at h8 h5 ⊢
  nlinarith

omit [InnerProductSpace ℝ X] [CompleteSpace X] [CompleteSpace Y] [InnerProductSpace ℝ A]
  [InnerProductSpace ℝ B] in
/-- `|δy|² ≤ 4 |δy⁰|² + 4 τ² Λ (|δx|² + ‖δk‖²)` for `τ ≤ 1` and `4Λτ ≤ 1`. -/
theorem norm_sq_le_value (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτΛ : 4 * Λ * τ ≤ 1) :
    ‖y - y'‖ ^ 2 ≤ 4 * ‖c.value τ x y k - c.value τ x' y' k'‖ ^ 2
      + 4 * τ ^ 2 * Λ * (‖x - x'‖ ^ 2 + ‖k - k'‖ ^ 2) := by
  have hf := hc.f_le (x := x) (x' := x') (y := y) (y' := y') (k := k) (k' := k')
  have e := c.value_sub τ (x := x) (x' := x') (y := y) (y' := y') (k := k) (k' := k')
  set w := c.value τ x y k - c.value τ x' y' k'
  set a := y - y'
  set q := c.f x y k - c.f x' y' k'
  have h1 : ‖a‖ ≤ ‖w‖ + τ * ‖q‖ := by
    have : a = w - τ • q := by rw [e]; abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hτ]
  have h2 : ‖a‖ ^ 2 ≤ (‖w‖ + τ * ‖q‖) ^ 2 := by gcongr
  have h3 := mul_le_mul_of_nonneg_left hf (sq_nonneg τ)
  have h4 : τ ^ 2 * Λ * ‖a‖ ^ 2 ≤ 1 / 4 * ‖a‖ ^ 2 := by
    gcongr
    nlinarith
  nlinarith [sq_nonneg (‖w‖ - τ * ‖q‖)]

end PtCoeffs.LipSq

/-! ### The state after one step -/

namespace CellNoise

variable (N : CellNoise P G A B τ)

omit [CompleteSpace X] in
/-- **The pairing step**: `E⟪G δU, δV⟫ ≤ ⟪G δx, δy⁰⟫ − τ β (|δy|² + ‖δk‖²) − τ γ |δx|²`. -/
theorem inner_next_sub_le (hc : c.Mono G N.GK β γ) {V V' : Lp Y 2 P} (h : N.IsProj V y k)
    (h' : N.IsProj V' y' k') :
    inner ℝ (G.compLp (N.next c x y k - N.next c x' y' k')) (V - V')
      ≤ inner ℝ (G (x - x')) (c.value τ x y k - c.value τ x' y' k')
        - τ * (β * (‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2) + γ * ‖x - x'‖ ^ 2) := by
  have hm := mul_le_mul_of_nonneg_left (hc x x' y y' k k') N.τ_pos.le
  rw [N.next_sub, (h.sub h').inner_comp, c.value_sub]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm (G (x - x')) (c.f x y k - c.f x' y' k')] at hm
  linarith

omit [CompleteSpace Y] in
theorem norm_next_sub_sq :
    ‖N.next c x y k - N.next c x' y' k'‖ ^ 2
      = ‖x - x' + τ • (c.b x y k - c.b x' y' k')‖ ^ 2
        + τ * ‖c.s x y k - c.s x' y' k'‖ ^ 2 := by
  rw [N.next_sub, N.norm_const_add_NX_sq]

omit [CompleteSpace Y] in
/-- `E|δU|² ≤ (1 + (1 + 2Λ) τ) |δx|² + (1 + 2Λ) τ (|δy|² + ‖δk‖²)`. -/
theorem norm_next_sub_sq_le (hc : c.LipSq Λ) (hτ1 : τ ≤ 1) :
    ‖N.next c x y k - N.next c x' y' k'‖ ^ 2
      ≤ (1 + (1 + 2 * Λ) * τ) * ‖x - x'‖ ^ 2
        + (1 + 2 * Λ) * τ * (‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2) := by
  have hτ := N.τ_pos.le
  have hl := hc.b_add_s_le (x := x) (x' := x') (y := y) (y' := y') (k := k) (k' := k')
  rw [N.norm_next_sub_sq]
  set a := x - x'
  set q := c.b x y k - c.b x' y' k'
  have h1 : ‖a + τ • q‖ ^ 2 ≤ (1 + τ) * ‖a‖ ^ 2 + 2 * τ * ‖q‖ ^ 2 := by
    have h2 : ‖a + τ • q‖ ≤ ‖a‖ + τ * ‖q‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hτ]
    have h3 : ‖a + τ • q‖ ^ 2 ≤ (‖a‖ + τ * ‖q‖) ^ 2 := by gcongr
    nlinarith [mul_nonneg hτ (sq_nonneg (‖a‖ - ‖q‖)),
      mul_nonneg (mul_nonneg hτ (sub_nonneg.2 hτ1)) (sq_nonneg ‖q‖)]
  have h4 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * τ)
  nlinarith [mul_nonneg hτ (sq_nonneg ‖y - y'‖), mul_nonneg hτ (sq_nonneg ‖k - k'‖),
    mul_nonneg hτ (sq_nonneg ‖c.s x y k - c.s x' y' k'‖)]

omit [CompleteSpace Y] in
/-- `E|δU|² ≥ |δx|² − 2 τ √Λ |δx| (|δx| + s)` with `s = (|δy|² + ‖δk‖²)^{1/2}`. -/
theorem le_norm_next_sub_sq (hc : c.LipSq Λ) (hΛ : 0 ≤ Λ) :
    ‖x - x'‖ ^ 2 - 2 * τ * Real.sqrt Λ * ‖x - x'‖
        * (‖x - x'‖ + Real.sqrt (‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2))
      ≤ ‖N.next c x y k - N.next c x' y' k'‖ ^ 2 := by
  have hτ := N.τ_pos.le
  have hl := hc.b_le (x := x) (x' := x') (y := y) (y' := y') (k := k) (k' := k')
  rw [N.norm_next_sub_sq, norm_add_sq_real, inner_smul_right]
  set a := x - x'
  set q := c.b x y k - c.b x' y' k'
  set s := Real.sqrt (‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2)
  have hs : s ^ 2 = ‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h1 : ‖q‖ ≤ Real.sqrt Λ * (‖a‖ + s) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hΛ]
    refine hl.trans (mul_le_mul_of_nonneg_left ?_ hΛ)
    nlinarith [mul_nonneg (norm_nonneg a) hs0]
  have h2 : -(‖a‖ * ‖q‖) ≤ inner ℝ a q := neg_le_of_abs_le (abs_real_inner_le_norm a q)
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hτ (norm_nonneg a))
  have h4 := mul_le_mul_of_nonneg_left h2 hτ
  nlinarith [sq_nonneg ‖τ • q‖, mul_nonneg hτ (sq_nonneg ‖c.s x y k - c.s x' y' k'‖)]

end CellNoise

end APosteriori.OneStep
