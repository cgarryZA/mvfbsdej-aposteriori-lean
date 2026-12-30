/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.SlopeStep.Basic
import LevyStochCalc.Probability.GaussianPoincare

/-!
# The one-step drift inequality of the observable

Let `P` be the slope of the step at the time `h'`, `P' = r / (1 - e)`, `Q = P - a` the derivative
of its field with `a = ½ τ |Σ_q(h', P)| r² / (1 - e)`, and `p = E Q(y + w)`,
`w ∼ N(0, τ Σ(h, p))`, the slope of the next step at the time `h ≥ h'`. Then

`E G(h', P(y + w)) ≥ G(h, p) - (λ(h) - λ(h')) - K τ^{3/2}`

with `K` depending only on the coefficients and on the bound of `r` and `e`. The Gaussian Poincaré
inequality bounds `E (P - p)²` by `τ Σ E r²`, the excess `E P - p` is at least `½ τ |Σ_q| E r²`,
and `0 ≤ G_q |Σ_q| + G_qq Σ`.

## Main definitions

* `SlopeCoeff.driftConst` — the constant `K`.

## Main statements

* `SlopeCoeff.drift_le` — the inequality.
-/

namespace APosteriori.Slope

open Set MeasureTheory ProbabilityTheory LevyStochCalc.Probability
open scoped NNReal

namespace SlopeCoeff

variable {T : ℝ} (S : SlopeCoeff T)

/-- The bound `L = C B² + 2 B` of `|P(y + w) - p|` relative to `|w| + √τ`. -/
noncomputable def slopeOsc (B : ℝ) : ℝ := S.C * B ^ 2 + 2 * B

/-- **The constant of the drift inequality.** -/
noncomputable def driftConst (B : ℝ) : ℝ :=
  S.C * (S.C * B ^ 2 * S.slopeOsc B + S.C * B ^ 3 / 2)
    + S.C * (S.C * B ^ 2 + 6 * B ^ 3 + S.C ^ 2 * B ^ 4) / 2 + 12 * S.C * S.slopeOsc B ^ 3

theorem driftConst_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ S.driftConst B := by
  have := S.C_nonneg
  unfold driftConst slopeOsc
  positivity

end SlopeCoeff

/-- `(a + b)³` against even powers of `a`, for `b > 0`. -/
theorem add_pow_three_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (a + b) ^ 3 ≤ 4 * b ^ 3 + 2 * b * a ^ 2 + 2 / b * a ^ 4 := by
  have h1 : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg ha hb.le) (sq_nonneg (a - b))]
  have h2 : 4 * a ^ 3 ≤ 2 * b * a ^ 2 + 2 / b * a ^ 4 := by
    have : 2 * b * a ^ 2 + 2 / b * a ^ 4 - 4 * a ^ 3 = 2 / b * (a ^ 2 * (a - b) ^ 2) := by
      field_simp; ring
    have h3 : 0 ≤ 2 / b * (a ^ 2 * (a - b) ^ 2) := by positivity
    linarith
  linarith

/-- The third moment of `|w| + √τ` is `O(τ^{3/2})` for a Gaussian of variance at most `τ`. -/
theorem exists_cubic_majorant {τ : ℝ} (hτ : 0 < τ) {v : ℝ≥0} (hv : (v : ℝ) ≤ τ) :
    ∃ M : ℝ → ℝ, Integrable M (gaussianReal 0 v) ∧ (∀ w, (|w| + √τ) ^ 3 ≤ M w) ∧
      ∫ w, M w ∂gaussianReal 0 v ≤ 12 * (τ * √τ) := by
  have hs := Real.sqrt_pos.2 hτ
  obtain ⟨h1, h2⟩ := integral_even_quartic_gaussianReal v (4 * √τ ^ 3) (2 * √τ) (2 / √τ)
  refine ⟨_, h1, fun w => ?_, ?_⟩
  · have := add_pow_three_le (abs_nonneg w) hs
    rwa [sq_abs, (show Even 4 by decide).pow_abs] at this
  · rw [h2]
    have e1 := Real.mul_self_sqrt hτ.le
    have h3 : (v : ℝ) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ v.coe_nonneg hv 2
    calc _ ≤ 4 * √τ ^ 3 + 2 * √τ * τ + 2 / √τ * (3 * τ ^ 2) := by gcongr
      _ = 12 * (τ * √τ) := by
        have e2 : 2 / √τ * (3 * τ ^ 2) = 6 * (τ * √τ) := by
          rw [div_mul_eq_mul_div, div_eq_iff hs.ne']
          linear_combination (-6 : ℝ) * τ * e1
        rw [e2]
        linear_combination 4 * √τ * e1

/-- `1 / (1 - e)² ≤ 1 + 6 |e|` for `|e| ≤ 1/2`, in the form used for squares. -/
theorem div_sq_le_of_abs_le_half {r e : ℝ} (he : |e| ≤ 1 / 2) :
    (r / (1 - e)) ^ 2 ≤ r ^ 2 * (1 + 6 * |e|) := by
  have h1 : 0 < 1 - e := by linarith [le_abs_self e]
  have h2 : (1 - |e|) ^ 2 ≤ (1 - e) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [le_abs_self e]) 2
  have h0 := abs_nonneg e
  have h3 : 1 ≤ (1 + 6 * |e|) * (1 - |e|) ^ 2 := by
    nlinarith [mul_nonneg h0 (mul_nonneg (by linarith : 0 ≤ 1 - 2 * |e|)
      (by linarith : 0 ≤ 4 - 3 * |e|))]
  have h4 : 1 ≤ (1 + 6 * |e|) * (1 - e) ^ 2 :=
    h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  rw [div_pow, div_le_iff₀ (by positivity), mul_assoc]
  exact le_mul_of_one_le_right (sq_nonneg r) h4

/-- A slope `P ∈ [0, 1]` with derivative `r / (1 - e)` and the bounds `|r| ≤ B`,
`|e| ≤ min (1/2) (B √τ)`. -/
structure SlopeBounds (B τ : ℝ) (P r e : ℝ → ℝ) : Prop where
  mem : ∀ x, P x ∈ Icc (0 : ℝ) 1
  deriv : ∀ x, HasDerivAt P (r x / (1 - e x)) x
  r_cont : Continuous r
  e_cont : Continuous e
  abs_r_le : ∀ x, |r x| ≤ B
  abs_e_le : ∀ x, |e x| ≤ 1 / 2
  abs_e_le' : ∀ x, |e x| ≤ B * √τ

namespace SlopeBounds

variable {B τ : ℝ} {P r e : ℝ → ℝ} (H : SlopeBounds B τ P r e)
include H

theorem nonneg : 0 ≤ B := (abs_nonneg _).trans (H.abs_r_le 0)

theorem pos (x : ℝ) : 0 < 1 - e x := by linarith [(abs_le.1 (H.abs_e_le x)).2]

theorem sq_r_le (x : ℝ) : r x ^ 2 ≤ B ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (H.abs_r_le x) 2

theorem continuous : Continuous P :=
  continuous_iff_continuousAt.2 fun x => (H.deriv x).continuousAt

theorem continuous_deriv : Continuous fun x => r x / (1 - e x) :=
  H.r_cont.div (continuous_const.sub H.e_cont) fun x => (H.pos x).ne'

theorem abs_deriv_le (x : ℝ) : |r x / (1 - e x)| ≤ 2 * B := by
  rw [abs_div, abs_of_pos (H.pos x), div_le_iff₀ (H.pos x)]
  nlinarith [H.abs_r_le x, (abs_le.1 (H.abs_e_le x)).2, H.nonneg]

theorem growth : HasLinearGrowth P := .of_bounded H.continuous (M := 1) fun x =>
  abs_le.2 ⟨by linarith [(H.mem x).1], (H.mem x).2⟩

theorem growth_sq_r : HasLinearGrowth fun x => r x ^ 2 := .of_bounded (H.r_cont.pow 2) fun x => by
  rw [abs_of_nonneg (sq_nonneg _)]; exact H.sq_r_le x

theorem abs_sub_le (y w : ℝ) : |P (y + w) - P y| ≤ 2 * B * |w| := by
  have hB := H.nonneg
  have := (lipschitzWith_of_hasDerivAt_abs_le H.deriv H.abs_deriv_le).dist_le_mul (y + w) y
  rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
    add_sub_cancel_left] at this

theorem abs_gaussAvg_sub_le (v : ℝ≥0) (y : ℝ) : |gaussAvg v P y - P y| ≤ 2 * B * √v := by
  have hB := H.nonneg
  have h1 := abs_gaussAvg_sub_le_of_lipschitz
    (lipschitzWith_of_hasDerivAt_abs_le H.deriv H.abs_deriv_le) v y
  rwa [Real.coe_toNNReal _ (by positivity)] at h1

end SlopeBounds

namespace SlopeCoeff

variable {T : ℝ} (S : SlopeCoeff T) {h h' τ B y p : ℝ} {P Q r e : ℝ → ℝ}

/-- The excess `½ τ |Σ_q(h, P)| r² / (1 - e)` of the slope over the derivative of the field. -/
noncomputable def excess (h τ : ℝ) (P r e : ℝ → ℝ) (x : ℝ) : ℝ :=
  τ / 2 * |S.Sq h (P x)| * r x ^ 2 / (1 - e x)

theorem excess_nonneg (hτ : 0 < τ) (H : SlopeBounds B τ P r e) (x : ℝ) :
    0 ≤ S.excess h τ P r e x := by
  have := H.pos x
  unfold excess
  positivity

theorem excess_le (hh : h ∈ Icc 0 T) (hτ : 0 < τ) (H : SlopeBounds B τ P r e) (x : ℝ) :
    S.excess h τ P r e x ≤ S.C * B ^ 2 * τ := by
  have hC := S.C_nonneg
  refine (div_le_iff₀ (H.pos x)).2 ?_
  calc τ / 2 * |S.Sq h (P x)| * r x ^ 2 ≤ τ / 2 * S.C * B ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (S.abs_Sq_le h hh _ (H.mem x)) (half_pos hτ).le)
          (H.sq_r_le x) (sq_nonneg _) (by positivity)
    _ = S.C * B ^ 2 * τ * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (H.abs_e_le x)).2]) (by positivity)

theorem growth_excess (hh : h ∈ Icc 0 T) (hτ : 0 < τ) (H : SlopeBounds B τ P r e) :
    HasLinearGrowth (S.excess h τ P r e) :=
  .of_bounded (((continuous_const.mul ((S.continuousOn_Sq hh).comp_continuous H.continuous
    H.mem).abs).mul (H.r_cont.pow 2)).div (continuous_const.sub H.e_cont) fun x => (H.pos x).ne')
    fun x => by rw [abs_of_nonneg (S.excess_nonneg hτ H x)]; exact S.excess_le hh hτ H x

/-- **The mean excess** is at least `½ τ |Σ_q(h', p)| E r²` up to `O(τ^{3/2})`. -/
theorem le_gaussAvg_excess (hh' : h' ∈ Icc 0 T) (hτ : 0 < τ) (H : SlopeBounds B τ P r e)
    (hp : p ∈ Icc (0 : ℝ) 1) {L : ℝ} (hL0 : 0 ≤ L) {v : ℝ≥0} (hvτ : (v : ℝ) ≤ τ)
    (hosc : ∀ w, |P (y + w) - p| ≤ L * (|w| + √τ)) :
    τ / 2 * |S.Sq h' p| * ∫ w, r (y + w) ^ 2 ∂gaussianReal 0 v
      - (S.C * B ^ 2 * L + S.C * B ^ 3 / 2) * (τ * √τ) ≤ gaussAvg v (S.excess h' τ P r e) y := by
  have hC := S.C_nonneg
  have hB := H.nonneg
  have hst := Real.sqrt_pos.2 hτ
  have hsv : √(v : ℝ) ≤ √τ := Real.sqrt_le_sqrt hvτ
  set γ := gaussianReal 0 v
  set a := S.excess h' τ P r e with ha
  have hag : HasLinearGrowth a := S.growth_excess hh' hτ H
  have ir : Integrable (fun w => r (y + w) ^ 2) γ := H.growth_sq_r.integrable_translate v y
  set μ := gaussAvg v a y
  set R := ∫ w, r (y + w) ^ 2 ∂γ
  set F : ℝ → ℝ := fun x => a x - τ / 2 * |S.Sq h' p| * r x ^ 2 with hF
  have hFb : ∀ w, -(τ / 2 * (S.C * B ^ 3 * √τ + S.C * L * √τ * B ^ 2)
      + τ / 2 * S.C * L * B ^ 2 * |w|) ≤ F (y + w) := fun w => by
    set x := y + w
    have q0 := abs_nonneg (S.Sq h' (P x))
    have q1 : 1 - B * √τ ≤ 1 / (1 - e x) := by
      rw [le_div_iff₀ (H.pos x)]
      have h1 := abs_le.1 (H.abs_e_le' x)
      have h2 := abs_le.1 (H.abs_e_le x)
      nlinarith [mul_nonneg hB hst.le, sq_nonneg (e x)]
    have q2 := S.abs_Sq_le h' hh' _ (H.mem x)
    have q3 : |S.Sq h' p| - |S.Sq h' (P x)| ≤ S.C * (L * (|w| + √τ)) := by
      refine (abs_sub_abs_le_abs_sub _ _).trans ((S.Sq_lip h' hh' _ hp _ (H.mem x)).trans ?_)
      rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hosc w) hC
    have q4 : |S.Sq h' (P x)| * r x ^ 2 * (1 - B * √τ) ≤
        |S.Sq h' (P x)| * r x ^ 2 * (1 / (1 - e x)) :=
      mul_le_mul_of_nonneg_left q1 (by positivity)
    have q5 : |S.Sq h' (P x)| * r x ^ 2 * (B * √τ) ≤ S.C * B ^ 2 * (B * √τ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul q2 (H.sq_r_le x) (sq_nonneg _) hC) (by positivity)
    have q6 : (|S.Sq h' p| - |S.Sq h' (P x)|) * r x ^ 2 ≤
        S.C * (L * (|w| + √τ)) * B ^ 2 :=
      (mul_le_mul_of_nonneg_right q3 (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (H.sq_r_le x) (by positivity))
    have q7 : -(S.C * B ^ 2 * (B * √τ) + S.C * (L * (|w| + √τ)) * B ^ 2) ≤
        |S.Sq h' (P x)| * r x ^ 2 * (1 / (1 - e x)) - |S.Sq h' p| * r x ^ 2 := by
      linarith
    have q8 := mul_le_mul_of_nonneg_left q7 (half_pos hτ).le
    have q9 : F x = τ / 2 * (|S.Sq h' (P x)| * r x ^ 2 * (1 / (1 - e x))
        - |S.Sq h' p| * r x ^ 2) := by simp only [hF, ha, excess]; ring
    rw [q9]
    linarith
  have iF : Integrable (fun w => F (y + w)) γ :=
    (hag.integrable_translate v y).sub (ir.const_mul _)
  have eF : ∫ w, F (y + w) ∂γ = μ - τ / 2 * |S.Sq h' p| * R := by
    simp only [hF]
    rw [integral_sub (hag.integrable_translate v y) (ir.const_mul _), integral_const_mul]
    rfl
  set k := τ / 2 * (S.C * B ^ 3 * √τ + S.C * L * √τ * B ^ 2)
  set Λ := τ / 2 * S.C * L * B ^ 2
  have hΛ : 0 ≤ Λ := by positivity
  have h3 : k + Λ * √τ = (S.C * B ^ 2 * L + S.C * B ^ 3 / 2) * (τ * √τ) := by
    simp only [k, Λ]; ring
  have iw : Integrable (fun w : ℝ => |w|) γ := by
    have := (HasLinearGrowth.of_lipschitz LipschitzWith.id).integrable_translate v 0
    simpa using this.abs
  have hw : ∫ w, |w| ∂γ ≤ √τ := by
    have h1 := abs_gaussAvg_le_of_affine (F := fun x => |x|) (v := v) (y := 0) (k := 0)
      (Λ := 1) zero_le_one (fun w => by simp)
    rw [gaussAvg] at h1
    simp only [zero_add, one_mul] at h1
    exact ((le_abs_self _).trans h1).trans hsv
  clear_value k Λ
  have h1 := integral_mono (((integrable_const k).add (iw.const_mul Λ)).neg) iF hFb
  rw [eF, integral_neg', integral_add' (integrable_const k) (iw.const_mul Λ),
    integral_const_mul, integral_const] at h1
  simp only [probReal_univ, one_smul] at h1
  have h2 : Λ * ∫ w, |w| ∂γ ≤ Λ * √τ := mul_le_mul_of_nonneg_left hw hΛ
  linarith

/-- **The second moment** of `P - p` is at most `τ Σ(h', p) E r²` up to `O(τ^{3/2})`. -/
theorem integral_sub_sq_le (hτ : 0 < τ) (hτ1 : τ ≤ 1) (H : SlopeBounds B τ P r e) {v : ℝ≥0}
    (hvτ : (v : ℝ) ≤ τ) (hvS : (v : ℝ) ≤ τ * S.Sg h' p + S.C * τ ^ 2) {μ : ℝ}
    (hμe : gaussAvg v P y - p = μ) (hμ0 : 0 ≤ μ) (hμC : μ ≤ S.C * B ^ 2 * τ) :
    ∫ w, (P (y + w) - p) ^ 2 ∂gaussianReal 0 v
      ≤ τ * S.Sg h' p * ∫ w, r (y + w) ^ 2 ∂gaussianReal 0 v
      + (S.C * B ^ 2 + 6 * B ^ 3 + S.C ^ 2 * B ^ 4) * (τ * √τ) := by
  have hC := S.C_nonneg
  have hB := H.nonneg
  have hst := Real.sqrt_pos.2 hτ
  have hττ : τ ^ 2 ≤ τ * √τ := by
    nlinarith [Real.mul_self_sqrt hτ.le, Real.sqrt_le_one.2 hτ1]
  set γ := gaussianReal 0 v
  have ir : Integrable (fun w => r (y + w) ^ 2) γ := H.growth_sq_r.integrable_translate v y
  set R := ∫ w, r (y + w) ^ 2 ∂γ
  have hR0 : 0 ≤ R := integral_nonneg fun w => sq_nonneg _
  have hRB : R ≤ B ^ 2 := (le_abs_self _).trans (abs_gaussAvg_le (F := fun x => r x ^ 2)
    (fun x => by rw [abs_of_nonneg (sq_nonneg _)]; exact H.sq_r_le x) v y)
  have h1 := integral_sub_const_sq_le H.deriv H.continuous_deriv H.abs_deriv_le v y p
  rw [hμe] at h1
  have h2 : ∫ w, (r (y + w) / (1 - e (y + w))) ^ 2 ∂γ ≤ R + 6 * B ^ 3 * √τ := by
    have hg2 : HasLinearGrowth fun x => (r x / (1 - e x)) ^ 2 :=
      .of_bounded (H.continuous_deriv.pow 2) (M := (2 * B) ^ 2) fun x => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (H.abs_deriv_le x) 2
    have := integral_mono (hg2.integrable_translate v y)
      (ir.add (integrable_const (6 * B ^ 3 * √τ))) (fun w => by
        have h3 := div_sq_le_of_abs_le_half (r := r (y + w)) (H.abs_e_le (y + w))
        have h4 : r (y + w) ^ 2 * |e (y + w)| ≤ B ^ 2 * (B * √τ) :=
          mul_le_mul (H.sq_r_le _) (H.abs_e_le' _) (abs_nonneg _) (by positivity)
        simp only [Pi.add_apply]
        nlinarith)
    rw [integral_add' ir (integrable_const _), integral_const] at this
    simpa using this
  have h3 : (v : ℝ) * ∫ w, (r (y + w) / (1 - e (y + w))) ^ 2 ∂γ
      ≤ v * (R + 6 * B ^ 3 * √τ) := mul_le_mul_of_nonneg_left h2 v.coe_nonneg
  have h4 : (v : ℝ) * R ≤ (τ * S.Sg h' p + S.C * τ ^ 2) * R :=
    mul_le_mul_of_nonneg_right hvS hR0
  have h5 : (v : ℝ) * (6 * B ^ 3 * √τ) ≤ τ * (6 * B ^ 3 * √τ) := by gcongr
  have h6 : μ ^ 2 ≤ (S.C * B ^ 2 * τ) ^ 2 := pow_le_pow_left₀ hμ0 hμC 2
  have h7 : S.C * τ ^ 2 * R ≤ S.C * (τ * √τ) * B ^ 2 := by gcongr
  have h8 : (S.C * B ^ 2 * τ) ^ 2 ≤ S.C ^ 2 * B ^ 4 * (τ * √τ) := by
    calc _ = S.C ^ 2 * B ^ 4 * τ ^ 2 := by ring
      _ ≤ _ := by gcongr
  linarith

/-- **The Taylor lower bound** of the mean of the observable, up to `O(τ^{3/2})`. -/
theorem taylor_gaussAvg_le (hh' : h' ∈ Icc 0 T) (hτ : 0 < τ) (H : SlopeBounds B τ P r e)
    (hp : p ∈ Icc (0 : ℝ) 1) {L : ℝ} (hL0 : 0 ≤ L) {v : ℝ≥0} (hvτ : (v : ℝ) ≤ τ)
    (hosc : ∀ w, |P (y + w) - p| ≤ L * (|w| + √τ)) {μ : ℝ} (hμe : gaussAvg v P y - p = μ) :
    S.G h' p + S.Gq h' p * μ + S.Gqq h' p / 2 * ∫ w, (P (y + w) - p) ^ 2 ∂gaussianReal 0 v
        - S.C * L ^ 3 * (12 * (τ * √τ))
      ≤ ∫ w, S.G h' (P (y + w)) ∂gaussianReal 0 v := by
  have hC := S.C_nonneg
  have hPc := H.continuous
  have hP := H.mem
  have hPg := H.growth
  set γ := gaussianReal 0 v
  obtain ⟨M, iM, hM, hMτ⟩ := exists_cubic_majorant hτ hvτ
  have hGc : Continuous fun x => S.G h' (P x) := (S.continuousOn_G hh').comp_continuous hPc hP
  have hGg : HasLinearGrowth fun x => S.G h' (P x) :=
    .of_bounded hGc (M := S.zs) fun x => by
      rw [abs_of_nonneg (S.G_nonneg hh' (hP x))]; exact S.G_le h' hh' _ (hP x)
  have iP1 : Integrable (fun w => P (y + w) - p) γ :=
    (hPg.integrable_translate v y).sub (integrable_const p)
  have iP2 : Integrable (fun w => (P (y + w) - p) ^ 2) γ :=
    (HasLinearGrowth.of_bounded (F := fun x => (P x - p) ^ 2) ((hPc.sub continuous_const).pow 2)
      (M := 1) fun x => by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_le.2
          ⟨by linarith [(hP x).1, hp.2], by linarith [(hP x).2, hp.1]⟩)).integrable_translate v y
  have i1 : Integrable (fun w => S.G h' p + S.Gq h' p * (P (y + w) - p)) γ :=
    (integrable_const _).add (iP1.const_mul _)
  have i2 : Integrable (fun w => S.G h' p + S.Gq h' p * (P (y + w) - p)
      + S.Gqq h' p / 2 * (P (y + w) - p) ^ 2) γ := i1.add (iP2.const_mul _)
  have h1 := integral_mono (i2.sub (iM.const_mul (S.C * L ^ 3)))
    (hGg.integrable_translate v y) (fun w => by
      have h2 := (abs_le.1 (S.taylor hh' hp (hP (y + w)))).1
      have h3 : |P (y + w) - p| ^ 3 ≤ L ^ 3 * M w := by
        calc _ ≤ (L * (|w| + √τ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hosc w) 3
          _ = L ^ 3 * (|w| + √τ) ^ 3 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hM w) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 hC
      simp only [Pi.sub_apply]
      linarith)
  rw [integral_sub' i2 (iM.const_mul _), integral_add i1 (iP2.const_mul _),
    integral_add (integrable_const _) (iP1.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub (hPg.integrable_translate v y) (integrable_const p)] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  have h5 : ∫ w, P (y + w) ∂γ - p = μ := hμe
  rw [h5] at h1
  have h6 : S.C * L ^ 3 * ∫ w, M w ∂γ ≤ S.C * L ^ 3 * (12 * (τ * √τ)) :=
    mul_le_mul_of_nonneg_left hMτ (by positivity)
  linarith

/-- **The one-step drift inequality.** For the slope `P` of a step at the time `h'` and the slope
`p` of the next step at the time `h`, the observable satisfies
`G(h, p) - (λ(h) - λ(h')) - K τ^{3/2} ≤ E G(h', P(y + w))`, `w ∼ N(0, τ Σ(h, p))`. -/
theorem drift_le (hh : h ∈ Icc 0 T) (hh' : h' ∈ Icc 0 T) (hle : h' ≤ h) (hhh : h - h' ≤ τ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (H : SlopeBounds B τ P r e)
    (hQ : ∀ x, Q x = P x + τ / 2 * S.Sq h' (P x) * r x ^ 2 / (1 - e x))
    (hp : p ∈ Icc (0 : ℝ) 1) (hpQ : p = gaussAvg (S.var h τ p) Q y) :
    S.G h p - (S.lam h - S.lam h') - S.driftConst B * (τ * √τ)
      ≤ ∫ w, S.G h' (P (y + w)) ∂gaussianReal 0 (S.var h τ p) := by
  have hC := S.C_nonneg
  have hB := H.nonneg
  have hvτ := S.coe_var_le hh hτ hp
  have cv := S.coe_var hh hτ hp
  have hst := Real.sqrt_pos.2 hτ
  have hs1 : √τ ≤ 1 := Real.sqrt_le_one.2 hτ1
  have hτs : τ ≤ √τ := by nlinarith [Real.mul_self_sqrt hτ.le]
  have hGq0 := S.Gq_nonneg h' hh' p hp
  have hGqC := S.Gq_le h' hh' p hp
  have hGqq := S.abs_Gqq_le h' hh' p hp
  have hsign := S.sign_abs hh' hp
  have hvS : (S.var h τ p : ℝ) ≤ τ * S.Sg h' p + S.C * τ ^ 2 := by
    have h1 := (le_abs_self _).trans (S.Sg_lip_time h hh h' hh' p hp)
    rw [abs_of_nonneg (sub_nonneg.2 hle)] at h1
    have h2 := mul_le_mul_of_nonneg_left hhh hC
    rw [cv]; nlinarith
  set v := S.var h τ p
  set γ := gaussianReal 0 v
  set L := S.slopeOsc B with hL
  have hL2 : 2 * B ≤ L := by rw [hL, slopeOsc]; nlinarith [mul_nonneg hC (sq_nonneg B)]
  have hL0 : 0 ≤ L := by linarith
  have hag := S.growth_excess hh' hτ H
  have hQa : Q = fun x => P x - S.excess h' τ P r e x := funext fun x => by
    rw [hQ x, excess, abs_of_nonpos (S.Sq_nonpos h' hh' _ (H.mem x))]
    ring
  set μ := gaussAvg v (S.excess h' τ P r e) y with hμ
  have hμe : gaussAvg v P y - p = μ := by
    have h1 := hpQ
    rw [hQa, gaussAvg_sub H.growth hag] at h1
    linarith
  have hμ0 : 0 ≤ μ := integral_nonneg fun w => S.excess_nonneg hτ H _
  have hμC : μ ≤ S.C * B ^ 2 * τ := (le_abs_self _).trans (abs_gaussAvg_le (fun x => by
    rw [abs_of_nonneg (S.excess_nonneg hτ H x)]; exact S.excess_le hh' hτ H x) v y)
  have hPy : |P y - p| ≤ L * √τ := by
    have h1 := H.abs_gaussAvg_sub_le v y
    have h2 : 2 * B * √(v : ℝ) ≤ 2 * B * √τ := by gcongr
    have h3 : S.C * B ^ 2 * τ ≤ S.C * B ^ 2 * √τ := by gcongr
    have h4 : P y - p = μ - (gaussAvg v P y - P y) := by rw [← hμe]; ring
    rw [h4]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hμ0, hL, slopeOsc]
    linarith
  have hosc : ∀ w, |P (y + w) - p| ≤ L * (|w| + √τ) := fun w => by
    have h1 := abs_sub_le (P (y + w)) (P y) p
    have h2 : 2 * B * |w| ≤ L * |w| := by gcongr
    linarith [H.abs_sub_le y w]
  have hlow := S.le_gaussAvg_excess hh' hτ H hp hL0 hvτ hosc
  have hvar := S.integral_sub_sq_le hτ hτ1 H hvτ hvS hμe hμ0 hμC
  have hR0 : 0 ≤ ∫ w, r (y + w) ^ 2 ∂γ := integral_nonneg fun w => sq_nonneg _
  rw [← hμ] at hlow
  have hT := S.taylor_gaussAvg_le hh' hτ H hp hL0 hvτ hosc hμe
  have htime := S.time h hh h' hh' hle p hp
  have hττ0 : 0 ≤ τ * √τ := by positivity
  have hE0 : 0 ≤ ∫ w, (P (y + w) - p) ^ 2 ∂γ := integral_nonneg fun w => sq_nonneg _
  generalize ∫ w, (P (y + w) - p) ^ 2 ∂γ = E₂ at *
  generalize ∫ w, r (y + w) ^ 2 ∂γ = R at *
  generalize ∫ w, S.G h' (P (y + w)) ∂γ = Z at *
  clear_value μ L
  set k₁ := S.C * B ^ 2 * L + S.C * B ^ 3 / 2 with hk₁
  set k₂ := S.C * B ^ 2 + 6 * B ^ 3 + S.C ^ 2 * B ^ 4 with hk₂
  have hk₁0 : 0 ≤ k₁ := by positivity
  have hk₂0 : 0 ≤ k₂ := by positivity
  have hK : S.driftConst B * (τ * √τ) = S.C * k₁ * (τ * √τ) + S.C * k₂ / 2 * (τ * √τ)
      + S.C * L ^ 3 * (12 * (τ * √τ)) := by
    rw [driftConst, ← hL, hk₁, hk₂]; ring
  have hmain : -(S.C * k₁ * (τ * √τ) + S.C * k₂ / 2 * (τ * √τ)) ≤
      S.Gq h' p * μ + S.Gqq h' p / 2 * E₂ := by
    have n1 : 0 ≤ S.C * k₁ * (τ * √τ) := by positivity
    have n2 : 0 ≤ S.C * k₂ / 2 * (τ * √τ) := by positivity
    rcases le_total 0 (S.Gqq h' p) with hG | hG
    · have := mul_nonneg hGq0 hμ0
      have := mul_nonneg (div_nonneg hG zero_le_two) hE0
      linarith
    · have g1 := mul_le_mul_of_nonneg_left hlow hGq0
      have g2 := mul_le_mul_of_nonpos_left hvar (by linarith : S.Gqq h' p / 2 ≤ 0)
      have g3 : S.Gq h' p * (k₁ * (τ * √τ)) ≤ S.C * (k₁ * (τ * √τ)) := by gcongr
      have g4 : -S.C / 2 * (k₂ * (τ * √τ)) ≤ S.Gqq h' p / 2 * (k₂ * (τ * √τ)) :=
        mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 hGqq).1]) (by positivity)
      have g5 := mul_nonneg (mul_nonneg (half_pos hτ).le hR0) hsign
      linarith
  linarith

end SlopeCoeff

end APosteriori.Slope
