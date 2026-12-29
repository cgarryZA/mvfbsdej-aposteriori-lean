/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.Fields

/-!
# Linear growth of the solution of the one-step problem

The solution `(y, k)` of the one-step problem at `x` and the coefficients along it grow at most
linearly in `x`, with a constant independent of the cell length `τ ≤ 1`. With `ζ₀ = (v(x), 0)` and
`J` the step map, `J(ζ₀) − ζ₀` is the projection of `v(X'₀) − v(x)`, where `X'₀ = x + τ b₀ + N_X s₀`
has the coefficients of `(x, v(x), 0)`; so

`|J(ζ₀) − ζ₀|² ≤ C_v² (|b₀|² + ‖s₀‖²)`,

and the a priori bound `|ζ − ζ₀| ≤ C |ζ₀ − J(ζ₀)|` of the one-step problem gives the claim.

## Main statements

* `exists_growth_le` — the growth bound.
* `CellNoise.norm_next_sub_const_sq_le` — `E|X' − x|² ≤ τ (|b|² + ‖s‖²)`.
-/

namespace APosteriori.OneStep

open MeasureTheory WithLp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {X Y A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {P : Measure Ω} [IsProbabilityMeasure P] {G : X →L[ℝ] Y} {τ Λ β γ κ : ℝ}
  {c : PtCoeffs X Y A B} {K : NNReal} {v : X → Y}

omit [CompleteSpace Y] in
/-- `E|X' − x|² ≤ τ (|b|² + ‖s‖²)` for `τ ≤ 1`. -/
theorem CellNoise.norm_next_sub_const_sq_le (N : CellNoise P G A B τ) (hτ1 : τ ≤ 1) (x : X)
    (y : Y) (k : B) :
    ‖N.next c x y k - Lp.const 2 P x‖ ^ 2 ≤ τ * (‖c.b x y k‖ ^ 2 + ‖c.s x y k‖ ^ 2) := by
  have e : N.next c x y k - Lp.const 2 P x
      = Lp.const 2 P (τ • c.b x y k) + N.NX (c.s x y k) := by
    rw [CellNoise.next, map_add]; abel
  have hτ := N.τ_pos.le
  rw [e, N.norm_const_add_NX_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_nonneg (mul_nonneg hτ (sub_nonneg.2 hτ1)) (sq_nonneg ‖c.b x y k‖)]

/-- The step map at `(v(x), 0)`: `|J(ζ₀) − ζ₀|² ≤ K² (|b₀|² + ‖s₀‖²)` for `τ ≤ 1`. -/
theorem norm_stepMap_sub_self_sq_le [CompleteSpace B] (N : CellNoise P G A B τ)
    (hv : LipschitzWith K v) (hτ1 : τ ≤ 1) (x : X) :
    ‖stepMap N c hv x (toLp 2 (v x, 0)) - toLp 2 (v x, 0)‖ ^ 2
      ≤ K ^ 2 * (‖c.b x (v x) 0‖ ^ 2 + ‖c.s x (v x) 0‖ ^ 2) := by
  set J := stepMap N c hv x (toLp 2 (v x, 0)) with hJ
  have h1 : N.IsProj (Lp.const 2 P (v x)) (v x) (0 : B) :=
    ⟨integral_const_lp _, fun κ => by
      rw [real_inner_comm, N.inner_const_NY, inner_zero_right, mul_zero]⟩
  have h2 : N.IsProj (fieldLp hv (N.next c x (v x) 0)) J.fst J.snd :=
    isProj_stepMap (c := c) N hv x (toLp 2 (v x, 0))
  have h3 : fieldLp hv (Lp.const 2 P x) = Lp.const 2 P (v x) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_fieldLp hv (Lp.const 2 P x), Lp.coeFn_const (p := 2) (μ := P) x,
      Lp.coeFn_const (p := 2) (μ := P) (v x)] with ω e1 e2 e3
    rw [e1, e2, e3]; rfl
  have h4 := (h2.sub h1).norm_sq
  have h5 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_fieldLp_sub_le hv (N.next c x (v x) 0) (Lp.const 2 P x)) 2
  rw [h3, h4, mul_pow] at h5
  have h6 := mul_le_mul_of_nonneg_left
    (N.norm_next_sub_const_sq_le (c := c) hτ1 x (v x) 0) (sq_nonneg (K : ℝ))
  have e : ‖J - toLp 2 (v x, 0)‖ ^ 2 = ‖J.fst - v x‖ ^ 2 + ‖J.snd - 0‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, sub_fst, sub_snd]
    rfl
  have hτ := N.τ_pos
  refine le_of_mul_le_mul_left ?_ hτ
  rw [e]
  nlinarith [mul_nonneg (sub_nonneg.2 hτ1) (sq_nonneg ‖J.fst - v x‖),
    sq_nonneg ‖N.resid (fieldLp hv (N.next c x (v x) 0) - Lp.const 2 P (v x)) (J.fst - v x)
      (J.snd - 0)‖]

theorem norm_sq_le_two_mul_sub {W : Type*} [NormedAddCommGroup W] (p q : W) :
    ‖p‖ ^ 2 ≤ 2 * ‖p - q‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
  have h : ‖p‖ ≤ ‖p - q‖ + ‖q‖ := by simpa using norm_add_le (p - q) q
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖p - q‖ - ‖q‖)]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [InnerProductSpace ℝ A] [InnerProductSpace ℝ B] in
/-- The coefficients of a Lipschitz system grow at most linearly. -/
theorem PtCoeffs.LipSq.growth (hc : c.LipSq Λ) {K₀ : ℝ}
    (h0 : ‖c.b 0 0 0‖ ^ 2 + ‖c.s 0 0 0‖ ^ 2 + ‖c.f 0 0 0‖ ^ 2 ≤ K₀) (x : X) (y : Y) (k : B) :
    ‖c.b x y k‖ ^ 2 + ‖c.s x y k‖ ^ 2 + ‖c.f x y k‖ ^ 2
      ≤ 2 * Λ * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖k‖ ^ 2) + 2 * K₀ := by
  have h1 := hc x 0 y 0 k 0
  simp only [sub_zero] at h1
  linarith [norm_sq_le_two_mul_sub (c.b x y k) (c.b 0 0 0),
    norm_sq_le_two_mul_sub (c.s x y k) (c.s 0 0 0),
    norm_sq_le_two_mul_sub (c.f x y k) (c.f 0 0 0)]

/-- **Linear growth of the solution of the one-step problem**, uniformly in the cell length: for
coefficients with Lipschitz bound `Λ`, monotonicity constant `β ≥ 0` and values at `0` bounded by
`K₀`, and fields with Lipschitz constant `K`, `⟪G δx, δv⟫ ≥ κ |δx|²` and `|v(0)| ≤ C₀`, where
`β > 0` or `κ > 0`, every solution satisfies
`|y|² + ‖k‖² + |b|² + ‖s‖² + |f|² ≤ C (1 + |x|²)`. -/
theorem exists_growth_le [CompleteSpace B] (hΛ : 0 ≤ Λ) (hβ : 0 ≤ β) (hκ : 0 ≤ κ)
    (hreg : 0 < β ∨ 0 < κ) (G : X →L[ℝ] Y) (K : NNReal) (C₀ K₀ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (τ : ℝ) (N : CellNoise P G A B τ) (c : PtCoeffs X Y A B) (v : X → Y), τ ≤ 1 →
      c.LipSq Λ → c.Mono G N.GK β γ →
      ‖c.b 0 0 0‖ ^ 2 + ‖c.s 0 0 0‖ ^ 2 + ‖c.f 0 0 0‖ ^ 2 ≤ K₀ → LipschitzWith K v →
      FieldMono G κ v → ‖v 0‖ ≤ C₀ → ∀ x y k, IsOneStep N c v x y k →
      ‖y‖ ^ 2 + ‖k‖ ^ 2 + (‖c.b x y k‖ ^ 2 + ‖c.s x y k‖ ^ 2 + ‖c.f x y k‖ ^ 2)
        ≤ C * (1 + ‖x‖ ^ 2) := by
  obtain ⟨C, hC⟩ := exists_aprioriConst Λ hβ hκ hreg (norm_nonneg G) K
  set V := 2 * C₀ ^ 2 + 2 * (K : ℝ) ^ 2 with hV
  set M₀ := 2 * Λ * (1 + V) + 2 * |K₀| with hM₀
  set Z₀ := 2 * C ^ 2 * K ^ 2 * M₀ + 2 * V with hZ₀
  have hV0 : 0 ≤ V := by positivity
  have hM0 : 0 ≤ M₀ := by positivity
  have hZ0 : 0 ≤ Z₀ := by positivity
  refine ⟨(1 + 2 * Λ) * Z₀ + 2 * Λ + 2 * |K₀|, by positivity,
    fun τ N c v hτ1 hc hm h0 hv hvm hv0 x y k h => ?_⟩
  have hK₀ := le_abs_self K₀
  have hK₀0 := abs_nonneg K₀
  have hw : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  set w := 1 + ‖x‖ ^ 2 with hw'
  have h1 : ‖v x‖ ^ 2 ≤ V * w := by
    have e1 := norm_sq_le_two_mul_sub (v x) (v 0)
    have e2 : ‖v x - v 0‖ ^ 2 ≤ (K * ‖x‖) ^ 2 := by
      gcongr; simpa using hv.norm_sub_le x 0
    have e3 : ‖v 0‖ ^ 2 ≤ C₀ ^ 2 := by gcongr
    have e4 : 0 ≤ C₀ ^ 2 * ‖x‖ ^ 2 := by positivity
    have e5 : 0 ≤ (K : ℝ) ^ 2 := by positivity
    rw [hV, hw']
    nlinarith
  have h2 : ‖c.b x (v x) 0‖ ^ 2 + ‖c.s x (v x) 0‖ ^ 2 ≤ M₀ * w := by
    have e1 := hc.growth h0 x (v x) 0
    rw [norm_zero] at e1
    have e2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Λ)
    have e3 : 0 ≤ |K₀| * ‖x‖ ^ 2 := by positivity
    have e4 : ‖x‖ ^ 2 = w - 1 := by rw [hw']; ring
    rw [hM₀]
    nlinarith [sq_nonneg ‖c.f x (v x) 0‖]
  have h3 : ‖toLp 2 (y, k) - toLp 2 (v x, (0 : B))‖ ^ 2 ≤ C ^ 2 * (K ^ 2 * (M₀ * w)) := by
    have e1 := norm_sub_le_stepMap (N := N) (hv := hv) hc hΛ hm hvm hτ1 hC x
      ⟨zero_le_one, le_rfl⟩ (toLp 2 (y, k)) (toLp 2 (v x, (0 : B)))
    rw [h.stepMap_eq hv, one_smul, one_smul, sub_self, zero_sub, neg_sub] at e1
    have e2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    rw [mul_pow] at e2
    refine e2.trans ?_
    gcongr
    exact (norm_stepMap_sub_self_sq_le (c := c) N hv hτ1 x).trans (by gcongr)
  have h4 : ‖y‖ ^ 2 + ‖k‖ ^ 2 ≤ Z₀ * w := by
    have e1 := norm_sq_le_two_mul_sub (toLp 2 (y, k)) (toLp 2 (v x, (0 : B)))
    have e2 : ‖toLp 2 (y, k)‖ ^ 2 = ‖y‖ ^ 2 + ‖k‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
    have e3 : ‖toLp 2 (v x, (0 : B))‖ ^ 2 = ‖v x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    rw [e2, e3] at e1
    rw [hZ₀]
    linarith
  have h5 := hc.growth h0 x y k
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 + 2 * Λ)
  have h7 : 0 ≤ |K₀| * ‖x‖ ^ 2 := by positivity
  have e4 : ‖x‖ ^ 2 = w - 1 := by rw [hw']; ring
  nlinarith

end APosteriori.OneStep
