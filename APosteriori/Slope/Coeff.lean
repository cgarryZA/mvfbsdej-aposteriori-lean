/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coefficients of a one-dimensional equation for a slope

A `SlopeCoeff T` consists of a variance rate `Σ(h, q)`, an observable `G(h, q)` and a compensator
`λ(h)`, for `h ∈ [0, T]` and slopes `q ∈ [0, 1]`, with the bounds, the regularity in `q` and `h`
and the three inequalities

`(√Σ − √Σ')(q √Σ − q' √Σ') ≤ 0`, `0 ≤ Σ G_qq − Σ_q G_q`, `G(h, q) − G(h', q) ≤ λ(h) − λ(h')`

(`h' ≤ h`) under which `G − λ` is a submartingale along the diffusion with variance rate `Σ`.

## Main definitions

* `SlopeCoeff` — the data and their properties.

## Main statements

* `abs_taylor_le` — the cubic Taylor remainder of a function with Lipschitz second derivative.
* `SlopeCoeff.continuousOn_G` and companions — continuity in the slope.
-/

namespace APosteriori.Slope

open Set

/-- **The cubic Taylor remainder** on `[0, 1]` of a function whose second derivative is
`L`-Lipschitz. -/
theorem abs_taylor_le {f f' f'' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' x) x)
    (h3 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f'' x - f'' y| ≤ L * |x - y|)
    {p P : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hP : P ∈ Icc (0 : ℝ) 1) :
    |f P - f p - f' p * (P - p) - f'' p / 2 * (P - p) ^ 2| ≤ L * |P - p| ^ 3 := by
  have hsub : uIcc p P ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hp hP
  have hd : ∀ x ∈ uIcc p P, |x - p| ≤ |P - p| := fun x hx => abs_sub_left_of_mem_uIcc hx
  have r1 : ∀ x ∈ uIcc p P, |f' x - f' p - f'' p * (x - p)| ≤ L * |P - p| ^ 2 := by
    intro x hx
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc p P)
      (f := fun x => f' x - f'' p * (x - p)) (f' := fun x => f'' x - f'' p) (C := L * |P - p|)
      (fun y hy => ((h2 y (hsub hy)).sub
        ((((hasDerivAt_id y).sub_const p).const_mul (f'' p)).congr_deriv
          (mul_one _))).hasDerivWithinAt)
      (fun y hy => (h3 y (hsub hy) p hp).trans (mul_le_mul_of_nonneg_left (hd y hy) hL))
      (convex_uIcc p P) left_mem_uIcc hx
    simp only [Real.norm_eq_abs, sub_self, mul_zero, sub_zero] at this
    calc |f' x - f' p - f'' p * (x - p)| = |f' x - f'' p * (x - p) - f' p| := by ring_nf
      _ ≤ L * |P - p| * |x - p| := this
      _ ≤ L * |P - p| * |P - p| := mul_le_mul_of_nonneg_left (hd x hx) (by positivity)
      _ = _ := by ring
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc p P)
    (f := fun x => f x - f' p * (x - p) - f'' p / 2 * (x - p) ^ 2)
    (f' := fun x => f' x - f' p - f'' p * (x - p)) (C := L * |P - p| ^ 2)
    (fun y hy => by
      have a := ((hasDerivAt_id y).sub_const p).const_mul (f' p)
      have b := (((hasDerivAt_id y).sub_const p).pow 2).const_mul (f'' p / 2)
      refine (((h1 y (hsub hy)).sub a).sub b).hasDerivWithinAt.congr_deriv ?_
      simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring)
    r1 (convex_uIcc p P) left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at this
  calc _ = |f P - f' p * (P - p) - f'' p / 2 * (P - p) ^ 2 - f p| := by ring_nf
    _ ≤ _ := this
    _ = _ := by ring

/-- **Slope coefficients on `[0, T]`**: a variance rate `Sg`, an observable `G` with derivatives
`Gq`, `Gqq` in the slope, and a compensator `lam`. -/
structure SlopeCoeff (T : ℝ) where
  /-- The variance rate `Σ(h, q)`. -/
  Sg : ℝ → ℝ → ℝ
  /-- The derivative `Σ_q`. -/
  Sq : ℝ → ℝ → ℝ
  /-- The observable `G(h, q)`. -/
  G : ℝ → ℝ → ℝ
  /-- The derivative `G_q`. -/
  Gq : ℝ → ℝ → ℝ
  /-- The second derivative `G_qq`. -/
  Gqq : ℝ → ℝ → ℝ
  /-- The compensator `λ(h)`. -/
  lam : ℝ → ℝ
  /-- A lower bound of the variance rate. -/
  m : ℝ
  /-- A bound of the derivatives and of the Lipschitz constants. -/
  C : ℝ
  /-- An upper bound of the observable. -/
  zs : ℝ
  m_pos : 0 < m
  C_nonneg : 0 ≤ C
  Sg_mem : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, Sg h q ∈ Icc m 1
  Sg_deriv : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, HasDerivAt (Sg h) (Sq h q) q
  Sq_nonpos : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, Sq h q ≤ 0
  abs_Sq_le : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, |Sq h q| ≤ C
  Sg_lip : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, ∀ q' ∈ Icc (0 : ℝ) 1,
    |Sg h q - Sg h q'| ≤ C * |q - q'|
  Sg_lip_time : ∀ h ∈ Icc 0 T, ∀ h' ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1,
    |Sg h q - Sg h' q| ≤ C * |h - h'|
  Sq_lip : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, ∀ q' ∈ Icc (0 : ℝ) 1,
    |Sq h q - Sq h q'| ≤ C * |q - q'|
  Sq_lip_time : ∀ h ∈ Icc 0 T, ∀ h' ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1,
    |Sq h q - Sq h' q| ≤ C * |h - h'|
  /-- The variance root decreases and its product with the slope increases. -/
  coupling : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, ∀ q' ∈ Icc (0 : ℝ) 1,
    (√(Sg h q) - √(Sg h q')) * (q * √(Sg h q) - q' * √(Sg h q')) ≤ 0
  G_deriv : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, HasDerivAt (G h) (Gq h q) q
  Gq_deriv : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, HasDerivAt (Gq h) (Gqq h q) q
  Gq_nonneg : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, 0 ≤ Gq h q
  Gq_le : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, Gq h q ≤ C
  abs_Gqq_le : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, |Gqq h q| ≤ C
  G_lip : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, ∀ q' ∈ Icc (0 : ℝ) 1,
    |G h q - G h q'| ≤ C * |q - q'|
  G_lip_time : ∀ h ∈ Icc 0 T, ∀ h' ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1,
    |G h q - G h' q| ≤ C * |h - h'|
  Gq_lip : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, ∀ q' ∈ Icc (0 : ℝ) 1,
    |Gq h q - Gq h q'| ≤ C * |q - q'|
  Gq_lip_time : ∀ h ∈ Icc 0 T, ∀ h' ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1,
    |Gq h q - Gq h' q| ≤ C * |h - h'|
  Gqq_lip : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, ∀ q' ∈ Icc (0 : ℝ) 1,
    |Gqq h q - Gqq h q'| ≤ C * |q - q'|
  Gqq_lip_time : ∀ h ∈ Icc 0 T, ∀ h' ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1,
    |Gqq h q - Gqq h' q| ≤ C * |h - h'|
  /-- The second-order term of the drift of the observable is nonnegative. -/
  sign : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, 0 ≤ Sg h q * Gqq h q - Sq h q * Gq h q
  G_mono_time : ∀ h ∈ Icc 0 T, ∀ h' ∈ Icc 0 T, h' ≤ h → ∀ q ∈ Icc (0 : ℝ) 1, G h' q ≤ G h q
  /-- The compensator dominates the time increments of the observable. -/
  time : ∀ h ∈ Icc 0 T, ∀ h' ∈ Icc 0 T, h' ≤ h → ∀ q ∈ Icc (0 : ℝ) 1,
    G h q - G h' q ≤ lam h - lam h'
  lam_le : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, lam h ≤ G h q
  G_le : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, G h q ≤ zs
  lam_nonneg : ∀ h ∈ Icc 0 T, 0 ≤ lam h
  lam_mono : ∀ h ∈ Icc 0 T, ∀ h' ∈ Icc 0 T, h' ≤ h → lam h' ≤ lam h

namespace SlopeCoeff

variable {T : ℝ} (S : SlopeCoeff T) {h : ℝ}

theorem Sg_pos (hh : h ∈ Icc 0 T) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : 0 < S.Sg h q :=
  S.m_pos.trans_le (S.Sg_mem h hh q hq).1

theorem G_nonneg (hh : h ∈ Icc 0 T) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : 0 ≤ S.G h q :=
  (S.lam_nonneg h hh).trans (S.lam_le h hh q hq)

theorem lam_le_zs (hh : h ∈ Icc 0 T) : S.lam h ≤ S.zs :=
  (S.lam_le h hh 0 ⟨le_rfl, zero_le_one⟩).trans (S.G_le h hh 0 ⟨le_rfl, zero_le_one⟩)

theorem continuousOn_of_lip {F : ℝ → ℝ} {C : ℝ}
    (hF : ∀ q ∈ Icc (0 : ℝ) 1, ∀ q' ∈ Icc (0 : ℝ) 1, |F q - F q'| ≤ C * |q - q'|) :
    ContinuousOn F (Icc 0 1) :=
  (LipschitzOnWith.of_dist_le_mul (K := C.toNNReal) fun q hq q' hq' => by
    rw [Real.dist_eq, Real.dist_eq]
    exact (hF q hq q' hq').trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (abs_nonneg _))).continuousOn

theorem continuousOn_Sg (hh : h ∈ Icc 0 T) : ContinuousOn (S.Sg h) (Icc 0 1) :=
  continuousOn_of_lip (S.Sg_lip h hh)

theorem continuousOn_Sq (hh : h ∈ Icc 0 T) : ContinuousOn (S.Sq h) (Icc 0 1) :=
  continuousOn_of_lip (S.Sq_lip h hh)

theorem continuousOn_G (hh : h ∈ Icc 0 T) : ContinuousOn (S.G h) (Icc 0 1) :=
  continuousOn_of_lip (S.G_lip h hh)

theorem continuousOn_Gq (hh : h ∈ Icc 0 T) : ContinuousOn (S.Gq h) (Icc 0 1) :=
  continuousOn_of_lip (S.Gq_lip h hh)

theorem continuousOn_Gqq (hh : h ∈ Icc 0 T) : ContinuousOn (S.Gqq h) (Icc 0 1) :=
  continuousOn_of_lip (S.Gqq_lip h hh)

/-- The cubic Taylor remainder of the observable in the slope. -/
theorem taylor (hh : h ∈ Icc 0 T) {p P : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hP : P ∈ Icc (0 : ℝ) 1) :
    |S.G h P - S.G h p - S.Gq h p * (P - p) - S.Gqq h p / 2 * (P - p) ^ 2| ≤
      S.C * |P - p| ^ 3 :=
  abs_taylor_le S.C_nonneg (S.G_deriv h hh) (S.Gq_deriv h hh) (S.Gqq_lip h hh) hp hP

/-- The quadratic form of the drift: `0 ≤ G_q |Σ_q| + G_qq Σ`. -/
theorem sign_abs (hh : h ∈ Icc 0 T) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    0 ≤ S.Gq h q * |S.Sq h q| + S.Gqq h q * S.Sg h q := by
  rw [abs_of_nonpos (S.Sq_nonpos h hh q hq)]
  linarith [S.sign h hh q hq]

end SlopeCoeff

end APosteriori.Slope
