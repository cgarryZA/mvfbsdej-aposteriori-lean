/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Slope.Coeff
import APosteriori.Slope.Rotation

/-!
# Slope coefficients of the saturated system

The functions `Σ = A²`, `G` and `λ = G(·, 0)` of the saturated system satisfy the conditions of
`SlopeCoeff` on every `[0, T]`, with the lower bound `(z_* e^{−T})²` of the variance rate and the
upper bound `z_*` of the observable. The derivatives in the slope are smooth functions of `(h, G)`
on the compact set `[0, T] × [0, z_*]`, which bounds them and their Lipschitz constants.

## Main definitions

* `satSlope` — the slope coefficients.

## Main statements

* `sqrt_satSlope_Sg` — `√Σ = A`.
* `satSlope_rotation_cosh`, `satSlope_rotation_sinh` — the rotation identities.
* `satSlope_zs_spec` — the upper bound solves `2z + tanh z = 1`.
-/

namespace APosteriori.Slope

open Set

theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [this]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

section Smooth

variable {n : WithTop ℕ∞}

theorem contDiff_satD : ContDiff ℝ n satD :=
  (contDiff_const.sub contDiff_tanh).mul
    (contDiff_const.add (contDiff_id.mul (contDiff_const.add contDiff_tanh)))

theorem contDiff_rootZ : ContDiff ℝ n fun p : ℝ × ℝ => rootZ p.1 p.2 :=
  (((contDiff_const.sub contDiff_snd).sub (contDiff_tanh.comp contDiff_snd)).mul
    (Real.contDiff_cosh.comp contDiff_fst)).sub
    (contDiff_snd.mul (Real.contDiff_sinh.comp contDiff_fst))

theorem contDiff_rootZ' : ContDiff ℝ n fun p : ℝ × ℝ => rootZ' p.1 p.2 :=
  ((((contDiff_tanh.comp contDiff_snd).pow 2).sub contDiff_const).mul
    (Real.contDiff_cosh.comp contDiff_fst)).sub (Real.contDiff_sinh.comp contDiff_fst)

theorem contDiff_gqZ : ContDiff ℝ n fun p : ℝ × ℝ => gqZ p.1 p.2 :=
  (contDiff_rootZ.pow 2).div (contDiff_satD.comp contDiff_snd) fun p => (satD_pos p.2).ne'

theorem contDiff_sqZ : ContDiff ℝ n fun p : ℝ × ℝ => sqZ p.1 p.2 :=
  ((contDiff_const.mul contDiff_rootZ).mul contDiff_rootZ').mul contDiff_gqZ

theorem contDiff_gqqZ : ContDiff ℝ n fun p : ℝ × ℝ => gqqZ p.1 p.2 := by
  have hD : ContDiff ℝ n fun p : ℝ × ℝ => satD p.2 := contDiff_satD.comp contDiff_snd
  have ht : ContDiff ℝ n fun p : ℝ × ℝ => Real.tanh p.2 := contDiff_tanh.comp contDiff_snd
  exact ((((((contDiff_const.mul contDiff_rootZ).mul contDiff_rootZ').mul hD).sub
    ((contDiff_rootZ.pow 2).mul (((contDiff_const.mul contDiff_snd).mul ht).mul
      (contDiff_const.sub (ht.pow 2))))).div (hD.pow 2)
        fun p => (pow_pos (satD_pos p.2) 2).ne')).mul contDiff_gqZ

end Smooth

/-- A `C¹` function of `(h, z)` is bounded and Lipschitz on `[0, T] × [0, z_*]`. -/
theorem exists_bound_lip {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 fun p : ℝ × ℝ => F p.1 p.2) (T : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ h ∈ Icc 0 T, ∀ z ∈ Icc 0 zstar, |F h z| ≤ K ∧
      ∀ h' ∈ Icc 0 T, ∀ z' ∈ Icc 0 zstar, |F h z - F h' z'| ≤ K * max |h - h'| |z - z'| := by
  have hc : IsCompact (Icc 0 T ×ˢ Icc 0 zstar) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨L, hL⟩ :=
    hF.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  refine ⟨max B L, le_max_of_le_right L.coe_nonneg, fun h hh z hz =>
    ⟨(hB (h, z) ⟨hh, hz⟩).trans (le_max_left _ _), fun h' hh' z' hz' => ?_⟩⟩
  have := hL.dist_le_mul (h, z) ⟨hh, hz⟩ (h', z') ⟨hh', hz'⟩
  rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    ((abs_nonneg _).trans (le_max_left _ _)))

/-- `F(h, G(h, q))` is bounded by `C` and `C`-Lipschitz in `q` and in `h`. -/
structure SlopeBound (T : ℝ) (F : ℝ → ℝ → ℝ) (C : ℝ) : Prop where
  bound : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, |F h (slopeG h q)| ≤ C
  lip : ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1, ∀ q' ∈ Icc (0 : ℝ) 1,
    |F h (slopeG h q) - F h (slopeG h q')| ≤ C * |q - q'|
  lip_time : ∀ h ∈ Icc 0 T, ∀ h' ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1,
    |F h (slopeG h q) - F h' (slopeG h' q)| ≤ C * |h - h'|

theorem SlopeBound.mono {T : ℝ} {F : ℝ → ℝ → ℝ} {C C' : ℝ} (H : SlopeBound T F C) (h : C ≤ C') :
    SlopeBound T F C' where
  bound a ha q hq := (H.bound a ha q hq).trans h
  lip a ha q hq q' hq' := (H.lip a ha q hq q' hq').trans
    (mul_le_mul_of_nonneg_right h (abs_nonneg _))
  lip_time a ha b hb q hq := (H.lip_time a ha b hb q hq).trans
    (mul_le_mul_of_nonneg_right h (abs_nonneg _))

/-- `G` is `1`-Lipschitz in the time to maturity. -/
theorem abs_slopeG_sub_time_le {h h' q : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h') (hq : q ∈ Icc (0 : ℝ) 1) :
    |slopeG h q - slopeG h' q| ≤ |h - h'| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ici (0 : ℝ)) (C := 1)
    (fun x hx => (hasDerivAt_slopeG_time hx hq).hasDerivWithinAt)
    (fun x hx => by
      have := ghZ_mem (slopeG_mem hx hq)
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2) (convex_Ici 0) hh' hh
  rwa [one_mul] at this

theorem exists_abs_slopeG_sub_le (T : ℝ) : ∃ K, 0 ≤ K ∧ ∀ h ∈ Icc 0 T, ∀ q ∈ Icc (0 : ℝ) 1,
    ∀ q' ∈ Icc (0 : ℝ) 1, |slopeG h q - slopeG h q'| ≤ K * |q - q'| := by
  obtain ⟨K, hK, H⟩ := exists_bound_lip contDiff_gqZ T
  refine ⟨K, hK, fun h hh q hq q' hq' => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (0 : ℝ) 1)
    (fun x hx => (hasDerivAt_slopeG hh.1 hx).hasDerivWithinAt)
    (fun x hx => (H h hh _ (slopeG_mem hh.1 hx)).1) (convex_Icc 0 1) hq' hq

theorem exists_slopeBound {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 fun p : ℝ × ℝ => F p.1 p.2) (T : ℝ) :
    ∃ C, SlopeBound T F C := by
  obtain ⟨K, hK, H⟩ := exists_bound_lip hF T
  obtain ⟨L, hL, HL⟩ := exists_abs_slopeG_sub_le T
  have h1 : K ≤ K * (L + 1) := by nlinarith
  refine ⟨K * (L + 1), fun h hh q hq => ((H h hh _ (slopeG_mem hh.1 hq)).1).trans h1,
    fun h hh q hq q' hq' => ?_, fun h hh h' hh' q hq => ?_⟩
  · refine ((H h hh _ (slopeG_mem hh.1 hq)).2 h hh _ (slopeG_mem hh.1 hq')).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((HL h hh q hq q' hq').trans ?_) hK
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · refine ((H h hh _ (slopeG_mem hh.1 hq)).2 h' hh' _ (slopeG_mem hh'.1 hq)).trans ?_
    rw [max_eq_left (abs_slopeG_sub_time_le hh.1 hh'.1 hq)]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- One constant bounds `Σ`, `Σ_q`, `G`, `G_q`, `G_qq` and their Lipschitz constants. -/
theorem exists_slopeConst (T : ℝ) : ∃ C, 0 ≤ C ∧ SlopeBound T (fun h z => rootZ h z ^ 2) C ∧
    SlopeBound T sqZ C ∧ SlopeBound T (fun _ z => z) C ∧ SlopeBound T gqZ C ∧
      SlopeBound T gqqZ C := by
  obtain ⟨a, ha⟩ := exists_slopeBound (F := fun h z => rootZ h z ^ 2) (contDiff_rootZ.pow 2) T
  obtain ⟨b, hb⟩ := exists_slopeBound contDiff_sqZ T
  obtain ⟨c, hc⟩ := exists_slopeBound (F := fun _ z => z) contDiff_snd T
  obtain ⟨d, hd⟩ := exists_slopeBound contDiff_gqZ T
  obtain ⟨e, he⟩ := exists_slopeBound contDiff_gqqZ T
  have l := fun x : ℝ => le_abs_self x
  have p := fun x : ℝ => abs_nonneg x
  refine ⟨|a| + |b| + |c| + |d| + |e|, by positivity, ha.mono ?_, hb.mono ?_, hc.mono ?_,
    hd.mono ?_, he.mono ?_⟩ <;>
  linarith [l a, l b, l c, l d, l e, p a, p b, p c, p d, p e]

/-- **The slope coefficients of the saturated system**: `Σ = A²`, `G`, and `λ = G(·, 0)`. -/
noncomputable def satSlope (T : ℝ) : SlopeCoeff T where
  Sg h q := rootZ h (slopeG h q) ^ 2
  Sq h q := sqZ h (slopeG h q)
  G := slopeG
  Gq h q := gqZ h (slopeG h q)
  Gqq h q := gqqZ h (slopeG h q)
  lam h := slopeG h 0
  m := (zstar * Real.exp (-T)) ^ 2
  C := (exists_slopeConst T).choose
  zs := zstar
  m_pos := pow_pos (mul_pos zstar_pos (Real.exp_pos _)) 2
  C_nonneg := (exists_slopeConst T).choose_spec.1
  Sg_mem h hh q hq := by
    have hA := rootZ_mem hh.1 hq
    have h0 := (rootZ_pos hh.1 hq).le
    refine ⟨pow_le_pow_left₀ (mul_pos zstar_pos (Real.exp_pos _)).le (le_trans ?_ hA.1) 2,
      pow_le_one₀ h0 hA.2⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hh.2)) zstar_pos.le
  Sg_deriv h hh q hq := hasDerivAt_rootZ_sq hh.1 hq
  Sq_nonpos h hh q hq := sqZ_nonpos hh.1 hq
  abs_Sq_le := (exists_slopeConst T).choose_spec.2.2.1.bound
  Sg_lip := (exists_slopeConst T).choose_spec.2.1.lip
  Sg_lip_time := (exists_slopeConst T).choose_spec.2.1.lip_time
  Sq_lip := (exists_slopeConst T).choose_spec.2.2.1.lip
  Sq_lip_time := (exists_slopeConst T).choose_spec.2.2.1.lip_time
  coupling h hh q hq q' hq' := by
    rw [Real.sqrt_sq (rootZ_pos hh.1 hq).le, Real.sqrt_sq (rootZ_pos hh.1 hq').le]
    exact rootZ_coupling hh.1 hq hq'
  G_deriv h hh q hq := hasDerivAt_slopeG hh.1 hq
  Gq_deriv h hh q hq := hasDerivAt_gqZ hh.1 hq
  Gq_nonneg _ _ _ _ := gqZ_nonneg _ _
  Gq_le h hh q hq := (le_abs_self _).trans
    ((exists_slopeConst T).choose_spec.2.2.2.2.1.bound h hh q hq)
  abs_Gqq_le := (exists_slopeConst T).choose_spec.2.2.2.2.2.bound
  G_lip := (exists_slopeConst T).choose_spec.2.2.2.1.lip
  G_lip_time := (exists_slopeConst T).choose_spec.2.2.2.1.lip_time
  Gq_lip := (exists_slopeConst T).choose_spec.2.2.2.2.1.lip
  Gq_lip_time := (exists_slopeConst T).choose_spec.2.2.2.2.1.lip_time
  Gqq_lip := (exists_slopeConst T).choose_spec.2.2.2.2.2.lip
  Gqq_lip_time := (exists_slopeConst T).choose_spec.2.2.2.2.2.lip_time
  sign h hh q hq := slopeG_sign h (slopeG_mem hh.1 hq).1
  G_mono_time _ _ _ hh' hhh _ hq := slopeG_mono_time hh'.1 hhh hq
  time _ _ _ hh' hhh _ hq := slopeG_time hh'.1 hhh hq
  lam_le _ hh _ hq := slopeG_mono hh.1 ⟨le_rfl, zero_le_one⟩ hq hq.1
  G_le _ hh _ hq := (slopeG_mem hh.1 hq).2
  lam_nonneg _ hh := (slopeG_mem hh.1 ⟨le_rfl, zero_le_one⟩).1
  lam_mono _ _ _ hh' hhh := slopeG_mono_time hh'.1 hhh ⟨le_rfl, zero_le_one⟩

variable {T h q : ℝ}

/-- The root of the variance rate is the rotated diffusion coefficient. -/
theorem sqrt_satSlope_Sg (hh : h ∈ Icc 0 T) (hq : q ∈ Icc (0 : ℝ) 1) :
    √((satSlope T).Sg h q) = rootZ h (slopeG h q) :=
  Real.sqrt_sq (rootZ_pos hh.1 hq).le

/-- `A cosh h + q A sinh h = 1 − G − tanh G` for `A = √Σ`. -/
theorem satSlope_rotation_cosh (hh : h ∈ Icc 0 T) (hq : q ∈ Icc (0 : ℝ) 1) :
    √((satSlope T).Sg h q) * Real.cosh h + q * √((satSlope T).Sg h q) * Real.sinh h =
      1 - (satSlope T).G h q - Real.tanh ((satSlope T).G h q) := by
  rw [sqrt_satSlope_Sg hh hq]
  exact rootZ_mul_cosh hh.1 hq

/-- `A sinh h + q A cosh h = G` for `A = √Σ`. -/
theorem satSlope_rotation_sinh (hh : h ∈ Icc 0 T) (hq : q ∈ Icc (0 : ℝ) 1) :
    √((satSlope T).Sg h q) * Real.sinh h + q * √((satSlope T).Sg h q) * Real.cosh h =
      (satSlope T).G h q := by
  rw [sqrt_satSlope_Sg hh hq]
  exact rootZ_mul_sinh hh.1 hq

theorem satSlope_zs_spec : 2 * (satSlope T).zs + Real.tanh (satSlope T).zs = 1 := zstar_spec

theorem satSlope_lam_zero : (satSlope T).lam 0 = 0 := slopeG_zero_zero

end APosteriori.Slope
