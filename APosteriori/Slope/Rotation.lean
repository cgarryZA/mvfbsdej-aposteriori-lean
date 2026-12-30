/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Slope.Inverse

/-!
# The saturated system in hyperbolic coordinates

At time to maturity `h` and slope `q` put `J = cosh h + q sinh h` and
`M = (sinh h + q cosh h) / J`. The value of the integrand is `G(h, q) = satInv (M(h, q))` and the
diffusion coefficient in the rotated coordinates is

`A(h, q) = satF G cosh h − G sinh h = satF G / J`,

so that `A cosh h + q A sinh h = satF G` and `A sinh h + q A cosh h = G`. The derivatives of `G` and
`A²` in `q` are explicit smooth functions of `(h, G)`.

## Main definitions

* `slopeM`, `slopeG` — the rotated slope and the value `G(h, q)`.
* `rootZ`, `rootZ'`, `gqZ`, `sqZ`, `gqqZ` — `A` and its `z`-derivative, `G_q`, `(A²)_q`, `G_qq` as
  functions of `(h, z)`, `z = G(h, q)`.

## Main statements

* `rootZ_mul_cosh`, `rootZ_mul_sinh` — the rotation identities.
* `hasDerivAt_slopeG`, `hasDerivAt_rootZ_sq`, `hasDerivAt_gqZ` — the derivatives in the slope.
* `rootZ_coupling`, `slopeG_sign`, `slopeG_time` — the coupling, sign and time inequalities.
-/

namespace APosteriori.Slope

open Set Filter Topology

variable {h q : ℝ}

/-- The denominator `cosh h + q sinh h`. -/
noncomputable def slopeJ (h q : ℝ) : ℝ := Real.cosh h + q * Real.sinh h

/-- The slope `(sinh h + q cosh h) / (cosh h + q sinh h)`. -/
noncomputable def slopeM (h q : ℝ) : ℝ := (Real.sinh h + q * Real.cosh h) / slopeJ h q

/-- The value of the integrand at time to maturity `h` and slope `q`. -/
noncomputable def slopeG (h q : ℝ) : ℝ := satInv (slopeM h q)

theorem one_le_slopeJ (hh : 0 ≤ h) (hq : 0 ≤ q) : 1 ≤ slopeJ h q := by
  have := Real.one_le_cosh h
  have := mul_nonneg hq (Real.sinh_nonneg_iff.2 hh)
  unfold slopeJ; linarith

theorem slopeJ_le (hh : 0 ≤ h) (hq : q ≤ 1) : slopeJ h q ≤ Real.exp h := by
  rw [← Real.cosh_add_sinh]
  have := mul_le_mul_of_nonneg_right hq (Real.sinh_nonneg_iff.2 hh)
  unfold slopeJ; linarith

theorem slopeM_mem (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) : slopeM h q ∈ Icc (0 : ℝ) 1 := by
  have hJ := one_le_slopeJ hh hq.1
  have hs := Real.sinh_nonneg_iff.2 hh
  have hc := Real.cosh_pos h
  constructor
  · exact div_nonneg (add_nonneg hs (mul_nonneg hq.1 hc.le)) (by linarith)
  · rw [slopeM, div_le_one (by linarith), slopeJ]
    nlinarith [Real.sinh_lt_cosh h, hq.2]

theorem slopeG_mem (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) : slopeG h q ∈ Icc 0 zstar :=
  satInv_mem (slopeM_mem hh hq)

theorem slopeG_eq (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) :
    slopeG h q = slopeM h q * satF (slopeG h q) :=
  satInv_eq (by linarith [(slopeM_mem hh hq).1])

/-- The compensator `λ(h) = G(h, 0)` is `satInv (tanh h)`. -/
theorem slopeG_zero_right (h : ℝ) : slopeG h 0 = satInv (Real.tanh h) := by
  simp [slopeG, slopeM, slopeJ, Real.tanh_eq_sinh_div_cosh]

/-- The integrand vanishes at `h = 0`, `q = 0`. -/
theorem slopeG_zero_zero : slopeG 0 0 = 0 := by simp [slopeG_zero_right]

/-! ### The diffusion coefficient as a function of `(h, z)` -/

/-- The rotated diffusion coefficient `satF z cosh h − z sinh h`. -/
noncomputable def rootZ (h z : ℝ) : ℝ := satF z * Real.cosh h - z * Real.sinh h

/-- The derivative of `rootZ` in `z`. -/
noncomputable def rootZ' (h z : ℝ) : ℝ := (Real.tanh z ^ 2 - 2) * Real.cosh h - Real.sinh h

theorem hasDerivAt_rootZ (h z : ℝ) : HasDerivAt (rootZ h) (rootZ' h z) z := by
  have := ((hasDerivAt_satF z).mul_const (Real.cosh h)).sub
    ((hasDerivAt_id z).mul_const (Real.sinh h))
  rwa [one_mul] at this

theorem slopeJ_mul_slopeG (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) :
    slopeJ h q * slopeG h q = (Real.sinh h + q * Real.cosh h) * satF (slopeG h q) := by
  have hJ := one_le_slopeJ hh hq.1
  have e := slopeG_eq hh hq
  rw [slopeM, div_mul_eq_mul_div, eq_div_iff (by linarith)] at e
  linarith

/-- `A = satF G / J`. -/
theorem rootZ_slopeG (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) :
    rootZ h (slopeG h q) = satF (slopeG h q) / slopeJ h q := by
  have hJ := one_le_slopeJ hh hq.1
  rw [eq_div_iff (by linarith)]
  have e := slopeJ_mul_slopeG hh hq
  have c := Real.cosh_sq_sub_sinh_sq h
  unfold rootZ
  unfold slopeJ at *
  linear_combination (-Real.sinh h) * e + satF (slopeG h q) * c

/-- `q A = G cosh h − satF G sinh h`. -/
theorem mul_rootZ (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) :
    q * rootZ h (slopeG h q) =
      slopeG h q * Real.cosh h - satF (slopeG h q) * Real.sinh h := by
  have e := slopeJ_mul_slopeG hh hq
  unfold rootZ
  unfold slopeJ at e
  linear_combination -e

/-- **The first rotation identity** `A cosh h + q A sinh h = satF G`. -/
theorem rootZ_mul_cosh (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) :
    rootZ h (slopeG h q) * Real.cosh h + q * rootZ h (slopeG h q) * Real.sinh h =
      satF (slopeG h q) := by
  rw [mul_rootZ hh hq, rootZ]
  linear_combination satF (slopeG h q) * Real.cosh_sq_sub_sinh_sq h

/-- **The second rotation identity** `A sinh h + q A cosh h = G`. -/
theorem rootZ_mul_sinh (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) :
    rootZ h (slopeG h q) * Real.sinh h + q * rootZ h (slopeG h q) * Real.cosh h =
      slopeG h q := by
  rw [mul_rootZ hh hq, rootZ]
  linear_combination slopeG h q * Real.cosh_sq_sub_sinh_sq h

/-- `z_* e^{−h} ≤ A ≤ 1`. -/
theorem rootZ_mem (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) :
    rootZ h (slopeG h q) ∈ Icc (zstar * Real.exp (-h)) 1 := by
  have hJ := one_le_slopeJ hh hq.1
  have hF := satF_mem (slopeG_mem hh hq)
  rw [rootZ_slopeG hh hq]
  constructor
  · rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div₀ (zstar_pos.le.trans hF.1) hF.1 (by linarith) (slopeJ_le hh hq.2)
  · rw [div_le_one (by linarith)]; exact hF.2.trans hJ

theorem rootZ_pos (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) : 0 < rootZ h (slopeG h q) :=
  (mul_pos zstar_pos (Real.exp_pos _)).trans_le (rootZ_mem hh hq).1

theorem rootZ'_nonpos (hh : 0 ≤ h) (z : ℝ) : rootZ' h z ≤ 0 := by
  have := tanh_sq_lt_one z
  have := Real.cosh_pos h
  have := Real.sinh_nonneg_iff.2 hh
  unfold rootZ'; nlinarith

/-! ### Derivatives in the slope -/

/-- `G_q = A² / satD G` as a function of `(h, z)`. -/
noncomputable def gqZ (h z : ℝ) : ℝ := rootZ h z ^ 2 / satD z

/-- `(A²)_q` as a function of `(h, z)`. -/
noncomputable def sqZ (h z : ℝ) : ℝ := 2 * rootZ h z * rootZ' h z * gqZ h z

/-- `G_qq` as a function of `(h, z)`. -/
noncomputable def gqqZ (h z : ℝ) : ℝ :=
  (2 * rootZ h z * rootZ' h z * satD z -
    rootZ h z ^ 2 * (-2 * z * Real.tanh z * (1 - Real.tanh z ^ 2))) / satD z ^ 2 * gqZ h z

theorem gqZ_nonneg (h z : ℝ) : 0 ≤ gqZ h z := div_nonneg (sq_nonneg _) (satD_pos z).le

theorem hasDerivAt_slopeM (hh : 0 ≤ h) (hq : 0 ≤ q) :
    HasDerivAt (slopeM h) (1 / slopeJ h q ^ 2) q := by
  have hJ := one_le_slopeJ hh hq
  have a := ((hasDerivAt_id q).mul_const (Real.cosh h)).const_add (Real.sinh h)
  have b := ((hasDerivAt_id q).mul_const (Real.sinh h)).const_add (Real.cosh h)
  refine (a.div b (by simp only [id]; unfold slopeJ at hJ; linarith)).congr_deriv ?_
  unfold slopeJ
  simp only [id]
  congr 1
  linear_combination Real.cosh_sq_sub_sinh_sq h

/-- **The derivative of `G` in the slope** is `A² / satD G`. -/
theorem hasDerivAt_slopeG (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (slopeG h) (gqZ h (slopeG h q)) q := by
  refine ((hasDerivAt_satInv (slopeM_mem hh hq).1).comp q
    (hasDerivAt_slopeM hh hq.1)).congr_deriv ?_
  rw [gqZ, rootZ_slopeG hh hq]
  change satF (slopeG h q) ^ 2 / satD (slopeG h q) * _ = _
  have := (satD_pos (slopeG h q)).ne'
  have : slopeJ h q ≠ 0 := by linarith [one_le_slopeJ hh hq.1]
  field_simp

/-- The derivative of `A²` in the slope. -/
theorem hasDerivAt_rootZ_sq (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q => rootZ h (slopeG h q) ^ 2) (sqZ h (slopeG h q)) q := by
  refine (((hasDerivAt_rootZ h _).comp q (hasDerivAt_slopeG hh hq)).pow 2).congr_deriv ?_
  simp only [sqZ, Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- The second derivative of `G` in the slope. -/
theorem hasDerivAt_gqZ (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q => gqZ h (slopeG h q)) (gqqZ h (slopeG h q)) q := by
  have a := ((hasDerivAt_rootZ h (slopeG h q)).pow 2).div (hasDerivAt_satD (slopeG h q))
    (satD_pos _).ne'
  refine (HasDerivAt.comp q a (hasDerivAt_slopeG hh hq)).congr_deriv ?_
  simp only [gqqZ, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]

theorem sqZ_nonpos (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) : sqZ h (slopeG h q) ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by linarith [rootZ_pos hh hq]) (rootZ'_nonpos hh _))
    (gqZ_nonneg _ _)

theorem slopeG_mono (hh : 0 ≤ h) {q' : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hq' : q' ∈ Icc (0 : ℝ) 1)
    (hqq : q ≤ q') : slopeG h q ≤ slopeG h q' :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun x hx => (hasDerivAt_slopeG hh hx).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_slopeG hh
      (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hasDerivAt_slopeG hh (interior_subset hx)).deriv]; exact gqZ_nonneg _ _) hq hq' hqq

/-- **The coupling inequality**: `A` decreases and `q A` increases in the slope. -/
theorem rootZ_coupling (hh : 0 ≤ h) {q' : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hq' : q' ∈ Icc (0 : ℝ) 1) :
    (rootZ h (slopeG h q) - rootZ h (slopeG h q')) *
      (q * rootZ h (slopeG h q) - q' * rootZ h (slopeG h q')) ≤ 0 := by
  wlog hqq : q ≤ q' generalizing q q'
  · have := this hq' hq (le_of_not_ge hqq)
    linarith
  have hG := slopeG_mono hh hq hq' hqq
  have hF := strictAnti_satF.antitone hG
  have hc := (Real.cosh_pos h).le
  have hs := Real.sinh_nonneg_iff.2 hh
  rw [mul_rootZ hh hq, mul_rootZ hh hq', rootZ, rootZ]
  refine mul_nonpos_of_nonneg_of_nonpos ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_right hF hc, mul_le_mul_of_nonneg_right hG hs]
  · nlinarith [mul_le_mul_of_nonneg_right hF hs, mul_le_mul_of_nonneg_right hG hc]

/-- **The sign inequality** `0 ≤ Σ G_qq − Σ_q G_q` for `Σ = A²`: the quotient `G_q / Σ = 1 / satD G`
is nondecreasing in the slope. -/
theorem slopeG_sign (h : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ rootZ h z ^ 2 * gqqZ h z - sqZ h z * gqZ h z := by
  have hD := satD_pos z
  have e : rootZ h z ^ 2 * gqqZ h z - sqZ h z * gqZ h z =
      rootZ h z ^ 4 * (2 * z * Real.tanh z * (1 - Real.tanh z ^ 2)) / satD z ^ 2 * gqZ h z := by
    unfold gqqZ sqZ
    simp only [gqZ]
    field_simp
    ring
  rw [e]
  have h1 := tanh_nonneg hz
  have h2 := (sub_pos.2 (tanh_sq_lt_one z)).le
  have h3 := gqZ_nonneg h z
  positivity

/-! ### The time derivative -/

/-- `G_h = (satF z − z) / (1 + z (1 + tanh z))` at `z = G`. -/
noncomputable def ghZ (z : ℝ) : ℝ := (satF z - z) / (1 + z * (1 + Real.tanh z))

theorem hasDerivAt_slopeM_time (hh : 0 ≤ h) (hq : 0 ≤ q) :
    HasDerivAt (fun h => slopeM h q) (1 - slopeM h q ^ 2) h := by
  have hJ := one_le_slopeJ hh hq
  have a := (Real.hasDerivAt_sinh h).add ((Real.hasDerivAt_cosh h).const_mul q)
  have b := (Real.hasDerivAt_cosh h).add ((Real.hasDerivAt_sinh h).const_mul q)
  have hne : Real.cosh h + q * Real.sinh h ≠ 0 := by unfold slopeJ at hJ; linarith
  refine (a.div b hne).congr_deriv ?_
  simp only [slopeM, slopeJ, Pi.add_apply]
  field_simp

/-- **The derivative of `G` in the time to maturity.** -/
theorem hasDerivAt_slopeG_time (hh : 0 ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun h => slopeG h q) (ghZ (slopeG h q)) h := by
  refine (HasDerivAt.comp h (hasDerivAt_satInv (slopeM_mem hh hq).1)
    (hasDerivAt_slopeM_time hh hq.1)).congr_deriv ?_
  have e := slopeG_eq hh hq
  change satF (slopeG h q) ^ 2 / satD (slopeG h q) * _ = _
  generalize slopeG h q = z at *
  have h1 := one_add_mul_pos z
  have h2 := sub_pos.2 (Real.tanh_lt_one z)
  have key : satF z ^ 2 * (1 - slopeM h q ^ 2) = (1 - Real.tanh z) * (satF z - z) := by
    have : satF z + z = 1 - Real.tanh z := by unfold satF; ring
    rw [← this]
    linear_combination (z + slopeM h q * satF z) * e
  rw [div_mul_eq_mul_div, key, satD, ghZ, mul_div_mul_left _ _ h2.ne']

/-- `ghZ` is nonincreasing on `[0, z_*]`, with values in `[0, 1]`. -/
theorem ghZ_antitone {a b : ℝ} (ha : a ∈ Icc 0 zstar) (hb : b ∈ Icc 0 zstar) (hab : a ≤ b) :
    ghZ b ≤ ghZ a := by
  have h1 := strictAnti_satF.antitone hab
  have h2 := (satF_mem hb).1
  have h3 := (tanh_sub_mem hab).1
  have h4 := tanh_nonneg ha.1
  refine div_le_div₀ ?_ ?_ (one_add_mul_pos a) ?_
  · linarith [(satF_mem ha).1, ha.2]
  · linarith
  · nlinarith [ha.1, mul_le_mul hab (show 1 + Real.tanh a ≤ 1 + Real.tanh b by linarith)
      (by linarith) (ha.1.trans hab)]

theorem ghZ_mem {z : ℝ} (hz : z ∈ Icc 0 zstar) : ghZ z ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (by linarith [(satF_mem hz).1, hz.2]) (one_add_mul_pos z).le, ?_⟩
  have := ghZ_antitone ⟨le_rfl, zstar_pos.le⟩ hz hz.1
  exact this.trans (by simp [ghZ])

theorem slopeG_mono_time {h' : ℝ} (hh' : 0 ≤ h') (hhh : h' ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) :
    slopeG h' q ≤ slopeG h q :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx => (hasDerivAt_slopeG_time hx hq).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_slopeG_time
      (interior_subset hx) hq).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx' : (0 : ℝ) ≤ x := interior_subset hx
      rw [(hasDerivAt_slopeG_time hx' hq).deriv]
      exact (ghZ_mem (slopeG_mem hx' hq)).1) hh' (hh'.trans hhh) hhh

/-- **The time inequality**: the increments of `G(·, q)` are at most those of `λ = G(·, 0)`. -/
theorem slopeG_time {h' : ℝ} (hh' : 0 ≤ h') (hhh : h' ≤ h) (hq : q ∈ Icc (0 : ℝ) 1) :
    slopeG h q - slopeG h' q ≤ slopeG h 0 - slopeG h' 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x => slopeG x q - slopeG x 0)
      (ghZ (slopeG x q) - ghZ (slopeG x 0)) x := fun x hx =>
    (hasDerivAt_slopeG_time hx hq).sub (hasDerivAt_slopeG_time hx h0)
  have := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx' : (0 : ℝ) ≤ x := interior_subset hx
      rw [(hd x hx').deriv]
      exact sub_nonpos.2 (ghZ_antitone (slopeG_mem hx' h0) (slopeG_mem hx' hq)
        (slopeG_mono hx' h0 hq hq.1))) hh' (hh'.trans hhh) hhh
  simp only at this
  linarith

end APosteriori.Slope
