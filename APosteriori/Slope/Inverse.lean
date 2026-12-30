/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Slope.Scalar

/-!
# The response of the saturated feedback to a slope

For `p > −1/2` the equation `z = p (1 − z − tanh z)` has exactly one real solution `satInv p`. On
`[0, 1]` it increases from `0` to the fixed point `z_*`, and its derivative is
`satF² / satD` at `satInv p`.

## Main definitions

* `satInv` — the solution of `z = p · satF z`.

## Main statements

* `satInv_mono`, `satInv_mem` — monotonicity and the range `[0, z_*]`.
* `hasDerivAt_satInv` — the derivative.
-/

namespace APosteriori.Slope

open Set Filter Topology

/-- Solutions of `z = p · satF z` at slopes `p ≥ −1/4` and `p₀` differ by at most
`2 |satF z₀| |p − p₀|`. -/
theorem abs_sub_le_of_eq_mul_satF {p p₀ z z₀ : ℝ} (hp : -(1 / 4) ≤ p) (hz : z = p * satF z)
    (hz₀ : z₀ = p₀ * satF z₀) : |z - z₀| ≤ 2 * (|satF z₀| * |p - p₀|) := by
  have key : z - z₀ = p * (satF z - satF z₀) + (p - p₀) * satF z₀ := by linear_combination hz - hz₀
  have hb : |(p - p₀) * satF z₀| = |satF z₀| * |p - p₀| := by rw [abs_mul, mul_comm]
  have h1 := le_abs_self ((p - p₀) * satF z₀)
  have h2 := neg_abs_le ((p - p₀) * satF z₀)
  rw [hb] at h1 h2
  rcases le_total z₀ z with h | h
  · have a := strictAnti_satF.antitone h
    have b := satF_sub_le h
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    nlinarith
  · have a := strictAnti_satF.antitone h
    have b := satF_sub_le h
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    nlinarith

/-- For `p > −1/2` the equation `z = p · satF z` has a solution. -/
theorem exists_eq_mul_satF {p : ℝ} (hp : -(1 / 2) < p) : ∃ z, z = p * satF z := by
  have hc : Continuous fun z => z - p * satF z :=
    continuous_id.sub (continuous_const.mul continuous_satF)
  have h1 := Real.tanh_lt_one 2
  have h2 := Real.neg_one_lt_tanh 2
  have h3 := Real.tanh_lt_one 1
  have h4 := tanh_nonneg zero_le_one
  have h5 := tanh_nonneg zero_le_two
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (show (-2 : ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ by
      constructor
      · simp only [satF, Real.tanh_neg]; nlinarith
      · simp only [satF]; nlinarith)
  exact ⟨z, by simp only at hz; linarith⟩

open Classical in
/-- The solution `z` of `z = p · satF z` for `p > −1/2`. -/
noncomputable def satInv (p : ℝ) : ℝ :=
  if h : -(1 / 2) < p then (exists_eq_mul_satF h).choose else 0

theorem satInv_eq {p : ℝ} (hp : -(1 / 2) < p) : satInv p = p * satF (satInv p) := by
  have h : satInv p = (exists_eq_mul_satF hp).choose := dif_pos hp
  rw [h]; exact (exists_eq_mul_satF hp).choose_spec

theorem eq_satInv {p z : ℝ} (hp : -(1 / 4) ≤ p) (hz : z = p * satF z) : z = satInv p := by
  have := abs_sub_le_of_eq_mul_satF hp hz (satInv_eq (show -(1 / 2) < p by linarith))
  simp only [sub_self, abs_zero, mul_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

@[simp] theorem satInv_zero : satInv 0 = 0 := (eq_satInv (by norm_num) (by simp)).symm

@[simp] theorem satInv_one : satInv 1 = zstar :=
  (eq_satInv (by norm_num) (by rw [satF_zstar, one_mul])).symm

theorem satF_satInv_pos {p : ℝ} (hp : 0 ≤ p) : 0 < satF (satInv p) := by
  by_contra h
  have h1 := satInv_eq (show -(1 / 2) < p by linarith)
  have h2 : satInv p ≤ 0 := by rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos hp (not_lt.1 h)
  have := strictAnti_satF.antitone h2
  rw [satF_zero] at this
  linarith

theorem satInv_mono {p p' : ℝ} (hp : 0 ≤ p) (h : p ≤ p') : satInv p ≤ satInv p' := by
  by_contra hcon
  have hlt := not_le.1 hcon
  have h1 := satInv_eq (show -(1 / 2) < p by linarith)
  have h2 := satInv_eq (show -(1 / 2) < p' by linarith)
  have h3 := strictAnti_satF hlt
  have h4 := satF_satInv_pos (hp.trans h)
  nlinarith [mul_le_mul_of_nonneg_left h3.le hp, mul_le_mul_of_nonneg_right h h4.le]

theorem satInv_mem {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : satInv p ∈ Icc 0 zstar :=
  ⟨satInv_zero.symm.le.trans (satInv_mono le_rfl hp.1),
    (satInv_mono hp.1 hp.2).trans satInv_one.le⟩

theorem continuousAt_satInv {p : ℝ} (hp : 0 ≤ p) : ContinuousAt satInv p := by
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun x => 2 * (|satF (satInv p)| * |x - p|)) (𝓝 p) (𝓝 0) := by
    have : Continuous fun x => 2 * (|satF (satInv p)| * |x - p|) := by fun_prop
    simpa using this.tendsto p
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [Ioi_mem_nhds (show -(1 / 4) < p by linarith)] with x hx
  rw [Real.dist_eq]
  have hx' : -(1 / 4) < x := hx
  exact abs_sub_le_of_eq_mul_satF hx'.le (satInv_eq (by linarith)) (satInv_eq (by linarith))

/-- **The derivative of the response** at `p ≥ 0` is `satF² / satD` at `satInv p`. -/
theorem hasDerivAt_satInv {p : ℝ} (hp : 0 ≤ p) :
    HasDerivAt satInv (satF (satInv p) ^ 2 / satD (satInv p)) p := by
  have hF := satF_satInv_pos hp
  have hD := satD_pos (satInv p)
  have h := (hasDerivAt_id (satInv p)).div (hasDerivAt_satF (satInv p)) hF.ne'
  have e : (1 * satF (satInv p) - id (satInv p) * (Real.tanh (satInv p) ^ 2 - 2)) =
      satD (satInv p) := by rw [satD_eq]; simp
  rw [e] at h
  have key := h.of_local_left_inverse (continuousAt_satInv hp) (div_pos hD (by positivity)).ne' ?_
  · rwa [inv_div] at key
  · have hc : ContinuousAt (fun x => satF (satInv x)) p :=
      continuous_satF.continuousAt.comp (continuousAt_satInv hp)
    filter_upwards [Ioi_mem_nhds (show -(1 / 4) < p by linarith), hc.eventually_ne hF.ne']
      with x hx hx0
    have hx' : -(1 / 4) < x := hx
    have := satInv_eq (show -(1 / 2) < x by linarith)
    simp only [Pi.div_apply, id]
    rw [div_eq_iff hx0]; exact this

end APosteriori.Slope
