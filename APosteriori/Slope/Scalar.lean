/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NonlinearMean

/-!
# The saturated feedback on the line and its fixed point

`satF z = 1 − z − tanh z` is strictly decreasing with derivative `tanh² z − 2`, and
`satD z = (1 − tanh z)(1 + z (1 + tanh z)) = satF z − z satF' z` is positive on the whole line. The
equation `2z + tanh z = 1`, that is `satF z = z`, has exactly one real solution `z_*`, and
`0.325 < z_* < 0.3375`, so that `2 z_*² < 0.228`.

## Main definitions

* `satF`, `satD` — the feedback and `satF − z · satF'`.
* `zstar` — the fixed point of `satF`.

## Main statements

* `satD_pos` — `satD` is positive.
* `existsUnique_zstar`, `two_mul_zstar_sq_lt` — the fixed point and `2 z_*² < 0.228`.
-/

namespace APosteriori.Slope

open Set

/-- `tanh' = 1 − tanh²`. -/
theorem hasDerivAt_tanh' (z : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh z ^ 2) z := by
  convert hasDerivAt_tanh z using 1
  have hc := (Real.cosh_pos z).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith [Real.cosh_sq_sub_sinh_sq z]

theorem tanh_sq_lt_one (z : ℝ) : Real.tanh z ^ 2 < 1 :=
  (sq_lt_one_iff_abs_lt_one _).2 (Real.abs_tanh_lt_one z)

theorem tanh_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ Real.tanh z := by
  simpa using strictMono_tanh.monotone hz

/-- The increments of `tanh` lie between `0` and those of the identity. -/
theorem tanh_sub_mem {a b : ℝ} (h : a ≤ b) :
    0 ≤ Real.tanh b - Real.tanh a ∧ Real.tanh b - Real.tanh a ≤ b - a := by
  refine ⟨sub_nonneg.2 (strictMono_tanh.monotone h), ?_⟩
  have := lipschitzWith_tanh.dist_le_mul b a
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.2 h)] at this
  exact (le_abs_self _).trans this

/-- The saturated feedback `z ↦ 1 − z − tanh z`. -/
noncomputable def satF (z : ℝ) : ℝ := 1 - z - Real.tanh z

/-- `satD z = satF z − z satF' z`, in factored form. -/
noncomputable def satD (z : ℝ) : ℝ := (1 - Real.tanh z) * (1 + z * (1 + Real.tanh z))

@[simp] theorem satF_zero : satF 0 = 1 := by simp [satF]

theorem hasDerivAt_satF (z : ℝ) : HasDerivAt satF (Real.tanh z ^ 2 - 2) z := by
  have h := ((hasDerivAt_id z).const_sub 1).sub (hasDerivAt_tanh' z)
  have e : -1 - (1 - Real.tanh z ^ 2) = Real.tanh z ^ 2 - 2 := by ring
  rw [e] at h
  exact h

theorem satD_eq (z : ℝ) : satD z = satF z - z * (Real.tanh z ^ 2 - 2) := by
  unfold satD satF; ring

theorem hasDerivAt_satD (z : ℝ) :
    HasDerivAt satD (-2 * z * Real.tanh z * (1 - Real.tanh z ^ 2)) z := by
  have h := (hasDerivAt_satF z).sub
    ((hasDerivAt_id z).mul (((hasDerivAt_tanh' z).pow 2).sub_const 2))
  have e : satD = satF - (id * fun y => Real.tanh y ^ 2 - 2) := funext fun y => satD_eq y
  rw [e]
  refine h.congr_deriv ?_
  simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
  ring

/-- `1 + z (1 + tanh z)` is positive on the whole line. -/
theorem one_add_mul_pos (z : ℝ) : 0 < 1 + z * (1 + Real.tanh z) := by
  have hc := Real.cosh_pos z
  have h1 : 1 + z * (1 + Real.tanh z) = (Real.cosh z + z * Real.exp z) / Real.cosh z := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]
    field_simp
  rw [h1]
  refine div_pos ?_ hc
  have h2 : Real.exp (-z) = Real.exp (-(2 * z)) * Real.exp z := by
    rw [← Real.exp_add]; ring_nf
  have h3 := Real.add_one_le_exp (-(2 * z))
  rw [Real.cosh_eq, h2]
  nlinarith [Real.exp_pos z]

theorem satD_pos (z : ℝ) : 0 < satD z :=
  mul_pos (sub_pos.2 (Real.tanh_lt_one z)) (one_add_mul_pos z)

theorem strictAnti_satF : StrictAnti satF := fun a b h => by
  have := (tanh_sub_mem h.le).1
  unfold satF; linarith

/-- The increments of `satF` are at most twice those of the identity. -/
theorem satF_sub_le {a b : ℝ} (h : a ≤ b) : satF a - satF b ≤ 2 * (b - a) := by
  have := (tanh_sub_mem h).2
  unfold satF; linarith

theorem continuous_satF : Continuous satF :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_satF z).continuousAt

/-! ### The fixed point -/

/-- `2z + tanh z = 1` has exactly one real solution. -/
theorem existsUnique_zstar : ∃! z : ℝ, 2 * z + Real.tanh z = 1 := by
  have hm : StrictMono fun z : ℝ => 2 * z + Real.tanh z := fun a b h => by
    have := (tanh_sub_mem h.le).1
    simp only; linarith
  have hc : Continuous fun z : ℝ => 2 * z + Real.tanh z :=
    (continuous_const.mul continuous_id).add lipschitzWith_tanh.continuous
  have h1 := tanh_nonneg zero_le_one
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (1 : ℝ) ∈ Icc _ _ by constructor <;> norm_num; linarith)
  exact ⟨z, hz, fun y hy => hm.injective (hy.trans hz.symm)⟩

/-- `tanh 0.3375 > 0.325`. -/
theorem lt_tanh_bound : (0.325 : ℝ) < Real.tanh 0.3375 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.675 by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  have hx : Real.exp 0.675 = Real.exp 0.3375 * Real.exp 0.3375 := by
    rw [← Real.exp_add]; norm_num
  have hy : Real.exp 0.3375 * Real.exp (-0.3375) = 1 := by rw [← Real.exp_add]; simp
  have he := Real.exp_pos 0.3375
  have hE : (1.963 : ℝ) < Real.exp 0.3375 * Real.exp 0.3375 := by
    rw [← hx]; refine lt_of_lt_of_le ?_ h; norm_num
  rw [Real.tanh_eq, lt_div_iff₀ (by positivity)]
  by_contra hcon
  have := mul_le_mul_of_nonneg_left (not_lt.1 hcon) he.le
  nlinarith

/-- A solution of `2z + tanh z = 1` lies in `(0, 0.3375)`. -/
theorem zstar_mem {z : ℝ} (h : 2 * z + Real.tanh z = 1) : 0 < z ∧ z < 0.3375 := by
  constructor
  · by_contra hz
    have := (tanh_sub_mem (not_lt.1 hz)).1
    rw [Real.tanh_zero] at this
    linarith [not_lt.1 hz]
  · by_contra hz
    have := (tanh_sub_mem (not_lt.1 hz)).1
    linarith [not_lt.1 hz, lt_tanh_bound]

/-- **`2 z_*² < 0.228`** for the solution of `2 z_* + tanh z_* = 1`. -/
theorem two_mul_zstar_sq_lt {z : ℝ} (h : 2 * z + Real.tanh z = 1) : 2 * z ^ 2 < 0.228 := by
  obtain ⟨h0, h1⟩ := zstar_mem h
  nlinarith

/-- The fixed point `z_*` of the feedback: `2 z_* + tanh z_* = 1`. -/
noncomputable def zstar : ℝ := existsUnique_zstar.choose

theorem zstar_spec : 2 * zstar + Real.tanh zstar = 1 := existsUnique_zstar.choose_spec.1

theorem eq_zstar {z : ℝ} (h : 2 * z + Real.tanh z = 1) : z = zstar :=
  existsUnique_zstar.choose_spec.2 z h

theorem zstar_pos : 0 < zstar := (zstar_mem zstar_spec).1

theorem zstar_lt_one : zstar < 1 := (zstar_mem zstar_spec).2.trans (by norm_num)

theorem satF_zstar : satF zstar = zstar := by
  have := zstar_spec
  unfold satF; linarith

/-- On `[0, z_*]` the feedback takes values in `[z_*, 1]`. -/
theorem satF_mem {z : ℝ} (hz : z ∈ Icc 0 zstar) : satF z ∈ Icc zstar 1 :=
  ⟨satF_zstar.symm.le.trans (strictAnti_satF.antitone hz.2),
    (strictAnti_satF.antitone hz.1).trans satF_zero.le⟩

end APosteriori.Slope
