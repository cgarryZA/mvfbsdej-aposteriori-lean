/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-!
# The map `x + κ g(x) ↦ x − κ g(x)`

For `κ ≥ 0` and a nondecreasing continuous `g : ℝ → ℝ`, the map `x ↦ x + κ g(x)` is a bijection
of `ℝ`, and `Γ = (id − κ g) ∘ (id + κ g)⁻¹` is `1`-Lipschitz: the increments `δx` and `κ δg` have
the same sign, so `|δx − κ δg| ≤ |δx + κ δg|`.

## Main definitions

* `reflectedMap` — the map `Γ`.

## Main statements

* `surjective_id_add_mul` — `x ↦ x + κ g(x)` is onto.
* `reflectedMap_apply` — `Γ(x + κ g(x)) = x − κ g(x)`.
* `lipschitzWith_reflectedMap` — `Γ` is `1`-Lipschitz.
-/

open Filter Topology

namespace APosteriori

variable {κ : ℝ} {g : ℝ → ℝ}

/-- For `κ ≥ 0` and a nondecreasing `g`, `|δx − κ δg| ≤ |δx + κ δg|`. -/
theorem abs_sub_reflected_le (hκ : 0 ≤ κ) (hg : Monotone g) (x y : ℝ) :
    |(x - κ * g x) - (y - κ * g y)| ≤ |(x + κ * g x) - (y + κ * g y)| := by
  have h : 0 ≤ κ * ((x - y) * (g x - g y)) := by
    refine mul_nonneg hκ ?_
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hg h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hg h))
  refine sq_le_sq.mp ?_
  linarith [show ((x + κ * g x) - (y + κ * g y)) ^ 2 - ((x - κ * g x) - (y - κ * g y)) ^ 2
    = 4 * (κ * ((x - y) * (g x - g y))) by ring]

/-- For `κ ≥ 0` and a nondecreasing continuous `g`, the map `x ↦ x + κ g(x)` is onto. -/
theorem surjective_id_add_mul (hκ : 0 ≤ κ) (hg : Monotone g) (hc : Continuous g) :
    Function.Surjective fun x : ℝ => x + κ * g x := by
  refine (continuous_id.add (continuous_const.mul hc)).surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (κ * g 0) tendsto_id)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hg hx) hκ) x
  · refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_right atBot (κ * g 0) tendsto_id)
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hg hx) hκ) x

/-- The map `Γ = (id − κ g) ∘ (id + κ g)⁻¹`. -/
noncomputable def reflectedMap (κ : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  let x := Function.invFun (fun x : ℝ => x + κ * g x) s
  x - κ * g x

/-- **`Γ` is `1`-Lipschitz**, for `κ ≥ 0` and a nondecreasing continuous `g`. -/
theorem lipschitzWith_reflectedMap (hκ : 0 ≤ κ) (hg : Monotone g) (hc : Continuous g) :
    LipschitzWith 1 (reflectedMap κ g) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  have hs := Function.invFun_eq (surjective_id_add_mul hκ hg hc s)
  have ht := Function.invFun_eq (surjective_id_add_mul hκ hg hc t)
  have h := abs_sub_reflected_le hκ hg (Function.invFun (fun x : ℝ => x + κ * g x) s)
    (Function.invFun (fun x : ℝ => x + κ * g x) t)
  rw [hs, ht] at h
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]

/-- **`Γ(x + κ g(x)) = x − κ g(x)`**, for `κ ≥ 0` and a nondecreasing continuous `g`. -/
theorem reflectedMap_apply (hκ : 0 ≤ κ) (hg : Monotone g) (hc : Continuous g) (x : ℝ) :
    reflectedMap κ g (x + κ * g x) = x - κ * g x := by
  have hs := Function.invFun_eq (surjective_id_add_mul hκ hg hc (x + κ * g x))
  have h := abs_sub_reflected_le hκ hg
    (Function.invFun (fun x : ℝ => x + κ * g x) (x + κ * g x)) x
  rw [hs, sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (h.antisymm (abs_nonneg _)))

end APosteriori
