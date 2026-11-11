/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkSNL
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The value recursion of the state-nonlinear benchmark

For the state-nonlinear benchmark of §6.2.5 of the a-posteriori paper, with independent
`ξ ∼ N(0, 1)` and `K ∼ Poisson(λτ)`, `λ = ν(E)`, the one-step map of a function `v` is

`H[v](s) = E[v(s + σ₀ √τ ξ + h₀ (K − λτ))]`,

the average of the shifts `v(s + ·)` against the law `κ` of the one-step increment
`σ₀ √τ ξ + h₀ (K − λτ)`, which has a first moment. The value recursion is `v_N = g` and
`vᵢ(x) = H[vᵢ₊₁](x − τ tanh vᵢ(x)) + τ f(x)`, `f = g = x + ½ tanh x`.

If `u` is continuous, increasing and of at most linear growth, then so is the average of its
shifts, which is finite. For such an `H` and `τ > 0`, the residual
`F(x, y) = H(x − τ tanh y) + τ f(x) − y` is continuous and strictly decreasing in `y` with limits
`±∞`, so it has a unique zero `y = w(x)`; `F` increases strictly in `x`, so `w` is strictly
increasing; `w` is continuous; and `|tanh| ≤ 1` gives its linear growth. Backward induction gives
the unique family `v` and its properties at every node.

## Main definitions

* `shiftAvg` — the average `s ↦ ∫ u(s + x) dκ(x)` of the shifts of `u`.
* `snlNoise` — the law of the independent pair `(ξ, K)`.
* `snlH` — the one-step map `H[v]` of the benchmark.
* `snlRes` — the residual `F(x, y) = H(x − τ tanh y) + τ f(x) − y`.
* `snlSolve` — its zero in `y`.
* `snlVal` — the value recursion.

## Main statements

* `continuous_shiftAvg`, `monotone_shiftAvg`, `abs_shiftAvg_le` — the average of the shifts.
* `strictAnti_snlRes`, `tendsto_snlRes_atBot`, `tendsto_snlRes_atTop`, `snlRes_lt_snlRes` — the
  residual.
* `strictMono_snlSolve`, `continuous_snlSolve`, `abs_snlSolve_le` — its zero.
* `snlH_eq_shiftAvg` — the one-step map averages the shifts against the law of the increment.
* `snlVal_last`, `snlVal_castSucc`, `snlVal_good`, `eq_snlVal` — the value recursion.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace APosteriori

/-! ### The average of the shifts -/

section Shift

variable (κ : Measure ℝ)

/-- The average `s ↦ ∫ u(s + x) dκ(x)` of the shifts of `u` against `κ`. -/
noncomputable def shiftAvg (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x, u (s + x) ∂κ

variable {κ} [IsProbabilityMeasure κ] (hκ : Integrable id κ) {u : ℝ → ℝ} {C : ℝ}

/-- A bound `|u x| ≤ C (1 + |x|)` has `C ≥ 0`. -/
theorem nonneg_of_abs_le {C : ℝ} (hg : ∀ x, |u x| ≤ C * (1 + |x|)) : 0 ≤ C := by
  have := (abs_nonneg _).trans (hg 0)
  simpa using this

include hκ

/-- The shifts of a continuous function of linear growth are integrable. -/
theorem integrable_shift (hu : Continuous u) (hg : ∀ x, |u x| ≤ C * (1 + |x|)) (s : ℝ) :
    Integrable (fun x => u (s + x)) κ := by
  have hC := nonneg_of_abs_le hg
  refine Integrable.mono' ((integrable_const (C * (1 + |s|))).add (hκ.abs.const_mul C))
    (hu.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  have h1 := hg (s + x)
  have h2 := abs_add_le s x
  simp only [Pi.add_apply, id]
  nlinarith

/-- The average of the shifts of an increasing function is increasing. -/
theorem monotone_shiftAvg (hu : Continuous u) (hg : ∀ x, |u x| ≤ C * (1 + |x|))
    (hm : Monotone u) : Monotone (shiftAvg κ u) := fun s t hst =>
  integral_mono (integrable_shift hκ hu hg s) (integrable_shift hκ hu hg t)
    fun x => hm (by linarith)

/-- The average of the shifts of a continuous function of linear growth is continuous. -/
theorem continuous_shiftAvg (hu : Continuous u) (hg : ∀ x, |u x| ≤ C * (1 + |x|)) :
    Continuous (shiftAvg κ u) := by
  have hC := nonneg_of_abs_le hg
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  refine continuousAt_of_dominated (F := fun s x => u (s + x))
    (bound := fun x => C * (2 + |s₀|) + C * |x|) (Eventually.of_forall fun s =>
      (hu.comp (continuous_const.add continuous_id)).aestronglyMeasurable) ?_
    ((integrable_const _).add (hκ.abs.const_mul C))
    (ae_of_all _ fun x => (hu.comp (continuous_id.add continuous_const)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds s₀ one_pos] with s hs
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs]
  have h1 := hg (s + x)
  have h2 := abs_add_le s x
  have h3 : |s| ≤ |s₀| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have := abs_sub_abs_le_abs_sub s s₀
    linarith
  nlinarith

/-- The average of the shifts keeps linear growth:
`|∫ u(s + x) dκ| ≤ C (1 + ∫ |x| dκ) (1 + |s|)`. -/
theorem abs_shiftAvg_le (hu : Continuous u) (hg : ∀ x, |u x| ≤ C * (1 + |x|)) (s : ℝ) :
    |shiftAvg κ u s| ≤ C * (1 + ∫ x, |x| ∂κ) * (1 + |s|) := by
  have hC := nonneg_of_abs_le hg
  have hM : 0 ≤ ∫ x, |x| ∂κ := integral_nonneg fun x => abs_nonneg x
  have hi : Integrable (fun x => C * |x|) κ := hκ.abs.const_mul C
  have hb : Integrable (fun x => C * (1 + |s|) + C * |x|) κ := (integrable_const _).add hi
  calc |shiftAvg κ u s| ≤ ∫ x, |u (s + x)| ∂κ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (C * (1 + |s|) + C * |x|) ∂κ :=
        integral_mono (integrable_shift hκ hu hg s).abs hb fun x => by
          have h1 := hg (s + x)
          have h2 := abs_add_le s x
          dsimp only
          nlinarith
    _ = C * (1 + |s|) + C * ∫ x, |x| ∂κ := by
        rw [integral_add (integrable_const _) hi, integral_const,
          integral_const_mul, probReal_univ, one_smul]
    _ ≤ C * (1 + ∫ x, |x| ∂κ) * (1 + |s|) := by
        have := abs_nonneg s
        nlinarith [mul_nonneg hC hM, mul_nonneg (mul_nonneg hC hM) this]

end Shift

/-! ### The residual and its zero -/

section Step

/-- The residual `F(x, y) = H(x − τ tanh y) + τ f(x) − y` of the value recursion, with
`f(x) = x + ½ tanh x`. -/
noncomputable def snlRes (τ : ℝ) (H : ℝ → ℝ) (x y : ℝ) : ℝ :=
  H (x - τ * Real.tanh y) + τ * snlF x - y

open Classical in
/-- The zero in `y` of the residual, `0` if there is none. -/
noncomputable def snlSolve (τ : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ y, snlRes τ H x y = 0 then h.choose else 0

variable {τ : ℝ} {H : ℝ → ℝ}

/-- The residual is continuous in `y`. -/
theorem continuous_snlRes (hH : Continuous H) (x : ℝ) : Continuous (snlRes τ H x) := by
  unfold snlRes
  fun_prop

/-- The residual is continuous in `x`. -/
theorem continuous_snlRes_left (hH : Continuous H) (y : ℝ) :
    Continuous fun x => snlRes τ H x y := by
  unfold snlRes
  fun_prop

/-- For `τ ≥ 0` and `H` increasing, the residual is strictly decreasing in `y`. -/
theorem strictAnti_snlRes (hτ : 0 ≤ τ) (hm : Monotone H) (x : ℝ) : StrictAnti (snlRes τ H x) :=
  fun y₁ y₂ h => by
    have ht := strictMono_tanh h
    have : H (x - τ * Real.tanh y₂) ≤ H (x - τ * Real.tanh y₁) :=
      hm (by nlinarith)
    unfold snlRes
    linarith

/-- The residual between the values of `H` at `x ∓ τ`. -/
theorem snlRes_bounds (hτ : 0 ≤ τ) (hm : Monotone H) (x y : ℝ) :
    H (x - τ) + τ * snlF x - y ≤ snlRes τ H x y
      ∧ snlRes τ H x y ≤ H (x + τ) + τ * snlF x - y := by
  have ht := abs_lt.mp (abs_tanh_lt_one y)
  have h1 : H (x - τ) ≤ H (x - τ * Real.tanh y) := hm (by nlinarith)
  have h2 : H (x - τ * Real.tanh y) ≤ H (x + τ) := hm (by nlinarith)
  unfold snlRes
  constructor <;> linarith

/-- `F(x, y) → +∞` as `y → −∞`. -/
theorem tendsto_snlRes_atBot (hτ : 0 ≤ τ) (hm : Monotone H) (x : ℝ) :
    Tendsto (snlRes τ H x) atBot atTop :=
  tendsto_atTop_mono (fun y => (snlRes_bounds hτ hm x y).1)
    (tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop)

/-- `F(x, y) → −∞` as `y → +∞`. -/
theorem tendsto_snlRes_atTop (hτ : 0 ≤ τ) (hm : Monotone H) (x : ℝ) :
    Tendsto (snlRes τ H x) atTop atBot :=
  tendsto_atBot_mono (fun y => (snlRes_bounds hτ hm x y).2)
    (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)

/-- For `τ > 0` and `H` increasing, the residual increases strictly in `x`. -/
theorem snlRes_lt_snlRes (hτ : 0 < τ) (hm : Monotone H) {x₁ x₂ : ℝ} (h : x₁ < x₂) (y : ℝ) :
    snlRes τ H x₁ y < snlRes τ H x₂ y := by
  have h1 : H (x₁ - τ * Real.tanh y) ≤ H (x₂ - τ * Real.tanh y) := hm (by linarith)
  have h2 := strictMono_snlF h
  unfold snlRes
  nlinarith

variable (hτ : 0 ≤ τ) (hH : Continuous H) (hm : Monotone H)
include hτ hH hm

/-- The residual has a zero in `y`. -/
theorem exists_snlRes_eq_zero (x : ℝ) : ∃ y, snlRes τ H x y = 0 := by
  obtain ⟨a, ha⟩ := ((tendsto_snlRes_atBot hτ hm x).eventually_gt_atTop 0).exists
  obtain ⟨b, hb⟩ := ((tendsto_snlRes_atTop hτ hm x).eventually_lt_atBot 0).exists
  have hab : a ≤ b := by
    by_contra h
    exact absurd ((strictAnti_snlRes hτ hm x) (not_le.mp h)) (by linarith)
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc' hab (continuous_snlRes hH x).continuousOn
    ⟨hb.le, ha.le⟩
  exact ⟨y, hy⟩

/-- `snlSolve` is a zero of the residual. -/
theorem snlRes_snlSolve (x : ℝ) : snlRes τ H x (snlSolve τ H x) = 0 := by
  have h := exists_snlRes_eq_zero hτ hH hm x
  rw [snlSolve, dif_pos h]
  exact h.choose_spec

/-- The zero of the residual is unique. -/
theorem eq_snlSolve_of_snlRes_eq_zero {x y : ℝ} (h : snlRes τ H x y = 0) :
    y = snlSolve τ H x :=
  (strictAnti_snlRes hτ hm x).injective (h.trans (snlRes_snlSolve hτ hH hm x).symm)

omit hτ in
/-- For `τ > 0`, the zero of the residual is strictly increasing in `x`. -/
theorem strictMono_snlSolve (hτ : 0 < τ) : StrictMono (snlSolve τ H) := fun x₁ x₂ h => by
  have h1 := snlRes_lt_snlRes hτ hm h (snlSolve τ H x₁)
  rw [snlRes_snlSolve hτ.le hH hm, ← snlRes_snlSolve hτ.le hH hm x₂] at h1
  exact (strictAnti_snlRes hτ.le hm x₂).lt_iff_gt.mp h1

/-- The zero of the residual depends continuously on `x`. -/
theorem continuous_snlSolve : Continuous (snlSolve τ H) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set y₀ := snlSolve τ H x₀
  have hanti := strictAnti_snlRes hτ hm
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have h0 : 0 < snlRes τ H x₀ a := by
      rw [← snlRes_snlSolve hτ hH hm x₀]
      exact hanti x₀ ha
    filter_upwards [continuousAt_const.eventually_lt
      (continuous_snlRes_left (τ := τ) hH a).continuousAt h0] with x hx
    by_contra hle
    have := (hanti x).antitone (not_lt.mp hle)
    rw [snlRes_snlSolve hτ hH hm x] at this
    linarith
  · have h0 : snlRes τ H x₀ b < 0 := by
      rw [← snlRes_snlSolve hτ hH hm x₀]
      exact hanti x₀ hb
    filter_upwards [(continuous_snlRes_left (τ := τ) hH b).continuousAt.eventually_lt
      continuousAt_const h0] with x hx
    by_contra hle
    have := (hanti x).antitone (not_lt.mp hle)
    rw [snlRes_snlSolve hτ hH hm x] at this
    linarith

/-- The zero of the residual keeps linear growth: if `|H s| ≤ D (1 + |s|)`, then
`|snlSolve x| ≤ (D (1 + τ) + τ) (1 + |x|)`. -/
theorem abs_snlSolve_le {D : ℝ} (hD : ∀ s, |H s| ≤ D * (1 + |s|)) (x : ℝ) :
    |snlSolve τ H x| ≤ (D * (1 + τ) + τ) * (1 + |x|) := by
  have hD0 : 0 ≤ D := nonneg_of_abs_le hD
  have h := snlRes_snlSolve hτ hH hm x
  unfold snlRes at h
  set y := snlSolve τ H x
  have hy : y = H (x - τ * Real.tanh y) + τ * snlF x := by linarith
  have h1 := hD (x - τ * Real.tanh y)
  have h2 : |x - τ * Real.tanh y| ≤ |x| + τ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hτ]
    have := (abs_tanh_lt_one y).le
    nlinarith
  have h3 := abs_snlF_le x
  rw [hy]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hτ]
  have e1 : |H (x - τ * Real.tanh y)| ≤ D * (1 + |x| + τ) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) hD0)
  have e2 : τ * |snlF x| ≤ τ * (|x| + 1 / 2) := mul_le_mul_of_nonneg_left h3 hτ
  have e3 : 0 ≤ D * τ * |x| := mul_nonneg (mul_nonneg hD0 hτ) (abs_nonneg x)
  nlinarith [e1, e2, e3, hτ]

end Step

/-! ### The one-step map -/

section Noise

/-- The law of the independent pair `(ξ, K)`, `ξ ∼ N(0, 1)`, `K ∼ Poisson(r)`, with `K` read in
`ℝ`. -/
noncomputable def snlNoise (r : ℝ≥0) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))

instance (r : ℝ≥0) : IsProbabilityMeasure (snlNoise r) := by
  unfold snlNoise
  infer_instance

/-- **The one-step map of the state-nonlinear benchmark**:
`H[v](s) = E[v(s + σ₀ √τ ξ + h₀ (K − λτ))]` with independent `ξ ∼ N(0, 1)` and
`K ∼ Poisson(λτ)`. -/
noncomputable def snlH (σ₀ h₀ τ lam : ℝ) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ p, v (s + σ₀ * Real.sqrt τ * p.1 + h₀ * (p.2 - lam * τ)) ∂snlNoise (Real.toNNReal (lam * τ))

/-- The one-step increment `σ₀ √τ ξ + h₀ (K − λτ)` as a function of `(ξ, K)`. -/
noncomputable def snlIncr (σ₀ h₀ τ lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  σ₀ * Real.sqrt τ * p.1 + h₀ * (p.2 - lam * τ)

/-- The law of the one-step increment. -/
noncomputable def snlKernel (σ₀ h₀ τ lam : ℝ) : Measure ℝ :=
  (snlNoise (Real.toNNReal (lam * τ))).map (snlIncr σ₀ h₀ τ lam)

theorem measurable_snlIncr (σ₀ h₀ τ lam : ℝ) : Measurable (snlIncr σ₀ h₀ τ lam) := by
  unfold snlIncr
  fun_prop

instance (σ₀ h₀ τ lam : ℝ) : IsProbabilityMeasure (snlKernel σ₀ h₀ τ lam) :=
  Measure.isProbabilityMeasure_map (measurable_snlIncr σ₀ h₀ τ lam).aemeasurable

/-- A Poisson count has a first moment. -/
theorem integrable_poisson_id (r : ℝ≥0) :
    Integrable id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) := by
  rw [integrable_map_measure aestronglyMeasurable_id Measurable.of_discrete.aemeasurable,
    integrable_poissonMeasure_iff]
  have key : ∀ n : ℕ, Real.exp (-r) * (r : ℝ) ^ n / (n.factorial) * (n : ℝ)
      ≤ Real.exp (-r) * ((2 * r) ^ n / n.factorial) := by
    intro n
    have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h0 : (0 : ℝ) ≤ Real.exp (-r) * (r : ℝ) ^ n / (n.factorial) := by positivity
    calc Real.exp (-r) * (r : ℝ) ^ n / (n.factorial) * (n : ℝ)
        ≤ Real.exp (-r) * (r : ℝ) ^ n / (n.factorial) * 2 ^ n := by gcongr
      _ = Real.exp (-r) * ((2 * r) ^ n / n.factorial) := by ring
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((Real.summable_pow_div_factorial (2 * r)).mul_left (Real.exp (-r)))
  simpa using key n

/-- The one-step increment has a first moment. -/
theorem integrable_snlKernel_id (σ₀ h₀ τ lam : ℝ) : Integrable id (snlKernel σ₀ h₀ τ lam) := by
  rw [snlKernel, integrable_map_measure aestronglyMeasurable_id
    (measurable_snlIncr σ₀ h₀ τ lam).aemeasurable]
  have h1 : Integrable (fun p : ℝ × ℝ => p.1) (snlNoise (Real.toNNReal (lam * τ))) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).comp_fst _
  have h2 : Integrable (fun p : ℝ × ℝ => p.2) (snlNoise (Real.toNNReal (lam * τ))) :=
    (integrable_poisson_id _).comp_snd _
  exact ((h1.const_mul (σ₀ * Real.sqrt τ)).add
    ((h2.sub (integrable_const (lam * τ))).const_mul h₀)).congr
    (ae_of_all _ fun p => by simp [snlIncr])

/-- **The one-step map averages the shifts against the law of the increment.** -/
theorem snlH_eq_shiftAvg (σ₀ h₀ τ lam : ℝ) {v : ℝ → ℝ} (hv : Continuous v) :
    snlH σ₀ h₀ τ lam v = shiftAvg (snlKernel σ₀ h₀ τ lam) v := by
  funext s
  have hc : Continuous fun x => v (s + x) := by fun_prop
  rw [shiftAvg, snlKernel, integral_map (f := fun x => v (s + x))
    (measurable_snlIncr σ₀ h₀ τ lam).aemeasurable hc.aestronglyMeasurable, snlH]
  congr 1
  funext p
  simp only [snlIncr]
  ring_nf

/-- The integrand of the one-step map is integrable for a continuous `v` of linear growth. -/
theorem integrable_snlH_integrand (σ₀ h₀ τ lam : ℝ) {v : ℝ → ℝ} (hv : Continuous v) {C : ℝ}
    (hg : ∀ x, |v x| ≤ C * (1 + |x|)) (s : ℝ) :
    Integrable (fun p : ℝ × ℝ => v (s + σ₀ * Real.sqrt τ * p.1 + h₀ * (p.2 - lam * τ)))
      (snlNoise (Real.toNNReal (lam * τ))) := by
  have h := integrable_shift (integrable_snlKernel_id σ₀ h₀ τ lam) hv hg s
  have hc : Continuous fun x => v (s + x) := by fun_prop
  rw [snlKernel, integrable_map_measure (g := fun x => v (s + x)) hc.aestronglyMeasurable
    (measurable_snlIncr σ₀ h₀ τ lam).aemeasurable] at h
  refine h.congr (ae_of_all _ fun p => ?_)
  simp only [Function.comp_apply, snlIncr]
  ring_nf

end Noise

/-! ### The value recursion -/

section Value

variable (σ₀ h₀ τ lam : ℝ)

/-- The properties carried by the backward induction: continuity, strict monotonicity and at most
linear growth. -/
def SnlGood (u : ℝ → ℝ) : Prop :=
  Continuous u ∧ StrictMono u ∧ ∃ C, ∀ x, |u x| ≤ C * (1 + |x|)

/-- The value recursion counted from the terminal node: `w₀ = g`, `w_{k+1}(x)` the zero of the
residual of `H[w_k]`. -/
noncomputable def snlValAux : ℕ → ℝ → ℝ
  | 0 => snlF
  | k + 1 => snlSolve τ (snlH σ₀ h₀ τ lam (snlValAux k))

/-- **The value recursion** `v_N = g`, `vᵢ(x) = H[vᵢ₊₁](x − τ tanh vᵢ(x)) + τ f(x)`. -/
noncomputable def snlVal (N : ℕ) (i : Fin (N + 1)) : ℝ → ℝ :=
  snlValAux σ₀ h₀ τ lam (N - i)

variable {σ₀ h₀ τ lam}

/-- `g = x + ½ tanh x` is continuous, strictly increasing and of linear growth. -/
theorem snlGood_snlF : SnlGood snlF :=
  ⟨continuous_snlF, strictMono_snlF, 1, fun x => by
    have := abs_snlF_le x
    have := abs_nonneg x
    linarith⟩

/-- The one-step map of a good function is continuous, increasing and of linear growth. -/
theorem snlH_props {u : ℝ → ℝ} (hu : SnlGood u) :
    Continuous (snlH σ₀ h₀ τ lam u) ∧ Monotone (snlH σ₀ h₀ τ lam u)
      ∧ ∃ D, ∀ s, |snlH σ₀ h₀ τ lam u s| ≤ D * (1 + |s|) := by
  obtain ⟨hc, hm, C, hg⟩ := hu
  rw [snlH_eq_shiftAvg σ₀ h₀ τ lam hc]
  have hκ := integrable_snlKernel_id σ₀ h₀ τ lam
  exact ⟨continuous_shiftAvg hκ hc hg, monotone_shiftAvg hκ hc hg hm.monotone, _,
    abs_shiftAvg_le hκ hc hg⟩

/-- The zero of the residual of the one-step map of a good function is good. -/
theorem snlGood_snlSolve (hτ : 0 < τ) {u : ℝ → ℝ} (hu : SnlGood u) :
    SnlGood (snlSolve τ (snlH σ₀ h₀ τ lam u)) := by
  obtain ⟨hc, hm, D, hD⟩ := snlH_props (σ₀ := σ₀) (h₀ := h₀) (τ := τ) (lam := lam) hu
  exact ⟨continuous_snlSolve hτ.le hc hm, strictMono_snlSolve hc hm hτ, _,
    abs_snlSolve_le hτ.le hc hm hD⟩

theorem snlGood_snlValAux (hτ : 0 < τ) (k : ℕ) : SnlGood (snlValAux σ₀ h₀ τ lam k) := by
  induction k with
  | zero => exact snlGood_snlF
  | succ k ih => exact snlGood_snlSolve hτ ih

/-- Every node of the value recursion is good. -/
theorem snlVal_good (hτ : 0 < τ) (N : ℕ) (i : Fin (N + 1)) :
    SnlGood (snlVal σ₀ h₀ τ lam N i) :=
  snlGood_snlValAux hτ _

/-- `v_N = g`. -/
theorem snlVal_last (N : ℕ) : snlVal σ₀ h₀ τ lam N (Fin.last N) = snlF := by
  simp [snlVal, snlValAux]

/-- `vᵢ` is the zero of the residual of `H[vᵢ₊₁]`. -/
theorem snlVal_castSucc (N : ℕ) (i : Fin N) :
    snlVal σ₀ h₀ τ lam N i.castSucc
      = snlSolve τ (snlH σ₀ h₀ τ lam (snlVal σ₀ h₀ τ lam N i.succ)) := by
  have h : N - (i.castSucc : Fin (N + 1)) = (N - (i.succ : Fin (N + 1))) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  simp only [snlVal, h, snlValAux]

/-- The recursion of `v` in the printed form `vᵢ(x) = H[vᵢ₊₁](x − τ tanh vᵢ(x)) + τ f(x)`. -/
theorem snlVal_rec (hτ : 0 < τ) (N : ℕ) (i : Fin N) (x : ℝ) :
    snlVal σ₀ h₀ τ lam N i.castSucc x
      = snlH σ₀ h₀ τ lam (snlVal σ₀ h₀ τ lam N i.succ)
          (x - τ * Real.tanh (snlVal σ₀ h₀ τ lam N i.castSucc x)) + τ * snlF x := by
  obtain ⟨hc, hm, -⟩ := snlH_props (σ₀ := σ₀) (h₀ := h₀) (τ := τ) (lam := lam)
    (snlVal_good hτ N i.succ)
  have h := snlRes_snlSolve hτ.le hc hm x
  rw [← snlVal_castSucc] at h
  unfold snlRes at h
  linarith

/-- **Uniqueness of the value recursion**: every family with `w_N = g` and the printed recursion
is `snlVal`. -/
theorem eq_snlVal (hτ : 0 < τ) {N : ℕ} {w : Fin (N + 1) → ℝ → ℝ} (hlast : w (Fin.last N) = snlF)
    (hrec : ∀ (i : Fin N) (x : ℝ), w i.castSucc x
      = snlH σ₀ h₀ τ lam (w i.succ) (x - τ * Real.tanh (w i.castSucc x)) + τ * snlF x) :
    w = snlVal σ₀ h₀ τ lam N := by
  funext j
  induction j using Fin.reverseInduction with
  | last => rw [hlast, snlVal_last]
  | cast i ih =>
    funext x
    obtain ⟨hc, hm, -⟩ := snlH_props (σ₀ := σ₀) (h₀ := h₀) (τ := τ) (lam := lam)
      (snlVal_good hτ N i.succ)
    rw [snlVal_castSucc]
    refine eq_snlSolve_of_snlRes_eq_zero hτ.le hc hm ?_
    have := hrec i x
    rw [ih] at this
    unfold snlRes
    linarith

end Value

end APosteriori
