/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.TimeModulus
import MVFBSDEJ.WellPosedness.Existence.AffineExample
import APosteriori.WellPosedness.System.Example
import APosteriori.Law.Triangle

/-!
# Verifying the coefficient time modulus

The sentences after Assumption 5.4 of the a-posteriori paper verify it in two cases.

* **Hölder coefficients.** If each `ψ ∈ {b, σ, h, f}` is growth-weighted `a`-Hölder in time,
  `‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ ≤ K |t − s|^a (1 + |θ|_H + W₂(μ, δ₀))` for `s, t ∈ [0, T]`, then
  `ω(τ) ≤ K τ^a`; so Assumption 5.4 holds for `a > 0`, and `ω(τ) = O(τ^{1/2})` for `a ≥ 1/2`.
* **Time-independent coefficients** have `ω ≡ 0`; the affine system of Example 5.1(i) of the
  well-posedness paper is one.

## Main definitions

* `GrowthHolder` — growth-weighted `a`-Hölder continuity in time of one coefficient.
* `TimeIndependent` — the interior coefficients do not depend on time on `[0, T]`.

## Main statements

* `timeModulus_le_of_growthHolder`, `coeffTimeRegular_of_growthHolder`,
  `timeModulus_le_sqrt_of_growthHolder` — Hölder coefficients.
* `timeModulus_eq_zero_of_timeIndependent`, `coeffTimeRegular_of_timeIndependent` — time
  independence.
-/

open MeasureTheory Filter Topology Asymptotics MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence
open scoped ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-! ### Hölder coefficients -/

section Holder

/-- **Growth-weighted `a`-Hölder continuity in time** of a coefficient `ψ` on `[0, T]` with
constant `K`: `‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ ≤ K |t − s|^a (1 + |θ|_H + W₂(μ, δ₀))` for all
`s, t ∈ [0, T]`, `θ ∈ H` and `μ ∈ P₂(H)`. -/
def GrowthHolder {W : Type*} [NormedAddCommGroup W] (T a K : ℝ)
    (ψ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → W) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (θ : TupleH ν n m d)
    (μ : P2 (TupleH ν n m d)), ‖ψ t θ μ - ψ s θ μ‖ ≤ K * |t - s| ^ a * growthWeight θ μ

variable {W : Type*} [NormedAddCommGroup W] {T a K τ : ℝ}
  {ψ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → W}

/-- A Hölder bound with constant `K` holds with any larger constant. -/
theorem GrowthHolder.mono {K' : ℝ} (h : GrowthHolder T a K ψ) (hKK' : K ≤ K') :
    GrowthHolder T a K' ψ := fun t ht s hs θ μ =>
  (h t ht s hs θ μ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hKK' (Real.rpow_nonneg (abs_nonneg _) a))
    (growthWeight_pos θ μ).le)

/-- **A growth-weighted `a`-Hölder coefficient has modulus at most `K τ^a`**, for `K, a ≥ 0`. -/
theorem coeffModulus_le_of_growthHolder (hK : 0 ≤ K) (ha : 0 ≤ a) (h : GrowthHolder T a K ψ) :
    coeffModulus T ψ τ ≤ ENNReal.ofReal (K * τ ^ a) :=
  iSup₂_le fun t ht => iSup₂_le fun s hs => iSup_le fun hts => iSup₂_le fun θ μ => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (growthWeight_pos θ μ)]
    exact (h t ht s hs θ μ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hts ha) hK) (growthWeight_pos θ μ).le)

variable {C : Coeffs ν n m d}

/-- **Hölder coefficients** (§5, after Assumption 5.4): if each of `b, σ, h, f` is
growth-weighted `a`-Hölder in time on `[0, T]` with constant `K`, `K, a ≥ 0`, then `ω(τ) ≤ K τ^a`.
-/
theorem timeModulus_le_of_growthHolder (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : GrowthHolder T a K C.b)
    (hσ : GrowthHolder T a K C.σ) (hh : GrowthHolder T a K C.h) (hf : GrowthHolder T a K C.f) :
    timeModulus T C τ ≤ ENNReal.ofReal (K * τ ^ a) :=
  timeModulus_le (coeffModulus_le_of_growthHolder hK ha hb)
    (coeffModulus_le_of_growthHolder hK ha hσ) (coeffModulus_le_of_growthHolder hK ha hh)
    (coeffModulus_le_of_growthHolder hK ha hf)

/-- **Hölder coefficients with one constant per coefficient** (§5, after Assumption 5.4): if
`ψ` is growth-weighted `a`-Hölder with constant `K_ψ`, then `ω(τ) ≤ K τ^a` with `K = max_ψ K_ψ`,
when `K ≥ 0`. -/
theorem timeModulus_le_of_growthHolder_max {Kb Kσ Kh Kf : ℝ}
    (hK : 0 ≤ max (max Kb Kσ) (max Kh Kf)) (ha : 0 ≤ a) (hb : GrowthHolder T a Kb C.b)
    (hσ : GrowthHolder T a Kσ C.σ) (hh : GrowthHolder T a Kh C.h)
    (hf : GrowthHolder T a Kf C.f) :
    timeModulus T C τ ≤ ENNReal.ofReal (max (max Kb Kσ) (max Kh Kf) * τ ^ a) :=
  timeModulus_le_of_growthHolder hK ha
    (hb.mono ((le_max_left _ _).trans (le_max_left _ _)))
    (hσ.mono ((le_max_right _ _).trans (le_max_left _ _)))
    (hh.mono ((le_max_left _ _).trans (le_max_right _ _)))
    (hf.mono ((le_max_right _ _).trans (le_max_right _ _)))

/-- **Hölder coefficients satisfy Assumption 5.4**: if each of `b, σ, h, f` is growth-weighted
`a`-Hölder in time on `[0, T]` with `a > 0`, then `ω(τ) → 0` as `τ → 0⁺`. -/
theorem coeffTimeRegular_of_growthHolder (hK : 0 ≤ K) (ha : 0 < a)
    (hb : GrowthHolder T a K C.b) (hσ : GrowthHolder T a K C.σ) (hh : GrowthHolder T a K C.h)
    (hf : GrowthHolder T a K C.f) : CoeffTimeRegular T C := by
  have hc : Tendsto (fun τ : ℝ => K * τ ^ a) (𝓝 0) (𝓝 (K * 0 ^ a)) :=
    ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto).const_mul K
  rw [Real.zero_rpow ha.ne', mul_zero] at hc
  have hlim : Tendsto (fun τ : ℝ => ENNReal.ofReal (K * τ ^ a)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal hc).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun _ => timeModulus_le_of_growthHolder hK ha.le hb hσ hh hf

/-- **The `½`-rate**: if each of `b, σ, h, f` is growth-weighted `a`-Hölder in time with
`a ≥ 1/2`, then `ω(τ) ≤ K τ^{1/2}` for `τ ∈ [0, 1]`. -/
theorem timeModulus_le_sqrt_of_growthHolder (hK : 0 ≤ K) (ha : 1 / 2 ≤ a)
    (hb : GrowthHolder T a K C.b) (hσ : GrowthHolder T a K C.σ) (hh : GrowthHolder T a K C.h)
    (hf : GrowthHolder T a K C.f) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    timeModulus T C τ ≤ ENNReal.ofReal (K * τ ^ (1 / 2 : ℝ)) :=
  (timeModulus_le_of_growthHolder hK (by linarith) hb hσ hh hf).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' hτ0 hτ1 (by norm_num) ha) hK))

end Holder

/-! ### Time-independent coefficients -/

section TimeIndependent

/-- The interior coefficients do not depend on time on `[0, T]`:
`ψ(t, θ, μ) = ψ(s, θ, μ)` for `s, t ∈ [0, T]` and `ψ ∈ {b, σ, h, f}`. -/
def TimeIndependent (T : ℝ) (C : Coeffs ν n m d) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (θ : TupleH ν n m d)
    (μ : P2 (TupleH ν n m d)), C.b t θ μ = C.b s θ μ ∧ C.σ t θ μ = C.σ s θ μ
      ∧ C.h t θ μ = C.h s θ μ ∧ C.f t θ μ = C.f s θ μ

variable {T τ : ℝ} {C : Coeffs ν n m d}

/-- A coefficient that does not depend on time on `[0, T]` has modulus `0`. -/
theorem coeffModulus_eq_zero {W : Type*} [NormedAddCommGroup W]
    {ψ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → W}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ θ μ, ψ t θ μ = ψ s θ μ) :
    coeffModulus T ψ τ = 0 :=
  le_antisymm (iSup₂_le fun t ht => iSup₂_le fun s hs => iSup_le fun _ => iSup₂_le fun θ μ => by
    rw [h t ht s hs θ μ, sub_self, norm_zero, zero_div, ENNReal.ofReal_zero]) zero_le

/-- **§5 (after Assumption 5.4), time-independent coefficients**: `ω ≡ 0`. -/
theorem timeModulus_eq_zero_of_timeIndependent (h : TimeIndependent T C) (τ : ℝ) :
    timeModulus T C τ = 0 := by
  unfold timeModulus
  rw [coeffModulus_eq_zero fun t ht s hs θ μ => (h t ht s hs θ μ).1,
    coeffModulus_eq_zero fun t ht s hs θ μ => (h t ht s hs θ μ).2.1,
    coeffModulus_eq_zero fun t ht s hs θ μ => (h t ht s hs θ μ).2.2.1,
    coeffModulus_eq_zero fun t ht s hs θ μ => (h t ht s hs θ μ).2.2.2, max_self, max_self]

/-- Time-independent coefficients satisfy Assumption 5.4. -/
theorem coeffTimeRegular_of_timeIndependent (h : TimeIndependent T C) : CoeffTimeRegular T C := by
  have : timeModulus T C = fun _ => 0 := funext (timeModulus_eq_zero_of_timeIndependent h)
  rw [CoeffTimeRegular, this]
  exact tendsto_const_nhds

end TimeIndependent

end APosteriori
