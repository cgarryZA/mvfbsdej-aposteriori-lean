/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.MulDeterministic
import LevyStochCalc.Driver.JointRange

/-!
# The terminal value of a linear forward equation with drift `ρ X`

Let `X` solve the linear forward equation with initial value `ξ₀`, drift `ρ X_s` on `[0, T]`,
diffusion vector `σ` and jump integrand `γ`. The product rule with the weight `e^{ρ(T − t)}`
removes the drift, and

`X_T = e^{ρT} ξ₀ + ∫_0^T e^{ρ(T − s)} σ_s dW_s + ∫_0^T ∫_E e^{ρ(T − s)} γ_s(e) Ñ(ds, de)`.

## Main statements

* `LinearFSDEJ.exists_terminal_representation` — the representation of `X_T`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace APosteriori.WellPosedness.Stability
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.Stability

open LevyStochCalc.BSDEJ.Solves LevyStochCalc MVFBSDEJ.WellPosedness.BrownianPoisson

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {T : ℝ} {ξ₀ : Ω → ℝ} {b : Ω → ℝ → ℝ} {X : ℝ → Ω → ℝ} {σ : ℝ → Ω → (Fin d → ℝ)}
  {γ : ℝ → Ω → E → ℝ}

/-- **The terminal value of a linear forward equation with drift `ρ X`** is
`e^{ρT} ξ₀ + ∫_0^T e^{ρ(T − s)} σ_s dW_s + ∫_0^T ∫_E e^{ρ(T − s)} γ_s(e) Ñ(ds, de)`. -/
theorem _root_.MVFBSDEJ.WellPosedness.Stability.LinearFSDEJ.exists_terminal_representation
    (h : LinearFSDEJ D ℱ hℱW hℱN T ξ₀ b X σ γ) (hT : 0 ≤ T) {ρ : ℝ}
    (hb : ∀ ω, ∀ s ∈ Set.Icc 0 T, b ω s = ρ * X s ω) :
    ∃ (Z : ∀ _ : Fin d, Brownian.Ito.HorizonIntegrand P ℱ T)
      (V : Poisson.Compensated.MarkedHorizonIntegrand P ν ℱ T),
      (∀ j ω, ∀ s ∈ Set.Icc 0 T, (Z j).toFun ω s = Real.exp (ρ * (T - s)) * σ s ω j)
      ∧ (∀ ω, ∀ s ∈ Set.Icc 0 T, ∀ e, V.toFun ω s e = Real.exp (ρ * (T - s)) * γ s ω e)
      ∧ X T =ᵐ[P] fun ω => Real.exp (ρ * T) * ξ₀ ω
        + Driver.LevyDriver.jointIntegral hℱW hℱN Z V ω := by
  set q : ℝ → ℝ := fun t => Real.exp (ρ * (T - t)) with hq
  have hqd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt q (-ρ * q t) (Set.Icc 0 T) t := fun t _ => by
    have h1 : HasDerivAt (fun t => ρ * (T - t)) (-ρ) t := by
      simpa using ((hasDerivAt_id t).const_sub T).const_mul ρ
    simpa [hq, mul_comm] using h1.exp.hasDerivWithinAt
  have H := h.mul_deterministic hT hqd (q' := fun t => -ρ * q t) (by fun_prop)
  refine ⟨fun j => ⟨_, H.σ_meas j, H.σ_prog j, fun ω s hs => congrFun (H.σ_vanish ω s hs) j,
    H.σ_sq j⟩, ⟨_, H.γ_meas, H.γ_prog, H.γ_vanish, H.γ_sq⟩,
    fun j ω s hs => by simp only [clampTime_of_mem hs, hq],
    fun ω s hs e => by simp only [clampTime_of_mem hs, hq], ?_⟩
  filter_upwards [H.eqn T ⟨hT, le_rfl⟩] with ω hω
  have hdrift : ∫ s in Set.Icc 0 T,
      (Set.Icc 0 T).indicator (fun s => -ρ * q s * X s ω + q s * b ω s) s = 0 := by
    refine (setIntegral_congr_fun measurableSet_Icc fun s hs => ?_).trans (integral_zero' _ _)
    rw [Set.indicator_of_mem hs, hb ω s hs, Pi.zero_apply]
    ring
  have hqT : q (clampTime T T) = 1 := by
    rw [clampTime_of_mem ⟨hT, le_rfl⟩]
    simp [hq]
  have hq0 : q 0 = Real.exp (ρ * T) := by simp [hq]
  rw [hdrift, hqT, one_mul, add_zero] at hω
  rw [hω, ← hq0]
  exact add_assoc _ _ _

end APosteriori.WellPosedness.Stability
