/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.FieldInvariant
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Constants of the field invariant, uniform in the grid

The invariant `ε_j |δv|² ≤ ⟪G δx, δv⟫ + K_j |δx|²` of the fields of a backward recursion with `j`
steps to go and step `τ` is closed by constants depending only on the Lipschitz bounds `Λ` of the
coefficients and `L` of the terminal map, the horizon `T`, and the monotonicity constants
`β, γ` of the coefficients and `a` of the terminal map. With `C₁ = 1 + 2Λ` and `C₂ = 6Λ + 2`:

* for `β > 0`: `C_K = e^{C₁ T} (L² + C₁ T) + 1`, `θ = β / (4 C₁)`,
  `ε_0 = min (θ / (2 C_K)) (min (β / (4 C₂)) (β / (2 C₁ (1 + C_K))))`,
  `ε_j = ε_0 (1 + C₁ τ)^{-j}`, `K_j = (1 + C₁ τ)^j (L² + C₁ τ j) ε_0`, `ε = ε_0 e^{-C₁ T}`, `κ = 0`;
* for `γ, a > 0`: `θ = 0`, `ε_0 = min (a / (2 (L² + 1))) (γ / (8 C₂))`,
  `ε_j = ε_0 (1 + (C₂ + 1) τ)^{-j}`, `ε = ε_0 e^{-(C₂ + 1) T}`, `K_j = −κ` with
  `κ = min (a / 2) (min (γ / (16 (√Λ + 1))) √(γ ε / (32 (Λ + 1))))`.

In both cases `ε ≤ ε_j` and `K_j + c_Q ≤ θ` for a constant `c_Q > 0`.

## Main definitions

* `StepConst` — constants closing the invariant.

## Main statements

* `nonempty_stepConst` — such constants exist when `β > 0`, or `γ > 0` and `a > 0`.
-/

namespace APosteriori.OneStep

/-- Constants closing the field invariant: `ε, θ, κ, c_Q` and the threshold `τ₀` on the step, and
the sequences `e τ j = ε_j`, `k τ j = K_j` for `j` steps of size `τ` to go. -/
structure StepConst (Λ L T β γ a : ℝ) where
  /-- The lower bound of the `ε_j`. -/
  ε : ℝ
  /-- The weight of `|δx|²` in the energy. -/
  θ : ℝ
  /-- The monotonicity constant of the fields. -/
  κ : ℝ
  /-- The coercivity constant of the energy. -/
  cQ : ℝ
  /-- The threshold on the step size. -/
  τ₀ : ℝ
  /-- The sequence `ε_j`. -/
  e : ℝ → ℕ → ℝ
  /-- The sequence `K_j`. -/
  k : ℝ → ℕ → ℝ
  ε_pos : 0 < ε
  θ_nonneg : 0 ≤ θ
  κ_nonneg : 0 ≤ κ
  cQ_pos : 0 < cQ
  τ₀_pos : 0 < τ₀
  τ₀_le_one : τ₀ ≤ 1
  τ₀_le : 16 * (Λ + 1) * (6 * Λ + 2) * τ₀ ≤ 1
  κ_le : κ ≤ a
  terminal : ∀ τ, 0 ≤ e τ 0 ∧ e τ 0 * L ^ 2 ≤ a + k τ 0
  level : ∀ τ (j : ℕ), 0 < τ → j * τ ≤ T → ε ≤ e τ j ∧ k τ j + cQ ≤ θ
  regime : (κ = 0 ∧ 0 < β ∧ (1 + 2 * Λ) * θ + (6 * Λ + 2) * ε ≤ β ∧
      ∀ τ (j : ℕ), 0 < τ → (j + 1 : ℕ) * τ ≤ T → 0 ≤ k τ j ∧
        e τ j = (1 + (1 + 2 * Λ) * τ) * e τ (j + 1) ∧
        (1 + (1 + 2 * Λ) * τ) * k τ j + (1 + 2 * Λ) * τ * e τ (j + 1) ≤ k τ (j + 1) ∧
        (1 + 2 * Λ) * (k τ j + e τ (j + 1)) ≤ β) ∨
    (0 < κ ∧ θ = 0 ∧ ∀ τ (j : ℕ), 0 < τ → (j + 1 : ℕ) * τ ≤ T →
        k τ j = -κ ∧ k τ (j + 1) = -κ ∧
        e τ j = (1 + (6 * Λ + 2 + 1) * τ) * e τ (j + 1) ∧
        2 * κ * Real.sqrt Λ + 4 * κ ^ 2 * Λ / e τ (j + 1) + (6 * Λ + 2) * e τ (j + 1) ≤ γ)

section Exist

variable {Λ L T β γ a : ℝ}

/-- `(1 + C τ)^j ≤ e^{C T}` for `j τ ≤ T`. -/
theorem one_add_mul_pow_le_exp {C τ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) {j : ℕ} (hj : j * τ ≤ T) :
    (1 + C * τ) ^ j ≤ Real.exp (C * T) := by
  have h1 : 1 + C * τ ≤ Real.exp (C * τ) := by
    have := Real.add_one_le_exp (C * τ); linarith
  calc (1 + C * τ) ^ j ≤ Real.exp (C * τ) ^ j := by gcongr
    _ = Real.exp (C * (j * τ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (C * T) := by gcongr

/-- The common threshold on the step size. -/
theorem threshold_spec (hΛ : 0 ≤ Λ) :
    let t := 1 / (16 * (Λ + 1) * (6 * Λ + 2))
    0 < t ∧ t ≤ 1 ∧ 16 * (Λ + 1) * (6 * Λ + 2) * t ≤ 1 := by
  intro t
  have hD : 1 ≤ 16 * (Λ + 1) * (6 * Λ + 2) := by nlinarith [mul_nonneg hΛ hΛ]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one (by linarith)]; exact hD
  · rw [mul_one_div, div_self (by positivity)]

/-- The constants for `β > 0`. -/
theorem nonempty_stepConst_backward (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hβ : 0 < β) (ha : 0 ≤ a) :
    Nonempty (StepConst Λ L T β γ a) := by
  set C₁ := 1 + 2 * Λ with hC₁
  set C₂ := 6 * Λ + 2 with hC₂
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  set E := Real.exp (C₁ * T)
  have hE : 0 < E := Real.exp_pos _
  set CK := E * (L ^ 2 + C₁ * T) + 1 with hCK
  have hCK0 : 0 < CK := by positivity
  set θ := β / (4 * C₁) with hθ
  have hθ0 : 0 < θ := by positivity
  set ε₀ := min (θ / (2 * CK)) (min (β / (4 * C₂)) (β / (2 * C₁ * (1 + CK)))) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have b1 : CK * ε₀ ≤ θ / 2 := by
    have := min_le_left (θ / (2 * CK)) (min (β / (4 * C₂)) (β / (2 * C₁ * (1 + CK))))
    rw [← hε₀, le_div_iff₀ (by positivity)] at this
    linarith
  have b2 : C₂ * ε₀ ≤ β / 4 := by
    have := (min_le_right (θ / (2 * CK)) _).trans
      (min_le_left (β / (4 * C₂)) (β / (2 * C₁ * (1 + CK))))
    rw [← hε₀, le_div_iff₀ (by positivity)] at this
    linarith
  have b3 : C₁ * (CK * ε₀ + ε₀) ≤ β / 2 := by
    have := (min_le_right (θ / (2 * CK)) _).trans
      (min_le_right (β / (4 * C₂)) (β / (2 * C₁ * (1 + CK))))
    rw [← hε₀, le_div_iff₀ (by positivity)] at this
    linarith
  have b4 : C₁ * θ = β / 4 := by rw [hθ]; field_simp
  have hq : ∀ τ : ℝ, 0 < τ → 1 ≤ 1 + C₁ * τ := fun τ h => by nlinarith
  have hk : ∀ τ (j : ℕ), 0 < τ → j * τ ≤ T →
      (1 + C₁ * τ) ^ j * (L ^ 2 + C₁ * τ * j) * ε₀ ≤ CK * ε₀ := fun τ j h hj => by
    have h1 : C₁ * τ * j ≤ C₁ * T := by nlinarith
    have h2 := one_add_mul_pow_le_exp hC₁0.le h hj
    have h3 : 0 ≤ L ^ 2 + C₁ * τ * j := by positivity
    have h4 : (1 + C₁ * τ) ^ j * (L ^ 2 + C₁ * τ * j) ≤ E * (L ^ 2 + C₁ * T) := by gcongr
    gcongr
    linarith
  have hε₀e : ε₀ * E⁻¹ ≤ ε₀ := mul_le_of_le_one_right hε₀0.le
    (inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity)))
  obtain ⟨t1, t2, t3⟩ := threshold_spec hΛ
  refine ⟨{
    ε := ε₀ * E⁻¹
    θ := θ
    κ := 0
    cQ := θ / 2
    τ₀ := _
    e := fun τ j => ε₀ * ((1 + C₁ * τ) ^ j)⁻¹
    k := fun τ j => (1 + C₁ * τ) ^ j * (L ^ 2 + C₁ * τ * j) * ε₀
    ε_pos := by positivity
    θ_nonneg := hθ0.le
    κ_nonneg := le_rfl
    cQ_pos := by positivity
    τ₀_pos := t1
    τ₀_le_one := t2
    τ₀_le := t3
    κ_le := ha
    terminal := fun τ => ⟨by simpa using hε₀0.le, by simp; nlinarith⟩
    level := fun τ j h hj => ⟨?_, ?_⟩
    regime := Or.inl ⟨rfl, hβ, ?_, fun τ j h hj => ⟨?_, ?_, ?_, ?_⟩⟩ }⟩
  · have := one_add_mul_pow_le_exp hC₁0.le h hj
    have h1 : 0 < (1 + C₁ * τ) ^ j := pow_pos (by nlinarith [hq τ h]) j
    gcongr
  · have := hk τ j h hj
    linarith
  · nlinarith
  · have := hq τ h
    positivity
  · have h1 : (1 + C₁ * τ) ≠ 0 := by have := hq τ h; positivity
    rw [← hC₁, pow_succ]
    field_simp
  · have h1 := hq τ h
    have h2 : ((1 + C₁ * τ) ^ (j + 1))⁻¹ ≤ (1 + C₁ * τ) ^ (j + 1) :=
      (inv_le_one_of_one_le₀ (one_le_pow₀ h1)).trans (one_le_pow₀ h1)
    have h3 : C₁ * τ * (ε₀ * ((1 + C₁ * τ) ^ (j + 1))⁻¹)
        ≤ C₁ * τ * (ε₀ * (1 + C₁ * τ) ^ (j + 1)) := by gcongr
    refine (add_le_add_right h3 _).trans (le_of_eq ?_)
    push_cast
    ring
  · have h1 := hq τ h
    have hj' : (j : ℝ) * τ ≤ T := by push_cast at hj; nlinarith
    have h2 := hk τ j h hj'
    have h3 : ε₀ * ((1 + C₁ * τ) ^ (j + 1))⁻¹ ≤ ε₀ :=
      mul_le_of_le_one_right hε₀0.le (inv_le_one_of_one_le₀ (one_le_pow₀ h1))
    have h4 : C₁ * ((1 + C₁ * τ) ^ j * (L ^ 2 + C₁ * τ * j) * ε₀
        + ε₀ * ((1 + C₁ * τ) ^ (j + 1))⁻¹) ≤ C₁ * (CK * ε₀ + ε₀) := by gcongr
    linarith

/-- The constants for `γ > 0` and `a > 0`. -/
theorem nonempty_stepConst_forward (hΛ : 0 ≤ Λ) (hγ : 0 < γ) (ha : 0 < a) :
    Nonempty (StepConst Λ L T β γ a) := by
  set C₂ := 6 * Λ + 2 with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set C₃ := C₂ + 1 with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  set E := Real.exp (C₃ * T)
  have hE : 0 < E := Real.exp_pos _
  set ε₀ := min (a / (2 * (L ^ 2 + 1))) (γ / (8 * C₂)) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have b1 : ε₀ * L ^ 2 ≤ a / 2 := by
    have := min_le_left (a / (2 * (L ^ 2 + 1))) (γ / (8 * C₂))
    rw [← hε₀, le_div_iff₀ (by positivity)] at this
    nlinarith
  have b2 : C₂ * ε₀ ≤ γ / 8 := by
    have := min_le_right (a / (2 * (L ^ 2 + 1))) (γ / (8 * C₂))
    rw [← hε₀, le_div_iff₀ (by positivity)] at this
    linarith
  set ε := ε₀ * E⁻¹
  have hε : 0 < ε := by positivity
  set l := Real.sqrt Λ
  have hl : 0 ≤ l := Real.sqrt_nonneg _
  set r := Real.sqrt (γ * ε / (32 * (Λ + 1)))
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = γ * ε / (32 * (Λ + 1)) := Real.sq_sqrt (by positivity)
  set κ := min (a / 2) (min (γ / (16 * (l + 1))) r) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (lt_min (by positivity) hr)
  have k1 : κ ≤ a / 2 := min_le_left _ _
  have k2 : 2 * κ * l ≤ γ / 8 := by
    have := (min_le_right (a / 2) _).trans (min_le_left (γ / (16 * (l + 1))) r)
    rw [← hκ, le_div_iff₀ (by positivity)] at this
    nlinarith
  have k3 : 4 * κ ^ 2 * Λ ≤ γ / 8 * ε := by
    have h1 : κ ≤ r := (min_le_right (a / 2) _).trans (min_le_right (γ / (16 * (l + 1))) r)
    have h2 : κ ^ 2 ≤ γ * ε / (32 * (Λ + 1)) := by rw [← hr2]; gcongr
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [sq_nonneg κ]
  have hq : ∀ τ : ℝ, 0 < τ → 1 ≤ 1 + C₃ * τ := fun τ h => by nlinarith
  have hlev : ∀ τ (j : ℕ), 0 < τ → j * τ ≤ T → ε ≤ ε₀ * ((1 + C₃ * τ) ^ j)⁻¹ := fun τ j h hj => by
    have := one_add_mul_pow_le_exp hC₃0.le h hj
    have h1 : 0 < (1 + C₃ * τ) ^ j := pow_pos (by nlinarith [hq τ h]) j
    simp only [ε]
    gcongr
  obtain ⟨t1, t2, t3⟩ := threshold_spec hΛ
  refine ⟨{
    ε := ε
    θ := 0
    κ := κ
    cQ := κ
    τ₀ := _
    e := fun τ j => ε₀ * ((1 + C₃ * τ) ^ j)⁻¹
    k := fun _ _ => -κ
    ε_pos := hε
    θ_nonneg := le_rfl
    κ_nonneg := hκ0.le
    cQ_pos := hκ0
    τ₀_pos := t1
    τ₀_le_one := t2
    τ₀_le := t3
    κ_le := by linarith
    terminal := fun τ => ⟨by simpa using hε₀0.le, by simp; linarith⟩
    level := fun τ j h hj => ⟨hlev τ j h hj, by simp⟩
    regime := Or.inr ⟨hκ0, rfl, fun τ j h hj => ⟨rfl, rfl, ?_, ?_⟩⟩ }⟩
  · have h1 : (1 + C₃ * τ) ≠ 0 := by have := hq τ h; positivity
    rw [← hC₂, ← hC₃, pow_succ]
    field_simp
  · have h1 := hlev τ (j + 1) h hj
    have h2 : 4 * κ ^ 2 * Λ / (ε₀ * ((1 + C₃ * τ) ^ (j + 1))⁻¹) ≤ γ / 8 := by
      rw [div_le_iff₀ (hε.trans_le h1)]
      exact k3.trans (by gcongr)
    have h3 : C₂ * (ε₀ * ((1 + C₃ * τ) ^ (j + 1))⁻¹) ≤ C₂ * ε₀ := by
      gcongr
      exact mul_le_of_le_one_right hε₀0.le (inv_le_one_of_one_le₀ (one_le_pow₀ (hq τ h)))
    linarith

/-- **Constants closing the field invariant exist** when `β > 0`, or `γ > 0` and `a > 0`. They
depend only on `Λ, L, T, β, γ, a`. -/
theorem nonempty_stepConst (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (ha : 0 ≤ a)
    (hreg : 0 < β ∨ (0 < γ ∧ 0 < a)) : Nonempty (StepConst Λ L T β γ a) := by
  rcases hreg with h | ⟨h1, h2⟩
  · exact nonempty_stepConst_backward hΛ hT h ha
  · exact nonempty_stepConst_forward hΛ h1 h2

end Exist

end APosteriori.OneStep
