/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OffDiagonalLaw

/-!
# The mean-field inventory benchmark

The mean-field inventory benchmark of §6.2.4 of the a-posteriori paper is the Hamiltonian system
of a linear–quadratic mean-field control problem with additive noise. On
`H = ℝⁿ × ℝⁿ × ℝ^{n×d} × L²(ν; ℝⁿ)`, for `θ = (x, y, z, u)`, a law `μ` on `H` with state and
value means `m_X(μ), m_Y(μ)` and a law `ρ` on `ℝⁿ` with barycentre `𝔟(ρ)`,

`b = −κ x − ā m_X(μ) − R⁻¹ y`, `σ = σ₀`, `h = h₀`,
`f = −κ y − ā m_Y(μ) + Q (x − m_X(μ)) + Q̄ m_X(μ)`,
`g(x, ρ) = Q_T (x − 𝔟(ρ)) + Q̄_T 𝔟(ρ)`,

with scalars `κ, ā, R, Q, Q̄, Q_T, Q̄_T`, a diffusion floor `σ₀ ∈ ℝ^{n×d}` and a jump floor
`h₀ ∈ L²(ν; ℝⁿ)`; the benchmark of the paper is the scalar case `n = d = 1`. The law enters
only through the means, which are `1`-Lipschitz for `W₂`, so Assumption C.1 holds with
`L_μ = |ā| + |Q̄ − Q|` in the interior (`|δb| ≤ |ā| W₂`, `δσ = 0`, `δh = 0`,
`|δf| ≤ (|ā| + |Q̄ − Q|) W₂`) and `L_μ = |Q̄_T − Q_T|` at the terminal time.

## Main definitions

* `inventoryCoeffs` — the coefficients of the inventory benchmark.
* `inventoryLawLip`, `inventoryLawLipT` — the constants `|ā| + |Q̄ − Q|` and `|Q̄_T − Q_T|`.

## Main statements

* `offDiagonalLawLipschitz_inventory`, `terminalOffDiagonalLawLipschitz_inventory` —
  Assumption C.1 for the inventory benchmark.
-/

open MeasureTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) {n d : ℕ}
  (κ abar R Q Qbar QT QbarT : ℝ) (σ₀ : EuclideanSpace ℝ (Fin n × Fin d))
  (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)

/-- **The mean-field inventory benchmark** on `H = ℝⁿ × ℝⁿ × ℝ^{n×d} × L²(ν; ℝⁿ)`: for
`θ = (x, y, z, u)`, a law `μ` on `H` with means `m_X(μ), m_Y(μ)` and a law `ρ` on `ℝⁿ` with
barycentre `𝔟(ρ)`, `b = −κ x − ā m_X(μ) − R⁻¹ y`, `σ = σ₀`, `h = h₀`,
`f = −κ y − ā m_Y(μ) + Q (x − m_X(μ)) + Q̄ m_X(μ)`, `g(x, ρ) = Q_T (x − 𝔟(ρ)) + Q̄_T 𝔟(ρ)`. -/
noncomputable def inventoryCoeffs : Coeffs ν n n d where
  b _ θ μ := -(κ • θ.1) - abar • (tupleMean μ).1 - R⁻¹ • θ.2.1
  σ _ _ _ := σ₀
  h _ _ _ := h₀
  f _ θ μ := -(κ • θ.2.1) - abar • (tupleMean μ).2.1 + Q • (θ.1 - (tupleMean μ).1)
    + Qbar • (tupleMean μ).1
  g x ρ := QT • (x - barycentre ρ) + QbarT • barycentre ρ

/-- The interior law constant of the inventory benchmark, `|ā| + |Q̄ − Q|`. -/
noncomputable def inventoryLawLip : ℝ :=
  |abar| + |Qbar - Q|

/-- The terminal law constant of the inventory benchmark, `|Q̄_T − Q_T|`. -/
noncomputable def inventoryLawLipT : ℝ :=
  |QbarT - QT|

variable {ν κ abar R Q Qbar QT QbarT σ₀ h₀}

theorem inventoryLawLip_nonneg : 0 ≤ inventoryLawLip abar Q Qbar := by
  unfold inventoryLawLip
  positivity

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- The value mean is `1`-Lipschitz for the Hilbert-norm `W₂`:
`|m_Y(μ) − m_Y(μ')| ≤ W₂(μ, μ')`. -/
theorem norm_tupleMean_snd_fst_sub_le (μ μ' : P2 (TupleH ν n n d)) :
    ‖(tupleMean μ).2.1 - (tupleMean μ').2.1‖ ≤ w2H μ μ' := by
  rw [← Prod.fst_sub, ← Prod.snd_sub]
  exact (norm_fst_le _).trans ((norm_snd_le _).trans
    ((norm_le_norm_toL2 _).trans (norm_toL2_tupleMean_sub_le μ μ')))

/-- **Assumption C.1, interior, for the inventory benchmark**, with `L_μ = |ā| + |Q̄ − Q|`: the
diffusion and jump coefficients do not depend on the law,
`|b(θ, μ) − b(θ, ϱ)| ≤ |ā| W₂(μ, ϱ)` and `|f(θ, μ) − f(θ, ϱ)| ≤ (|ā| + |Q̄ − Q|) W₂(μ, ϱ)`. -/
theorem offDiagonalLawLipschitz_inventory (T : ℝ) :
    OffDiagonalLawLipschitz (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T
      (inventoryLawLip abar Q Qbar) where
  b t _ θ μ ϱ := by
    have e : -(κ • θ.1) - abar • (tupleMean μ).1 - R⁻¹ • θ.2.1
        - (-(κ • θ.1) - abar • (tupleMean ϱ).1 - R⁻¹ • θ.2.1)
        = (-abar) • ((tupleMean μ).1 - (tupleMean ϱ).1) := by
      module
    simp only [inventoryCoeffs]
    rw [e, norm_smul, Real.norm_eq_abs, abs_neg]
    calc |abar| * ‖(tupleMean μ).1 - (tupleMean ϱ).1‖ ≤ |abar| * w2H μ ϱ :=
          mul_le_mul_of_nonneg_left (norm_tupleMean_fst_sub_le μ ϱ) (abs_nonneg _)
      _ ≤ inventoryLawLip abar Q Qbar * w2H μ ϱ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (abs_nonneg _)) (w2H_nonneg _ _)
  σ t _ θ μ ϱ := by
    simp only [inventoryCoeffs, sub_self, norm_zero]
    exact mul_nonneg inventoryLawLip_nonneg (w2H_nonneg _ _)
  h t _ θ μ ϱ := by
    simp only [inventoryCoeffs, sub_self, norm_zero]
    exact mul_nonneg inventoryLawLip_nonneg (w2H_nonneg _ _)
  f t _ θ μ ϱ := by
    have e : -(κ • θ.2.1) - abar • (tupleMean μ).2.1 + Q • (θ.1 - (tupleMean μ).1)
          + Qbar • (tupleMean μ).1
        - (-(κ • θ.2.1) - abar • (tupleMean ϱ).2.1 + Q • (θ.1 - (tupleMean ϱ).1)
          + Qbar • (tupleMean ϱ).1)
        = (Qbar - Q) • ((tupleMean μ).1 - (tupleMean ϱ).1)
          - abar • ((tupleMean μ).2.1 - (tupleMean ϱ).2.1) := by
      module
    simp only [inventoryCoeffs]
    rw [e]
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (norm_tupleMean_fst_sub_le μ ϱ) (abs_nonneg (Qbar - Q))
    have h2 := mul_le_mul_of_nonneg_left (norm_tupleMean_snd_fst_sub_le μ ϱ) (abs_nonneg abar)
    unfold inventoryLawLip
    linarith

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **Assumption C.1, terminal, for the inventory benchmark**:
`|g(x, ρ) − g(x, ρ')| ≤ |Q̄_T − Q_T| W₂(ρ, ρ')`. -/
theorem terminalOffDiagonalLawLipschitz_inventory :
    TerminalOffDiagonalLawLipschitz (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).g
      (inventoryLawLipT QT QbarT) := by
  intro x ρ ρ'
  have e : QT • (x - barycentre ρ) + QbarT • barycentre ρ
      - (QT • (x - barycentre ρ') + QbarT • barycentre ρ')
      = (QbarT - QT) • (barycentre ρ - barycentre ρ') := by
    module
  simp only [inventoryCoeffs]
  rw [e, norm_smul, Real.norm_eq_abs, inventoryLawLipT]
  exact mul_le_mul_of_nonneg_left (norm_barycentre_sub_le ρ ρ') (abs_nonneg _)

end APosteriori
