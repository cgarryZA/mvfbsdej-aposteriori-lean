/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.BenchmarkInventory
import Dissertation.Aposteriori.BenchmarkMonotone

/-!
# Assumption 2.5 for the mean-field inventory benchmark (Appendix D.2)

For the inventory benchmark at `G = 1` and `n = m`, the diffusion and jump coefficients are
constant, so `δσ = δh = 0`. Along two law-consistent inputs the mean differences are
`x̄ = 𝔼 δX` and `ȳ = 𝔼 δY`, and

`δb = −κ δX − ā x̄ − R⁻¹ δY`, `−δf = κ δY + ā ȳ − Q (δX − x̄) − Q̄ x̄`.

In the pairing `⟨δb, δY⟩ + ⟨−δf, δX⟩` the `κ`-terms cancel pointwise, and the `ā`-terms
`ā (⟨ȳ, δX⟩ − ⟨x̄, δY⟩)` cancel in expectation: the backward mean term is the adjoint of the
forward crowding term. With `𝔼|V|² = 𝔼|V − 𝔼 V|² + |𝔼 V|²` the rest evaluates to

`𝔼[⟨δb, δY⟩ + ⟨−δf, δX⟩] = −Q 𝔼|δX − x̄|² − R⁻¹ 𝔼|δY − ȳ|² − Q̄ |x̄|² − R⁻¹ |ȳ|²`,

and the terminal pairing is `𝔼⟨δg, δX⟩ = Q_T 𝔼|δX − x̄|² + Q̄_T |x̄|²`. Hence for `R ≥ 0`
(`R⁻¹ ≥ 0`) the interior inequality (2.7) holds with `β₁ = 0`, `β₂ = min(Q, Q̄)`, and the terminal
inequality with `α = min(Q_T, Q̄_T)`, whatever the signs of the other costs. The additive noise
leaves no `δZ, δU` in the pairing, so the inequality is taken with `β₁ = 0`; at `n = m` the
constants `(α, 0, β₂)` are admissible as soon as `Q, Q̄, Q_T, Q̄_T > 0`. At `Q = 1`, `Q̄ = 4/5`,
`Q_T = 9/10`, `Q̄_T = 7/10` they are `β₂ = 4/5` and `α = 7/10`.

Without the adjoint term `−ā m_Y(μ)` in the driver, the pairing at the deterministic inputs
`δX = x v`, `δY = y v` with `|v| = 1` is `−Q̄ x² − ā x y − R⁻¹ y²`. At `x = −ā`, `y = 2 Q̄` it is
`Q̄ (ā² − 4 Q̄ R⁻¹)`, so for `R, Q̄ > 0` and `ā² ≥ 4 Q̄ R⁻¹` the inequality (2.7) with `G = 1`
fails for all `β₁, β₂ ≥ 0` with `β₁ + β₂ > 0`.

## Main definitions

* `inventoryCoeffsNoAdjoint` — the inventory benchmark without the mean-field adjoint term.

## Main statements

* `integral_norm_sub_integral_sq` — `𝔼|V − 𝔼 V|² = 𝔼|V|² − |𝔼 V|²`.
* `interiorPairing_inventory`, `integral_interiorPairing_inventory` — the interior pairing.
* `integral_dissipation_inventory` — the expected dissipation at `β₁ = 0`.
* `diagonalMonotone_inventory` — (2.7) with `β₁ = 0` and `β₂ = min(Q, Q̄)`.
* `integral_inner_inventory_g`, `terminalMonotone_inventory` — the terminal half with
  `α = min(Q_T, Q̄_T)`.
* `constants_inventory` — the constants are admissible.
* `assumption25_inventory` — Appendix D.2: Assumption 2.5 holds for the inventory benchmark.
* `assumption25_inventory_reported` — the same at the reported costs, `α = 7/10`, `β₂ = 4/5`.
* `interiorPairing_inventoryNoAdjoint`,
  `exists_lt_integral_interiorPairing_inventoryNoAdjoint`,
  `not_diagonalMonotone_inventoryNoAdjoint` — without the adjoint term (2.7) fails.
-/

open MeasureTheory Filter Dissertation.Law Dissertation.WellPosedness
  Dissertation.WellPosedness.System Dissertation.WellPosedness.Existence

namespace Dissertation.Aposteriori

/-! ### `𝔼|V − 𝔼 V|² = 𝔼|V|² − |𝔼 V|²` -/

section Variance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **`𝔼|V − 𝔼 V|² = 𝔼|V|² − |𝔼 V|²`** for a square-integrable `V` with values in a real Hilbert
space. -/
theorem integral_norm_sub_integral_sq {V : Ω → H} (hV : MemLp V 2 P) :
    ∫ ω, ‖V ω - ∫ ω', V ω' ∂P‖ ^ 2 ∂P = ∫ ω, ‖V ω‖ ^ 2 ∂P - ‖∫ ω, V ω ∂P‖ ^ 2 := by
  set c := ∫ ω, V ω ∂P
  have hi : Integrable V P := hV.integrable one_le_two
  have hsq : Integrable (fun ω => ‖V ω‖ ^ 2) P := hV.integrable_norm_pow two_ne_zero
  have hin : Integrable (fun ω => inner ℝ c (V ω)) P := hi.const_inner c
  have hexp : ∀ ω, ‖V ω - c‖ ^ 2 = ‖V ω‖ ^ 2 - 2 * inner ℝ c (V ω) + ‖c‖ ^ 2 := fun ω => by
    rw [norm_sub_sq_real, real_inner_comm]
  simp_rw [hexp]
  have h1 : Integrable (fun ω => ‖V ω‖ ^ 2 - 2 * inner ℝ c (V ω)) P := hsq.sub (hin.const_mul 2)
  rw [integral_add h1 (integrable_const _), integral_sub hsq (hin.const_mul 2),
    integral_const_mul, integral_inner hi, real_inner_self_eq_norm_sq, integral_const,
    probReal_univ, one_smul]
  ring

end Variance

/-! ### The interior pairing -/

section Interior

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n d : ℕ}
  {κ abar R Q Qbar QT QbarT : ℝ} {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

/-- **The interior pairing of the inventory benchmark at `G = 1`**, pointwise: with
`δm_X, δm_Y` the differences of the state and value means,
`⟨δb, δY⟩ + ⟨−δf, δX⟩ = ā (⟨δm_Y, δX⟩ − ⟨δm_X, δY⟩) − R⁻¹ |δY|² − Q |δX|²
  + (Q − Q̄) ⟨δm_X, δX⟩`,
the `Z` and `U` channels contributing nothing. -/
theorem interiorPairing_inventory (t : ℝ) (θ θ' : TupleH ν n n d)
    (μ μ' : P2 (TupleH ν n n d)) :
    interiorPairing (GX (1 : Matrix (Fin n) (Fin n) ℝ)) (GZ 1) (GU 1 ν)
        (diagDiff (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) t θ θ' μ μ')
      = abar * (inner ℝ ((tupleMean μ).2.1 - (tupleMean μ').2.1) (θ.1 - θ'.1)
          - inner ℝ ((tupleMean μ).1 - (tupleMean μ').1) (θ.2.1 - θ'.2.1))
        - R⁻¹ * ‖θ.2.1 - θ'.2.1‖ ^ 2 - Q * ‖θ.1 - θ'.1‖ ^ 2
        + (Q - Qbar) * inner ℝ ((tupleMean μ).1 - (tupleMean μ').1) (θ.1 - θ'.1) := by
  simp only [interiorPairing, diagDiff, inventoryCoeffs, GX_one, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, sub_self, inner_zero_left, add_zero]
  have eb : -(κ • θ.1) - abar • (tupleMean μ).1 - R⁻¹ • θ.2.1
      - (-(κ • θ'.1) - abar • (tupleMean μ').1 - R⁻¹ • θ'.2.1)
      = -(κ • (θ.1 - θ'.1)) - abar • ((tupleMean μ).1 - (tupleMean μ').1)
        - R⁻¹ • (θ.2.1 - θ'.2.1) := by
    module
  have ef : -(κ • θ.2.1) - abar • (tupleMean μ).2.1 + Q • (θ.1 - (tupleMean μ).1)
        + Qbar • (tupleMean μ).1
      - (-(κ • θ'.2.1) - abar • (tupleMean μ').2.1 + Q • (θ'.1 - (tupleMean μ').1)
        + Qbar • (tupleMean μ').1)
      = -(κ • (θ.2.1 - θ'.2.1)) - abar • ((tupleMean μ).2.1 - (tupleMean μ').2.1)
        + Q • (θ.1 - θ'.1) + (Qbar - Q) • ((tupleMean μ).1 - (tupleMean μ').1) := by
    module
  rw [eb, ef]
  generalize θ.1 - θ'.1 = δX
  generalize θ.2.1 - θ'.2.1 = δY
  generalize (tupleMean μ).1 - (tupleMean μ').1 = δmX
  generalize (tupleMean μ).2.1 - (tupleMean μ').2.1 = δmY
  simp only [inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm δY δX]
  ring

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Appendix D.2: the expected interior pairing of the inventory benchmark at `G = 1`.** For
square-integrable random tuples `Θ, Θ'` with laws `μ, μ'`, `x̄ = 𝔼 δX` and `ȳ = 𝔼 δY`,
`𝔼[⟨δb, δY⟩ + ⟨−δf, δX⟩] = −Q 𝔼|δX − x̄|² − R⁻¹ 𝔼|δY − ȳ|² − Q̄ |x̄|² − R⁻¹ |ȳ|²`. -/
theorem integral_interiorPairing_inventory {Θ Θ' : Ω → TupleH ν n n d} (hΘ : MemLp Θ 2 P)
    (hΘ' : MemLp Θ' 2 P) (t : ℝ) :
    ∫ ω, interiorPairing (GX (1 : Matrix (Fin n) (Fin n) ℝ)) (GZ 1) (GU 1 ν)
        (diagDiff (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) t (Θ ω) (Θ' ω)
          (lawP2 P Θ) (lawP2 P Θ')) ∂P
      = -Q * ∫ ω, ‖(Θ ω).1 - (Θ' ω).1 - ∫ ω', ((Θ ω').1 - (Θ' ω').1) ∂P‖ ^ 2 ∂P
        - R⁻¹ * ∫ ω, ‖(Θ ω).2.1 - (Θ' ω).2.1 - ∫ ω', ((Θ ω').2.1 - (Θ' ω').2.1) ∂P‖ ^ 2 ∂P
        - Qbar * ‖∫ ω, ((Θ ω).1 - (Θ' ω).1) ∂P‖ ^ 2
        - R⁻¹ * ‖∫ ω, ((Θ ω).2.1 - (Θ' ω).2.1) ∂P‖ ^ 2 := by
  have hd : MemLp (fun ω => Θ ω - Θ' ω) 2 P := hΘ.sub hΘ'
  have hdi : Integrable (fun ω => Θ ω - Θ' ω) P := hd.integrable one_le_two
  have hX : MemLp (fun ω => (Θ ω).1 - (Θ' ω).1) 2 P := hd.fst
  have hY : MemLp (fun ω => (Θ ω).2.1 - (Θ' ω).2.1) 2 P := hd.snd.fst
  have iX : Integrable (fun ω => (Θ ω).1 - (Θ' ω).1) P := hX.integrable one_le_two
  have iY : Integrable (fun ω => (Θ ω).2.1 - (Θ' ω).2.1) P := hY.integrable one_le_two
  have hmX : (tupleMean (lawP2 P Θ)).1 - (tupleMean (lawP2 P Θ')).1
      = ∫ ω, ((Θ ω).1 - (Θ' ω).1) ∂P := by
    rw [tupleMean_lawP2 hΘ, tupleMean_lawP2 hΘ', ← Prod.fst_sub,
      ← integral_sub (hΘ.integrable one_le_two) (hΘ'.integrable one_le_two), fst_integral hdi]
    rfl
  have hmY : (tupleMean (lawP2 P Θ)).2.1 - (tupleMean (lawP2 P Θ')).2.1
      = ∫ ω, ((Θ ω).2.1 - (Θ' ω).2.1) ∂P := by
    rw [tupleMean_lawP2 hΘ, tupleMean_lawP2 hΘ', ← Prod.fst_sub, ← Prod.snd_sub,
      ← integral_sub (hΘ.integrable one_le_two) (hΘ'.integrable one_le_two), snd_integral hdi,
      fst_integral hdi.snd]
    rfl
  rw [integral_norm_sub_integral_sq hX, integral_norm_sub_integral_sq hY]
  simp_rw [interiorPairing_inventory, hmX, hmY]
  set xbar := ∫ ω, ((Θ ω).1 - (Θ' ω).1) ∂P with hxbar
  set ybar := ∫ ω, ((Θ ω).2.1 - (Θ' ω).2.1) ∂P with hybar
  have i1 : Integrable (fun ω => abar * (inner ℝ ybar ((Θ ω).1 - (Θ' ω).1)
      - inner ℝ xbar ((Θ ω).2.1 - (Θ' ω).2.1))) P :=
    ((iX.const_inner ybar).sub (iY.const_inner xbar)).const_mul abar
  have i2 : Integrable (fun ω => R⁻¹ * ‖(Θ ω).2.1 - (Θ' ω).2.1‖ ^ 2) P :=
    (hY.integrable_norm_pow two_ne_zero).const_mul _
  have i3 : Integrable (fun ω => Q * ‖(Θ ω).1 - (Θ' ω).1‖ ^ 2) P :=
    (hX.integrable_norm_pow two_ne_zero).const_mul _
  have i4 : Integrable (fun ω => (Q - Qbar) * inner ℝ xbar ((Θ ω).1 - (Θ' ω).1)) P :=
    (iX.const_inner xbar).const_mul _
  have i12 : Integrable (fun ω => abar * (inner ℝ ybar ((Θ ω).1 - (Θ' ω).1)
      - inner ℝ xbar ((Θ ω).2.1 - (Θ' ω).2.1)) - R⁻¹ * ‖(Θ ω).2.1 - (Θ' ω).2.1‖ ^ 2) P :=
    i1.sub i2
  have i123 : Integrable (fun ω => abar * (inner ℝ ybar ((Θ ω).1 - (Θ' ω).1)
      - inner ℝ xbar ((Θ ω).2.1 - (Θ' ω).2.1)) - R⁻¹ * ‖(Θ ω).2.1 - (Θ' ω).2.1‖ ^ 2
      - Q * ‖(Θ ω).1 - (Θ' ω).1‖ ^ 2) P :=
    i12.sub i3
  rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub (iX.const_inner _) (iY.const_inner _), integral_inner iX, integral_inner iY,
    integral_inner iX, ← hxbar, ← hybar, real_inner_comm xbar ybar, real_inner_self_eq_norm_sq]
  ring

/-- The expected dissipation of the inventory benchmark at `G = 1` and `β₁ = 0` is
`−β₂ 𝔼|δX|²`. -/
theorem integral_dissipation_inventory {Θ Θ' : Ω → TupleH ν n n d} (t b : ℝ) :
    ∫ ω, dissipation (GX (1 : Matrix (Fin n) (Fin n) ℝ)) (GZ 1) (GU 1 ν) 0 b
        (diagDiff (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) t (Θ ω) (Θ' ω)
          (lawP2 P Θ) (lawP2 P Θ')) ∂P
      = -b * ∫ ω, ‖(Θ ω).1 - (Θ' ω).1‖ ^ 2 ∂P := by
  simp only [dissipation, diagDiff, GX_one, ContinuousLinearMap.id_apply, neg_zero, zero_mul,
    zero_sub, ← neg_mul]
  exact integral_const_mul _ _

/-- **(2.7) for the inventory benchmark**, with `G = 1`, `β₁ = 0` and `β₂ = min(Q, Q̄)`, for
`R ≥ 0` and any `κ, ā, Q, Q̄`:
`𝔼[⟨δb, δY⟩ + ⟨−δf, δX⟩] ≤ −min(Q, Q̄) 𝔼|δX|²`. -/
theorem diagonalMonotone_inventory {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}
    (hR : 0 ≤ R) :
    DiagonalMonotone ℱ P T (1 : Matrix (Fin n) (Fin n) ℝ) 0 (min Q Qbar)
      (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) := by
  refine Eventually.of_forall fun t Θ Θ' _ _ hΘ hΘ' => ?_
  have hd : MemLp (fun ω => Θ ω - Θ' ω) 2 P := hΘ.sub hΘ'
  have hX : MemLp (fun ω => (Θ ω).1 - (Θ' ω).1) 2 P := hd.fst
  have hvar := integral_norm_sub_integral_sq hX
  rw [integral_interiorPairing_inventory hΘ hΘ' t, integral_dissipation_inventory t]
  have hV : 0 ≤ ∫ ω, ‖(Θ ω).1 - (Θ' ω).1 - ∫ ω', ((Θ ω').1 - (Θ' ω').1) ∂P‖ ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  have hW : 0 ≤ ∫ ω, ‖(Θ ω).2.1 - (Θ' ω).2.1 - ∫ ω', ((Θ ω').2.1 - (Θ' ω').2.1) ∂P‖ ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  generalize ∫ ω, ‖(Θ ω).1 - (Θ' ω).1 - ∫ ω', ((Θ ω').1 - (Θ' ω').1) ∂P‖ ^ 2 ∂P = V
    at hV hvar ⊢
  generalize ∫ ω, ‖(Θ ω).2.1 - (Θ' ω).2.1 - ∫ ω', ((Θ ω').2.1 - (Θ' ω').2.1) ∂P‖ ^ 2 ∂P = W
    at hW ⊢
  generalize ∫ ω, ‖(Θ ω).1 - (Θ' ω).1‖ ^ 2 ∂P = S at hvar ⊢
  generalize ‖∫ ω, ((Θ ω).1 - (Θ' ω).1) ∂P‖ = a at hvar ⊢
  generalize ‖∫ ω, ((Θ ω).2.1 - (Θ' ω).2.1) ∂P‖ = c
  have hRi : 0 ≤ R⁻¹ := inv_nonneg.mpr hR
  have p1 := mul_nonneg (sub_nonneg.mpr (min_le_left Q Qbar)) hV
  have p2 := mul_nonneg (sub_nonneg.mpr (min_le_right Q Qbar)) (sq_nonneg a)
  have p3 := mul_nonneg hRi hW
  have p4 := mul_nonneg hRi (sq_nonneg c)
  have e : -min Q Qbar * S = -min Q Qbar * V - min Q Qbar * a ^ 2 := by rw [hvar]; ring
  rw [e]
  nlinarith

end Interior

/-! ### The terminal half -/

section Terminal

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n d : ℕ}
  {κ abar R Q Qbar QT QbarT : ℝ} {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Appendix D.2: the expected terminal pairing of the inventory benchmark.** For
square-integrable random vectors `ξ, ξ'` with laws `ρ, ρ'` and `x̄ = 𝔼(ξ − ξ')`,
`𝔼⟨g(ξ, ρ) − g(ξ', ρ'), ξ − ξ'⟩ = Q_T 𝔼|ξ − ξ' − x̄|² + Q̄_T |x̄|²`. -/
theorem integral_inner_inventory_g {ξ ξ' : Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemLp ξ 2 P)
    (hξ' : MemLp ξ' 2 P) :
    ∫ ω, inner ℝ ((inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).g (ξ ω) (lawP2 P ξ)
        - (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).g (ξ' ω) (lawP2 P ξ'))
        (ξ ω - ξ' ω) ∂P
      = QT * ∫ ω, ‖ξ ω - ξ' ω - ∫ ω', (ξ ω' - ξ' ω') ∂P‖ ^ 2 ∂P
        + QbarT * ‖∫ ω, (ξ ω - ξ' ω) ∂P‖ ^ 2 := by
  have hd : MemLp (fun ω => ξ ω - ξ' ω) 2 P := hξ.sub hξ'
  have hdi : Integrable (fun ω => ξ ω - ξ' ω) P := hd.integrable one_le_two
  have hmean : barycentre (lawP2 P ξ) - barycentre (lawP2 P ξ') = ∫ ω, (ξ ω - ξ' ω) ∂P := by
    rw [barycentre_lawP2 hξ, barycentre_lawP2 hξ',
      integral_sub (hξ.integrable one_le_two) (hξ'.integrable one_le_two)]
  have hpt : ∀ ω, inner ℝ ((inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).g (ξ ω) (lawP2 P ξ)
        - (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).g (ξ' ω) (lawP2 P ξ'))
        (ξ ω - ξ' ω)
      = QT * ‖ξ ω - ξ' ω‖ ^ 2
        + (QbarT - QT) * inner ℝ (∫ ω, (ξ ω - ξ' ω) ∂P) (ξ ω - ξ' ω) := fun ω => by
    have e : QT • (ξ ω - barycentre (lawP2 P ξ)) + QbarT • barycentre (lawP2 P ξ)
        - (QT • (ξ' ω - barycentre (lawP2 P ξ')) + QbarT • barycentre (lawP2 P ξ'))
        = QT • (ξ ω - ξ' ω)
          + (QbarT - QT) • (barycentre (lawP2 P ξ) - barycentre (lawP2 P ξ')) := by
      module
    simp only [inventoryCoeffs, e, hmean, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  simp_rw [hpt]
  rw [integral_norm_sub_integral_sq hd,
    integral_add ((hd.integrable_norm_pow two_ne_zero).const_mul _)
      ((hdi.const_inner _).const_mul _),
    integral_const_mul, integral_const_mul, integral_inner hdi, real_inner_self_eq_norm_sq]
  ring

/-- **Assumption 2.5, terminal, for the inventory benchmark**, with `G = 1` and
`α = min(Q_T, Q̄_T)`, for any `Q_T, Q̄_T`: `min(Q_T, Q̄_T) 𝔼|δX_T|² ≤ 𝔼⟨δg_T, δX_T⟩`. -/
theorem terminalMonotone_inventory {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ} :
    TerminalMonotone ℱ P T (1 : Matrix (Fin n) (Fin n) ℝ) (min QT QbarT)
      (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).g := by
  intro ξ ξ' _ _ hξ hξ'
  have hd : MemLp (fun ω => ξ ω - ξ' ω) 2 P := hξ.sub hξ'
  have hvar := integral_norm_sub_integral_sq hd
  simp only [GX_one, ContinuousLinearMap.id_apply]
  rw [integral_inner_inventory_g hξ hξ']
  have hV : 0 ≤ ∫ ω, ‖ξ ω - ξ' ω - ∫ ω', (ξ ω' - ξ' ω') ∂P‖ ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  generalize ∫ ω, ‖ξ ω - ξ' ω - ∫ ω', (ξ ω' - ξ' ω') ∂P‖ ^ 2 ∂P = V at hV hvar ⊢
  generalize ∫ ω, ‖ξ ω - ξ' ω‖ ^ 2 ∂P = S at hvar ⊢
  generalize ‖∫ ω, (ξ ω - ξ' ω) ∂P‖ = a at hvar ⊢
  have p1 := mul_nonneg (sub_nonneg.mpr (min_le_left QT QbarT)) hV
  have p2 := mul_nonneg (sub_nonneg.mpr (min_le_right QT QbarT)) (sq_nonneg a)
  have e : min QT QbarT * S = min QT QbarT * V + min QT QbarT * a ^ 2 := by rw [hvar]; ring
  rw [e]
  nlinarith

end Terminal

/-! ### Appendix D.2 -/

section AppendixD2

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n d : ℕ} {κ abar R Q Qbar QT QbarT : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The inventory benchmark's constants are admissible**: at `n = m`, with
`Q, Q̄, Q_T, Q̄_T > 0`, the pattern `(min(Q_T, Q̄_T), 0, min(Q, Q̄))` meets the conditions of
Assumption 2.5. -/
theorem constants_inventory (hQ : 0 < Q) (hQbar : 0 < Qbar) (hQT : 0 < QT) (hQbarT : 0 < QbarT) :
    Constants n n (min QT QbarT) 0 (min Q Qbar) :=
  Constants.square (lt_min hQT hQbarT).le le_rfl (lt_min hQ hQbar).le
    (by rw [add_zero]; exact lt_min hQT hQbarT) (by rw [zero_add]; exact lt_min hQ hQbar)

/-- **Appendix D.2: Assumption 2.5 holds for the inventory benchmark.** For `R ≥ 0` and
`Q, Q̄, Q_T, Q̄_T > 0`, with `G = 1`, the constants
`(α, β₁, β₂) = (min(Q_T, Q̄_T), 0, min(Q, Q̄))` are admissible, and the interior and terminal
inequalities of Assumption 2.5 hold with them along the diagonal. -/
theorem assumption25_inventory {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ} (hR : 0 ≤ R)
    (hQ : 0 < Q) (hQbar : 0 < Qbar) (hQT : 0 < QT) (hQbarT : 0 < QbarT) :
    Constants n n (min QT QbarT) 0 (min Q Qbar)
      ∧ DiagonalMonotone ℱ P T (1 : Matrix (Fin n) (Fin n) ℝ) 0 (min Q Qbar)
          (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀)
      ∧ TerminalMonotone ℱ P T (1 : Matrix (Fin n) (Fin n) ℝ) (min QT QbarT)
          (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).g :=
  ⟨constants_inventory hQ hQbar hQT hQbarT, diagonalMonotone_inventory hR,
    terminalMonotone_inventory⟩

/-- **The reported constants of Appendix D.2.** At `Q = 1`, `Q̄ = 4/5`, `Q_T = 9/10`,
`Q̄_T = 7/10`, for any `κ, ā` and `R ≥ 0`, Assumption 2.5 holds for the inventory benchmark with
`G = 1`, `α = 7/10`, `β₁ = 0` and `β₂ = 4/5`. -/
theorem assumption25_inventory_reported {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}
    (hR : 0 ≤ R) :
    Constants n n (7 / 10) 0 (4 / 5)
      ∧ DiagonalMonotone ℱ P T (1 : Matrix (Fin n) (Fin n) ℝ) 0 (4 / 5)
          (inventoryCoeffs ν κ abar R 1 (4 / 5) (9 / 10) (7 / 10) σ₀ h₀)
      ∧ TerminalMonotone ℱ P T (1 : Matrix (Fin n) (Fin n) ℝ) (7 / 10)
          (inventoryCoeffs ν κ abar R 1 (4 / 5) (9 / 10) (7 / 10) σ₀ h₀).g := by
  have h := assumption25_inventory (ℱ := ℱ) (P := P) (T := T) (ν := ν) (n := n) (κ := κ)
    (abar := abar) (σ₀ := σ₀) (h₀ := h₀) hR one_pos (by norm_num : (0 : ℝ) < 4 / 5)
    (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num : (0 : ℝ) < 7 / 10)
  rwa [show min (1 : ℝ) (4 / 5) = 4 / 5 by norm_num,
    show min (9 / 10 : ℝ) (7 / 10) = 7 / 10 by norm_num] at h

end AppendixD2

/-! ### Without the mean-field adjoint term -/

section NoAdjoint

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) {n d : ℕ}
  (κ abar R Q Qbar QT QbarT : ℝ) (σ₀ : EuclideanSpace ℝ (Fin n × Fin d))
  (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)

/-- **The inventory benchmark without the mean-field adjoint term**: the coefficients of
`inventoryCoeffs` with the driver `f = −κ y + Q (x − m_X(μ)) + Q̄ m_X(μ)`, which lacks the term
`−ā m_Y(μ)`. -/
noncomputable def inventoryCoeffsNoAdjoint : Coeffs ν n n d where
  b _ θ μ := -(κ • θ.1) - abar • (tupleMean μ).1 - R⁻¹ • θ.2.1
  σ _ _ _ := σ₀
  h _ _ _ := h₀
  f _ θ μ := -(κ • θ.2.1) + Q • (θ.1 - (tupleMean μ).1) + Qbar • (tupleMean μ).1
  g x ρ := QT • (x - barycentre ρ) + QbarT • barycentre ρ

variable {ν κ abar R Q Qbar QT QbarT σ₀ h₀}

/-- **The interior pairing without the adjoint term at `G = 1`**, pointwise: with `δm_X` the
difference of the state means,
`⟨δb, δY⟩ + ⟨−δf, δX⟩ = −ā ⟨δm_X, δY⟩ − R⁻¹ |δY|² − Q |δX|² + (Q − Q̄) ⟨δm_X, δX⟩`. -/
theorem interiorPairing_inventoryNoAdjoint (t : ℝ) (θ θ' : TupleH ν n n d)
    (μ μ' : P2 (TupleH ν n n d)) :
    interiorPairing (GX (1 : Matrix (Fin n) (Fin n) ℝ)) (GZ 1) (GU 1 ν)
        (diagDiff (inventoryCoeffsNoAdjoint ν κ abar R Q Qbar QT QbarT σ₀ h₀) t θ θ' μ μ')
      = -(abar * inner ℝ ((tupleMean μ).1 - (tupleMean μ').1) (θ.2.1 - θ'.2.1))
        - R⁻¹ * ‖θ.2.1 - θ'.2.1‖ ^ 2 - Q * ‖θ.1 - θ'.1‖ ^ 2
        + (Q - Qbar) * inner ℝ ((tupleMean μ).1 - (tupleMean μ').1) (θ.1 - θ'.1) := by
  simp only [interiorPairing, diagDiff, inventoryCoeffsNoAdjoint, GX_one,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, sub_self, inner_zero_left,
    add_zero]
  have eb : -(κ • θ.1) - abar • (tupleMean μ).1 - R⁻¹ • θ.2.1
      - (-(κ • θ'.1) - abar • (tupleMean μ').1 - R⁻¹ • θ'.2.1)
      = -(κ • (θ.1 - θ'.1)) - abar • ((tupleMean μ).1 - (tupleMean μ').1)
        - R⁻¹ • (θ.2.1 - θ'.2.1) := by
    module
  have ef : -(κ • θ.2.1) + Q • (θ.1 - (tupleMean μ).1) + Qbar • (tupleMean μ).1
      - (-(κ • θ'.2.1) + Q • (θ'.1 - (tupleMean μ').1) + Qbar • (tupleMean μ').1)
      = -(κ • (θ.2.1 - θ'.2.1)) + Q • (θ.1 - θ'.1)
        + (Qbar - Q) • ((tupleMean μ).1 - (tupleMean μ').1) := by
    module
  rw [eb, ef]
  generalize θ.1 - θ'.1 = δX
  generalize θ.2.1 - θ'.2.1 = δY
  generalize (tupleMean μ).1 - (tupleMean μ').1 = δmX
  simp only [inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm δY δX]
  ring

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Without the adjoint term, (2.7) with `G = 1` fails at every time.** For `n ≥ 1`, `R > 0`,
`Q̄ > 0` and `ā² ≥ 4 Q̄ R⁻¹`, and all `β₁, β₂ ≥ 0` with `β₁ + β₂ > 0`, the deterministic inputs
`Θ = (−ā v, 2 Q̄ v, 0, 0)`, `Θ' = 0`, with `v` a unit vector, have expected pairing
`Q̄ (ā² − 4 Q̄ R⁻¹) ≥ 0` above the expected dissipation `−4 β₁ Q̄² − β₂ ā² < 0`. -/
theorem exists_lt_integral_interiorPairing_inventoryNoAdjoint
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} (hn : 0 < n) (hR : 0 < R) (hQbar : 0 < Qbar)
    (habar : 4 * Qbar * R⁻¹ ≤ abar ^ 2) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hβ : 0 < β₁ + β₂) (t : ℝ) :
    ∃ Θ Θ' : Ω → TupleH ν n n d, StronglyMeasurable[ℱ t] Θ ∧ StronglyMeasurable[ℱ t] Θ'
      ∧ MemLp Θ 2 P ∧ MemLp Θ' 2 P
      ∧ ∫ ω, dissipation (GX (1 : Matrix (Fin n) (Fin n) ℝ)) (GZ 1) (GU 1 ν) β₁ β₂
          (diagDiff (inventoryCoeffsNoAdjoint ν κ abar R Q Qbar QT QbarT σ₀ h₀) t (Θ ω) (Θ' ω)
            (lawP2 P Θ) (lawP2 P Θ')) ∂P
        < ∫ ω, interiorPairing (GX (1 : Matrix (Fin n) (Fin n) ℝ)) (GZ 1) (GU 1 ν)
          (diagDiff (inventoryCoeffsNoAdjoint ν κ abar R Q Qbar QT QbarT σ₀ h₀) t (Θ ω) (Θ' ω)
            (lawP2 P Θ) (lawP2 P Θ')) ∂P := by
  set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1 with hv_def
  have hv : ‖v‖ = 1 := by rw [hv_def]; simp
  set θ : TupleH ν n n d := ((-abar) • v, (2 * Qbar) • v, 0, 0) with hθ
  refine ⟨fun _ => θ, fun _ => 0, stronglyMeasurable_const, stronglyMeasurable_const,
    memLp_const _, memLp_const _, ?_⟩
  simp only [integral_const, probReal_univ, one_smul]
  rw [interiorPairing_inventoryNoAdjoint, tupleMean_lawP2 (memLp_const θ),
    tupleMean_lawP2 (memLp_const 0)]
  simp only [dissipation, diagDiff, GX_one, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, hθ, integral_const, probReal_univ, one_smul, Prod.fst_zero,
    Prod.snd_zero, sub_zero, map_zero, norm_zero, norm_smul, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hv, Real.norm_eq_abs, mul_one, one_pow,
    sq_abs, neg_sq]
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have ha2 : 0 < abar ^ 2 := lt_of_lt_of_le (by positivity) habar
  have hQ2 : 0 < 4 * Qbar ^ 2 := by positivity
  have hpos : 0 < β₁ * (4 * Qbar ^ 2) + β₂ * abar ^ 2 := by
    rcases hβ₁.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hQ2) (mul_nonneg hβ₂ ha2.le)
    · rw [← h, zero_add] at hβ
      rw [← h, zero_mul, zero_add]
      exact mul_pos hβ ha2
  have hnn : 0 ≤ Qbar * (abar ^ 2 - 4 * Qbar * R⁻¹) := mul_nonneg hQbar.le (by linarith)
  nlinarith

/-- **Without the adjoint term, (2.7) with `G = 1` fails.** For a horizon `T > 0`, `n ≥ 1`,
`R > 0`, `Q̄ > 0` and `ā² ≥ 4 Q̄ R⁻¹`, the inventory benchmark without the mean-field adjoint term
satisfies the interior half of Assumption 2.5 with `G = 1` for no `β₁, β₂ ≥ 0` with
`β₁ + β₂ > 0`. -/
theorem not_diagonalMonotone_inventoryNoAdjoint {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    {T : ℝ} (hT : 0 < T) (hn : 0 < n) (hR : 0 < R) (hQbar : 0 < Qbar)
    (habar : 4 * Qbar * R⁻¹ ≤ abar ^ 2) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hβ : 0 < β₁ + β₂) :
    ¬ DiagonalMonotone ℱ P T (1 : Matrix (Fin n) (Fin n) ℝ) β₁ β₂
      (inventoryCoeffsNoAdjoint ν κ abar R Q Qbar QT QbarT σ₀ h₀) := by
  intro h
  have hne : volume.restrict (Set.Icc (0 : ℝ) T) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero, not_le]
    linarith
  haveI := ae_neBot.mpr hne
  obtain ⟨t, ht⟩ := h.exists
  obtain ⟨Θ, Θ', hs, hs', h2, h2', hlt⟩ :=
    exists_lt_integral_interiorPairing_inventoryNoAdjoint (ν := ν) (κ := κ) (Q := Q)
      (QT := QT) (QbarT := QbarT) (σ₀ := σ₀) (h₀ := h₀) (P := P) (ℱ := ℱ) hn hR hQbar habar
      hβ₁ hβ₂ hβ t
  exact absurd (ht Θ Θ' hs hs' h2 h2') (not_le.mpr hlt)

end NoAdjoint

end Dissertation.Aposteriori
