/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkInventory

/-!
# Assumptions 2.2, 2.3 and 6.4 for the mean-field inventory benchmark

The mean-field inventory benchmark of §8.2.4 of the a-posteriori paper has, on
`H = ℝⁿ × ℝⁿ × ℝ^{n×d} × L²(ν; ℝⁿ)`, the coefficients

`b = −κ x − ā m_X(μ) − R⁻¹ y`, `σ = σ₀`, `h = h₀`,
`f = −κ y − ā m_Y(μ) + Q (x − m_X(μ)) + Q̄ m_X(μ)`,
`g(x, ρ) = Q_T (x − 𝔟(ρ)) + Q̄_T 𝔟(ρ)`.

They are time-independent and affine in the tuple and in the means. With `δm_X, δm_Y` the
differences of the state and value means, which are at most `W₂(μ, μ')` for the Hilbert-norm
`W₂`, the differences are

`δb = −κ δX − ā δm_X − R⁻¹ δY`, `δσ = 0`, `δh = 0`,
`δf = −κ δY − ā δm_Y + Q δX + (Q̄ − Q) δm_X`,

so Assumption 2.3 holds at every pair of points and laws with the interior constant

`L = |κ| + |R|⁻¹ + |Q| + 2 |ā| + |Q̄ − Q|`,

and, since `δg = Q_T (x − x') + (Q̄_T − Q_T) (𝔟(ρ) − 𝔟(ρ'))`, with the terminal constant
`L_T = |Q_T| + |Q̄_T − Q_T|`. The origin values are `0, σ₀, h₀, 0`, which gives Assumption 2.2,
the coefficients are continuous, which gives the joint Borel measurability of §2.3, and being
time-independent they satisfy Assumption 6.4 with `ω ≡ 0`.

## Main definitions

* `inventoryLip`, `inventoryLipT` — the interior and terminal Lipschitz constants.

## Main statements

* `lipschitzCoefficients_inventory`, `diagonalLipschitzH_inventory` — Assumption 2.3, interior.
* `lipschitzTerminalP2_inventory`, `terminalLipschitz_inventory` — Assumption 2.3, terminal.
* `coeffOrigin_inventory` — Assumption 2.2.
* `coeffBorelW2_inventory` — the joint Borel measurability of §2.3.
* `timeIndependent_inventory`, `coeffTimeRegular_inventory` — Assumption 6.4, with `ω ≡ 0`.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) {n d : ℕ}
  (κ abar R Q Qbar QT QbarT : ℝ) (σ₀ : EuclideanSpace ℝ (Fin n × Fin d))
  (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)

/-- The interior Lipschitz constant of the inventory benchmark,
`|κ| + |R|⁻¹ + |Q| + 2 |ā| + |Q̄ − Q|`. -/
noncomputable def inventoryLip : ℝ :=
  |κ| + |R|⁻¹ + |Q| + 2 * |abar| + |Qbar - Q|

/-- The terminal Lipschitz constant of the inventory benchmark, `|Q_T| + |Q̄_T − Q_T|`. -/
noncomputable def inventoryLipT : ℝ :=
  |QT| + |QbarT - QT|

variable {ν κ abar R Q Qbar QT QbarT σ₀ h₀}

/-- The interior Lipschitz constant of the inventory benchmark is nonnegative. -/
theorem inventoryLip_nonneg : 0 ≤ inventoryLip κ abar R Q Qbar := by
  unfold inventoryLip
  positivity

/-- The arithmetic of the interior Lipschitz bound of the inventory benchmark: channel bounds
`δb ≤ |κ| x + |ā| p + r y` and `δf ≤ |κ| y + |ā| q + |Q| x + c p`, with `p, q ≤ w`, combine
into one bound with the constant `|κ| + r + |Q| + 2 |ā| + c`. -/
theorem inventory_lip_arith {k r a c q₀ x y z u w p q b σ h f : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hq₀ : 0 ≤ q₀) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hp : p ≤ w) (hq : q ≤ w) (hσ : σ = 0) (hh : h = 0)
    (hb : b ≤ k * x + a * p + r * y) (hf : f ≤ k * y + a * q + q₀ * x + c * p)
    (hp0 : 0 ≤ p) :
    b + σ + h + f ≤ (k + r + q₀ + 2 * a + c) * (x + y + z + u + w) := by
  have hw : 0 ≤ w := hp0.trans hp
  have h1 : a * p ≤ a * w := mul_le_mul_of_nonneg_left hp ha
  have h2 : a * q ≤ a * w := mul_le_mul_of_nonneg_left hq ha
  have h3 : c * p ≤ c * w := mul_le_mul_of_nonneg_left hp hc
  have h4 : 0 ≤ (r + 2 * a + c) * x := mul_nonneg (by positivity) hx
  have h5 : 0 ≤ (q₀ + 2 * a + c) * y := mul_nonneg (by positivity) hy
  have h6 : 0 ≤ (k + r + q₀ + 2 * a + c) * (z + u) := mul_nonneg (by positivity) (by positivity)
  have h7 : 0 ≤ (k + r + q₀) * w := mul_nonneg (by positivity) hw
  have e : (k + r + q₀ + 2 * a + c) * (x + y + z + u + w)
      = k * x + q₀ * x + k * y + r * y + a * w + a * w + c * w
        + ((r + 2 * a + c) * x + (q₀ + 2 * a + c) * y + (k + r + q₀ + 2 * a + c) * (z + u)
          + (k + r + q₀) * w) := by ring
  rw [e, hσ, hh]
  linarith

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **Assumption 2.3, interior, pointwise, for the inventory benchmark**, with the Hilbert-norm
`W₂`: at every time, pair of points and pair of laws,
`|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)} + W₂(μ, μ'))`
with `L = |κ| + |R|⁻¹ + |Q| + 2 |ā| + |Q̄ − Q|`. -/
theorem lipschitzCoefficients_inventory :
    LipschitzCoefficients (inventoryLip κ abar R Q Qbar)
      (w2H (HX := EuclideanSpace ℝ (Fin n)) (HY := EuclideanSpace ℝ (Fin n))
        (HZY := EuclideanSpace ℝ (Fin n × Fin d)) (HUY := Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
      (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).b
      (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).σ
      (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).h
      (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).f := by
  intro t θ θ' μ μ'
  simp only [inventoryCoeffs]
  have hmX := norm_tupleMean_fst_sub_le μ μ'
  have hmY := norm_tupleMean_snd_fst_sub_le μ μ'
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
  generalize (tupleMean μ).1 - (tupleMean μ').1 = δmX at hmX
  generalize (tupleMean μ).2.1 - (tupleMean μ').2.1 = δmY at hmY
  have hb : ‖-(κ • (θ.1 - θ'.1)) - abar • δmX - R⁻¹ • (θ.2.1 - θ'.2.1)‖
      ≤ |κ| * ‖θ.1 - θ'.1‖ + |abar| * ‖δmX‖ + |R|⁻¹ * ‖θ.2.1 - θ'.2.1‖ := by
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_sub_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_)
    · rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    · rw [norm_smul, Real.norm_eq_abs, abs_inv]
  have hf : ‖-(κ • (θ.2.1 - θ'.2.1)) - abar • δmY + Q • (θ.1 - θ'.1) + (Qbar - Q) • δmX‖
      ≤ |κ| * ‖θ.2.1 - θ'.2.1‖ + |abar| * ‖δmY‖ + |Q| * ‖θ.1 - θ'.1‖
        + |Qbar - Q| * ‖δmX‖ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_))) (le_of_eq ?_))
    · rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    · rw [norm_smul, Real.norm_eq_abs]
    · rw [norm_smul, Real.norm_eq_abs]
  unfold inventoryLip tupleNorm
  exact inventory_lip_arith (abs_nonneg _) (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _)
    (abs_nonneg _) (abs_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hmX hmY (by rw [sub_self, norm_zero]) (by rw [sub_self, norm_zero]) hb hf
    (norm_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **Assumption 2.3, terminal, pointwise, for the inventory benchmark**:
`|g(x, ρ) − g(x', ρ')| ≤ (|Q_T| + |Q̄_T − Q_T|) (|x − x'| + W₂(ρ, ρ'))`. -/
theorem lipschitzTerminalP2_inventory :
    LipschitzTerminalP2 (inventoryLipT QT QbarT)
      (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).g := by
  intro x x' ρ ρ'
  have e : QT • (x - barycentre ρ) + QbarT • barycentre ρ
      - (QT • (x' - barycentre ρ') + QbarT • barycentre ρ')
      = QT • (x - x') - (QT - QbarT) • (barycentre ρ - barycentre ρ') := by
    module
  simp only [inventoryCoeffs]
  rw [e]
  refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
  have h3 := norm_barycentre_sub_le ρ ρ'
  have nx := norm_nonneg (x - x')
  have hw := w2P_nonneg ρ ρ'
  have aT := abs_nonneg QT
  have aD := abs_nonneg (QbarT - QT)
  rw [abs_sub_comm, inventoryLipT]
  have h4 : |QbarT - QT| * ‖barycentre ρ - barycentre ρ'‖ ≤ |QbarT - QT| * w2P ρ ρ' :=
    mul_le_mul_of_nonneg_left h3 aD
  have e : (|QT| + |QbarT - QT|) * (‖x - x'‖ + w2P ρ ρ')
      = |QT| * ‖x - x'‖ + |QbarT - QT| * w2P ρ ρ' + |QT| * w2P ρ ρ'
        + |QbarT - QT| * ‖x - x'‖ := by ring
  rw [e]
  have := mul_nonneg aT hw
  have := mul_nonneg aD nx
  linarith

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- Assumption 2.3, terminal, along the diagonal, for the inventory benchmark, with any constant
`L ≥ |Q_T| + |Q̄_T − Q_T|`. -/
theorem terminalLipschitz_inventory {L : ℝ} (hL : inventoryLipT QT QbarT ≤ L) :
    TerminalLipschitz ℱ P T L (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).g :=
  terminalLipschitz_of_lipschitzTerminalP2 fun x x' ρ ρ' =>
    (lipschitzTerminalP2_inventory x x' ρ ρ').trans
      (mul_le_mul_of_nonneg_right hL (add_nonneg (norm_nonneg _) (w2P_nonneg _ _)))

/-- **Assumption 2.2 for the inventory benchmark**: the origin values are independent of the
time, hence square integrable over `[0, T]`. -/
theorem coeffOrigin_inventory (T : ℝ) :
    CoeffOrigin T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) :=
  originIntegrable_const T _ _ _ _

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The inventory benchmark is time-independent.** -/
theorem timeIndependent_inventory (T : ℝ) :
    TimeIndependent T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) :=
  fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

/-- **Assumption 6.4 for the inventory benchmark**, with `ω ≡ 0`. -/
theorem coeffTimeRegular_inventory (T : ℝ) :
    CoeffTimeRegular T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) :=
  coeffTimeRegular_of_timeIndependent (timeIndependent_inventory T)

/-- **Assumption 2.3, interior, along the diagonal, for the inventory benchmark**, with the
Hilbert-norm `W₂` and any constant `L ≥ |κ| + |R|⁻¹ + |Q| + 2 |ā| + |Q̄ − Q|`. -/
theorem diagonalLipschitzH_inventory {L : ℝ} (hL : inventoryLip κ abar R Q Qbar ≤ L) :
    DiagonalLipschitzH ℱ P T L (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) :=
  Eventually.of_forall fun t Θ Θ' _ _ _ _ => Eventually.of_forall fun ω =>
    (lipschitzCoefficients_inventory t (Θ ω) (Θ' ω) _ _).trans
      (mul_le_mul_of_nonneg_right hL (add_nonneg (by unfold tupleNorm; positivity)
        (w2H_nonneg _ _)))

/-- **The joint Borel measurability of §2.3 for the inventory benchmark**: the coefficients are
continuous on `[0, T] × H × P₂(H)`, with the Hilbert-norm `W₂` on `P₂(H)`, hence Borel measurable
there. -/
theorem coeffBorelW2_inventory (T : ℝ) :
    CoeffBorelW2 T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) := by
  set S := Set.Icc (0 : ℝ) T × TupleH ν n n d × TupleP2WH ν n n d
  have hθ : Continuous fun p : S => p.2.1 := continuous_fst.comp continuous_snd
  have hM : Continuous fun p : S => tupleMean p.2.2.toP2 :=
    lipschitzWith_tupleMean.continuous.comp (continuous_snd.comp continuous_snd)
  have hb : Continuous fun p : S => -(κ • p.2.1.1) - abar • (tupleMean p.2.2.toP2).1
      - R⁻¹ • p.2.1.2.1 :=
    (((hθ.fst.const_smul κ).neg).sub (hM.fst.const_smul abar)).sub
      (hθ.snd.fst.const_smul R⁻¹)
  have hf : Continuous fun p : S => -(κ • p.2.1.2.1) - abar • (tupleMean p.2.2.toP2).2.1
      + Q • (p.2.1.1 - (tupleMean p.2.2.toP2).1) + Qbar • (tupleMean p.2.2.toP2).1 :=
    ((((hθ.snd.fst.const_smul κ).neg).sub (hM.snd.fst.const_smul abar)).add
      ((hθ.fst.sub hM.fst).const_smul Q)).add (hM.fst.const_smul Qbar)
  exact
    { b_meas := hb.borel_measurable
      σ_meas := continuous_const.borel_measurable
      h_meas := continuous_const.borel_measurable
      f_meas := hf.borel_measurable }

end APosteriori
