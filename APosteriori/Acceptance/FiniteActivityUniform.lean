/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Acceptance.FiniteActivityRate
import APosteriori.PaperSpec.FiniteActivityUniform
import APosteriori.Uniform.FiniteActivity

/-!
# First-order path regularity with constants depending on the data only: proofs

## Main statements

* `APosteriori.Acceptance.finrate_uniform` — `Reg(τ) ≤ K (τ + ω(τ)²)`.
* `APosteriori.Acceptance.finact_state_increment_uniform` — the state part of `Reg(τ)`.
* `APosteriori.Acceptance.finact_jump_part_uniform` — the bounds of the jump part.
* `APosteriori.Acceptance.finact_zero_diffusion_rate_uniform` — the case `σ ≡ 0`.
* `APosteriori.Acceptance.finrate_uniform_hypotheses` — an instance with a solution, with a bound of
  the origin values.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
  APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.Law
  MVFBSDEJ.WellPosedness.Stability

universe u v w

/-- The second moment of the initial value in `[0, ∞]`. -/
theorem lintegral_esq_le_of_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemLp ξ₀ 2 P) {K : ℝ}
    (h : ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P ≤ K) : ∫⁻ ω, esq (fun i => ξ₀ ω i) ∂P ≤ ENNReal.ofReal K := by
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  rw [ofReal_integral_eq_lintegral_ofReal (CoupledFBSDEJ.integrable_norm_sq_of_memLp hξ)
    (ae_of_all _ fun ω => sq_nonneg _)]
  refine lintegral_congr fun ω => ?_
  rw [esq_eq_enorm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `Reg(τ) ≤ K (τ + ω(τ)²)` with `K` depending on the data only. -/
theorem finrate_uniform : APosteriori.PaperSpec.finrate_uniform.{u, v, w} := by
  intro n m d hn hm hd T hT L α β₁ β₂ G hG Λ K₀ Kξ
  obtain ⟨K, hK, H⟩ := exists_reg_le_uniform.{u, v, w} hn hm hd hT L α β₁ β₂ hG Λ K₀ Kξ
  refine ⟨K.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ C ξ₀ hΛ hJ h22 h23 h25 hreg h0 hg0 hξ X Y Z U hsol N hN
  obtain ⟨γ, h⟩ := hsol
  rw [ENNReal.ofReal_toReal hK]
  exact H h hΛ hJ h22.origin h23 h25 hreg ⟨h0, hg0⟩
    (lintegral_esq_le_of_integral_le h22.initial_memLp hξ) N hN

/-- The state part of the path-regularity modulus is at most `K τ` with `K` depending on the data
only. -/
theorem finact_state_increment_uniform :
    APosteriori.PaperSpec.finact_state_increment_uniform.{u, v, w} := by
  intro n m d hn hm hd T hT L α β₁ β₂ G hG K₀ Kξ
  obtain ⟨K, hK, H⟩ := exists_state_increment_le_uniform.{u, v, w} (L := L) (α := α) (β₁ := β₁)
    (β₂ := β₂) hn hm hd hT hG (B := ENNReal.ofReal K₀) ENNReal.ofReal_ne_top
    (Mξ := ENNReal.ofReal Kξ) ENNReal.ofReal_ne_top
  refine ⟨K.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ C ξ₀ hJ h22 h23 h25 hreg h0 hg0 hξ X Y Z U hsol N hN
  obtain ⟨γ, h⟩ := hsol
  have hO : OriginLE T C K₀ := ⟨h0, hg0⟩
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK]
  exact (H h hJ h22.origin h23 h25 (fun t ht => hO.originSq_le ht) hO.enorm_terminal_sq_le
    (lintegral_esq_le_of_integral_le h22.initial_memLp hξ)).2 N

/-- The jump part of the path-regularity modulus, with a constant depending on the data only and not
on the Lipschitz constant of the jump coefficient in `z`. -/
theorem finact_jump_part_uniform : APosteriori.PaperSpec.finact_jump_part_uniform.{u, v, w} := by
  intro n m d hn hm hd T hT L α β₁ β₂ G hG Λ K₀ Kξ
  obtain ⟨K, hK, H⟩ := finrate_uniform.{u, v, w} n m d hn hm hd T hT L α β₁ β₂ G hG Λ K₀ Kξ
  refine ⟨K, hK, ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ C ξ₀ hΛ hJ h22 h23 h25 hreg h0 hg0 hξ X Y Z U hsol
  have hR := H 𝒢₀ ν P D h𝒢₀ hind₀ C ξ₀ hΛ hJ h22 h23 h25 hreg h0 hg0 hξ X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  have hU : ∀ N : ℕ, 0 < N → cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (uFib ν U)
      ≤ ENNReal.ofReal K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2) := fun N hN => by
    refine le_trans ?_ (hR N hN)
    rw [reg, regIntegrand_eq h.toPaperWeakTuple]
    exact le_add_self.trans le_add_self
  exact ⟨fun N hN => (hU N hN).trans (mul_le_mul_right le_self_add _),
    fun _ _ N hN => (hU N hN).trans (mul_le_mul_right le_self_add _), fun _ => hU⟩

/-- If `σ ≡ 0` on `[0, T]`, then `Z = 0` and `Reg(τ) ≤ K (τ + ω(τ)²)` with `K` depending on the data
only. -/
theorem finact_zero_diffusion_rate_uniform :
    APosteriori.PaperSpec.finact_zero_diffusion_rate_uniform.{u, v, w} := by
  intro n m d hn hm hd T hT L α β₁ β₂ G hG Λ K₀ Kξ
  obtain ⟨K, hK, H⟩ := finrate_uniform.{u, v, w} n m d hn hm hd T hT L α β₁ β₂ G hG Λ K₀ Kξ
  refine ⟨K, hK, ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ C ξ₀ hΛ hJ h22 h23 h25 hreg h0 hg0 hξ hσ X Y Z U hsol
  exact ⟨(finact_zero_diffusion.{u, v, w} 𝒢₀ ν n m d P D h𝒢₀ hind₀ T hT L α β₁ β₂ G C ξ₀ hJ h22 h23
    hG h25 hσ X Y Z U hsol).1, H 𝒢₀ ν P D h𝒢₀ hind₀ C ξ₀ hΛ hJ h22 h23 h25 hreg h0 hg0 hξ X Y Z U
      hsol⟩

/-- The squared origin values of the system with saturated noise feedback and `g(x) = max x 0`. -/
theorem originLE_satFeedback {E : Type*} [MeasurableSpace E] {ν : Measure E} (T : ℝ)
    (H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) :
    OriginLE T (satFeedbackCoeffs 1 (fun x => max x 0) H₀) (1 + ‖H₀‖ ^ 2) := by
  refine ⟨fun t _ => le_of_eq ?_, ?_⟩
  · have h1 : tanhFeedback H₀ 0 = H₀ := by simp [tanhFeedback]
    have h2 : ‖satFeedback (0 : EuclideanSpace ℝ (Fin 1 × Fin 1))‖ ^ 2 = 1 := by
      simp [satFeedback, EuclideanSpace.norm_sq_eq]
    change ‖-(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 + ‖satFeedback 0‖ ^ 2 + ‖tanhFeedback H₀ 0‖ ^ 2
      + ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = _
    rw [h1, h2]
    simp
  · have h : (satFeedbackCoeffs 1 (fun x => max x 0) H₀).g 0 (P2.dirac 0) = 0 := by
      ext i
      simp [satFeedbackCoeffs]
    rw [h, norm_zero, zero_pow two_ne_zero]
    positivity

/-- The unit jump floor has norm `1`. -/
theorem norm_unitFloor : ‖unitFloor‖ = 1 :=
  (Lp.norm_const (p := 2) (μ := Measure.dirac (0 : ℝ))
    (c := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) two_ne_zero).trans (by simp)

/-- **The hypotheses are satisfiable.** At `n = m = d = 1`, `G = 1`, `T = 1`, `ν` the Dirac mass at
`0`, so `ν(E) = 1`, and `H₀ = 1`, the coefficients `b = −y`, `σ = 1 − z − tanh z`,
`h = H₀ − u − tanh(⟨u, H₀⟩) H₀`, `f = x` and `g(x) = max x 0` satisfy the assumptions, their squared
origin values are at most `2`, `ξ₀ = 0` has second moment `0`, and the system has a solution in `𝒮`
over some probability space. -/
theorem finrate_uniform_hypotheses :
    let C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1 :=
      satFeedbackCoeffs 1 (fun x => max x 0) unitFloor
    (Measure.dirac (0 : ℝ)).real Set.univ ≤ 1
      ∧ OriginLE 1 C 2
      ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
        (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
        (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
        (U : Fin 1 → ℝ → Ω → ℝ → ℝ),
        (JointBorel 1 C ∧ Assumption22 (enlJoint ⊥ D bot_le) P 1 C (fun _ => 0)
          ∧ Assumption23 (enlJoint ⊥ D bot_le) P 1 (satFeedbackLip 1 unitFloor) C
          ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
          ∧ Assumption25 (enlJoint ⊥ D bot_le) P 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1 C
          ∧ CoeffTimeRegular 1 C)
        ∧ ∫ ω, ‖(fun _ : Ω => (0 : EuclideanSpace ℝ (Fin 1))) ω‖ ^ 2 ∂P ≤ 0
        ∧ PaperSpec.ContinuousSolution D bot_le hind₀ 1 C (fun _ => 0) X Y Z U := by
  obtain ⟨-, -, Ω, i, P, iP, D, hind₀, X, Y, Z, U, ⟨hJ, h22, h23, hG, h25, hreg, -⟩, h⟩ :=
    finrate_hypotheses
  refine ⟨by simp, by
    have h0 := originLE_satFeedback 1 unitFloor
    rw [norm_unitFloor] at h0
    norm_num at h0
    exact h0,
    Ω, i, P, iP, D, hind₀, X, Y, Z, U, ⟨hJ, h22, h23, hG, h25, hreg⟩, by simp, h⟩

end APosteriori.Acceptance
