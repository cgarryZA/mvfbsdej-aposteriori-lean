/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Acceptance.Sec6
import APosteriori.Acceptance.ZeroDiffusion
import APosteriori.Chain.FiniteActivityRate
import APosteriori.PaperSpec.FiniteActivityRate

/-!
# First-order path regularity for finite jump activity: proofs

## Main statements

* `APosteriori.Acceptance.finrate` — `Reg(τ) ≤ K (τ + ω(τ)²)`.
* `APosteriori.Acceptance.finrate_cont_rate` — the two-sided estimate at the rate `τ`.
* `APosteriori.Acceptance.finact_jump_part` — the bounds of the jump part.
* `APosteriori.Acceptance.finact_zero_diffusion_rate` — the case `σ ≡ 0`.
* `APosteriori.Acceptance.znl_rate` — the scalar system with `σ = 1 − z − tanh z`.
* `APosteriori.Acceptance.finrate_hypotheses`, `APosteriori.Acceptance.znl_rate_hypotheses` —
  instances with solutions.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
  APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.Law
  APosteriori.CoupledFBSDEJ

universe u v w

/-- For a finite mark measure every solution satisfies `Reg(τ) ≤ K (τ + ω(τ)²)` with a constant
independent of the grid. -/
theorem finrate : APosteriori.PaperSpec.finrate.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm hd T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
    hreg X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  obtain ⟨K, hK, hle⟩ := h.exists_reg_le_of_isFiniteMeasure hn hm hd hT hJ h22.origin h23 hG h25
    hreg
  refine ⟨K.toReal, ENNReal.toReal_nonneg, fun N hN => ?_⟩
  rw [ENNReal.ofReal_toReal hK]
  exact hle N hN

/-- For a finite mark measure, `(c Eπ − K τ)₊ ≤ Dc ≤ K (Eπ + τ)` on fine grids when
`ω(τ) = O(τ^{1/2})`, in particular when the coefficients do not depend on time. -/
theorem finrate_cont_rate : APosteriori.PaperSpec.finrate_cont_rate.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm hd T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
    hreg hω X Y Z U hsol
  have hω' : ∃ Kω : ℝ, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      timeModulus T C τ ≤ ENNReal.ofReal (Kω * τ ^ (1 / 2 : ℝ)) := by
    rcases hω with h | h
    · exact h
    · refine ⟨0, Eventually.of_forall fun τ => ?_⟩
      rw [timeModulus_eq_zero_of_timeIndependent h τ]
      exact zero_le
  obtain ⟨Kω, hKω⟩ := hω'
  have hKω' : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      timeModulus T C τ ≤ ENNReal.ofReal (|Kω| * τ ^ (1 / 2 : ℝ)) := by
    filter_upwards [hKω, self_mem_nhdsWithin] with τ h1 h2
    exact h1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (le_of_lt h2) _)))
  obtain ⟨δ, hδ, hδω⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hKω'
  obtain ⟨KR, hKR, hR⟩ := finrate.{u, v, w} 𝒢₀ ν n m d P D h𝒢₀ hind₀ hn hm hd T hT
    L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25 hreg X Y Z U hsol
  obtain ⟨τ₀, c, K, Kr, H⟩ := rem_cont_rate.{u, v, w}
  obtain ⟨⟨ht0, hc0, -, -, -⟩, h2⟩ := H 𝒢₀ ν n m d P D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22
    h23 hG h25 hreg X Y Z U hsol
  obtain ⟨h3, h4, h5⟩ := h2 |Kω| (KR * (1 + |Kω| ^ 2)) δ (abs_nonneg _) (by positivity) hδ
    (fun τ h1 h2 => hδω ⟨h1, h2⟩) (fun N hN hNδ => by
      have hτ : 0 < T / N := div_pos hT (Nat.cast_pos.2 hN)
      have h6 : timeModulus T C (T / N) ^ 2 ≤ ENNReal.ofReal (|Kω| ^ 2 * (T / N)) := by
        refine (pow_le_pow_left' (hδω ⟨hτ, hNδ⟩) 2).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt hτ.le]
      refine (hR N hN).trans ((mul_le_mul_right (add_le_add_right h6 _) _).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_add hτ.le (by positivity), ← ENNReal.ofReal_mul hKR]
      congr 1
      ring)
  exact ⟨_, _, _, lt_min ht0 hδ, hc0, h3, h4, h5⟩

/-- The jump part of the path-regularity modulus for a finite mark measure. -/
theorem finact_jump_part : APosteriori.PaperSpec.finact_jump_part.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm hd T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
    hreg X Y Z U hsol
  obtain ⟨K, hK, hR⟩ := finrate.{u, v, w} 𝒢₀ ν n m d P D h𝒢₀ hind₀ hn hm hd T hT
    L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25 hreg X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  have hU : ∀ N : ℕ, 0 < N → cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (uFib ν U)
      ≤ ENNReal.ofReal K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2) := fun N hN => by
    refine le_trans ?_ (hR N hN)
    rw [reg, regIntegrand_eq h.toPaperWeakTuple]
    exact le_add_self.trans le_add_self
  exact ⟨K, hK, fun N hN => (hU N hN).trans (mul_le_mul_right le_self_add _),
    fun _ _ N hN => (hU N hN).trans (mul_le_mul_right le_self_add _), fun _ => hU⟩

/-- If `ν(E) < ∞` and `σ ≡ 0` on `[0, T]`, then `Z = 0` and `Reg(τ) ≤ K (τ + ω(τ)²)`. -/
theorem finact_zero_diffusion_rate :
    APosteriori.PaperSpec.finact_zero_diffusion_rate.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm hd T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
    hreg hσ X Y Z U hsol
  exact ⟨(finact_zero_diffusion.{u, v, w} 𝒢₀ ν n m d P D h𝒢₀ hind₀ T hT L α β₁ β₂ G C ξ₀ hJ h22 h23
    hG h25 hσ X Y Z U hsol).1, finrate.{u, v, w} 𝒢₀ ν n m d P D h𝒢₀ hind₀ hn hm hd T hT
    L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25 hreg X Y Z U hsol⟩

section SaturatedFeedback

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}

/-- The assumptions for the system with saturated noise feedback. -/
theorem satFeedback_assumptions {T : ℝ} {g : ℝ → ℝ} {K : ℝ≥0} (hgm : Monotone g)
    (hgL : LipschitzWith K g) (H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)} (hξm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀)
    (hξ : MemLp ξ₀ 2 P) :
    JointBorel T (satFeedbackCoeffs d g H₀)
      ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T (satFeedbackCoeffs d g H₀) ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T (satFeedbackLip K H₀) (satFeedbackCoeffs d g H₀)
      ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1
          (satFeedbackCoeffs d g H₀)
      ∧ CoeffTimeRegular T (satFeedbackCoeffs d g H₀)
      ∧ ∀ τ : ℝ, timeModulus T (satFeedbackCoeffs d g H₀) τ = 0 := by
  have hJ := jointBorel_satFeedback (d := d) (H₀ := H₀) hgL.continuous T
  have hC := pointwiseHyps_satFeedback (d := d) (H₀ := H₀) hgL hgm
  exact ⟨hJ, ⟨hξm, hξ, originValues_satFeedback T⟩, hC.assumption23 satFeedbackLip_nonneg,
    by rw [Matrix.rank_one, Fintype.card_fin, min_self],
    hC.assumption25 satFeedbackLip_nonneg hJ constants_satFeedback,
    coeffTimeRegular_of_timeIndependent (timeIndependent_satFeedback T),
    timeModulus_eq_zero_of_timeIndependent (timeIndependent_satFeedback T)⟩

end SaturatedFeedback

/-- The scalar system with `σ = 1 − z − tanh z` satisfies the assumptions with `G = 1`, `α = 0`,
`β₁ = β₂ = 1` and `ω ≡ 0`, and `Reg(τ) = O(τ)`. -/
theorem znl_rate : APosteriori.PaperSpec.znl_rate.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ _ P _ D h𝒢₀ hind₀ T hT g hgm hgL ξ₀ hξm hξ C
  have hLip : satFeedbackLip 1 (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 (0 : Measure E)) = 2 := by
    simp [satFeedbackLip]
  have hA := satFeedback_assumptions (T := T) (D := D) (h𝒢₀ := h𝒢₀) hgm hgL 0 hξm hξ
  rw [hLip] at hA
  refine ⟨hA, fun X Y Z U hsol => ?_⟩
  obtain ⟨γ, h⟩ := hsol
  obtain ⟨K, hK, hle⟩ := exists_reg_le_satFeedback one_pos hT hgL hgm h
  refine ⟨K.toReal, ENNReal.toReal_nonneg, fun N hN => ?_⟩
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK]
  exact hle N hN

/-- **The hypotheses are satisfiable.** At `n = m = d = 1`, `G = 1`, `T = 1`, `ν` the Dirac mass at
`0` and `H₀ = 1`, the coefficients `b = −y`, `σ = 1 − z − tanh z`,
`h = H₀ − u − tanh(⟨u, H₀⟩) H₀`, `f = x` and `g(x) = max x 0` satisfy the assumptions with `α = 0`,
`β₁ = β₂ = 1`, do not depend on time, have a diffusion coefficient that is not affine in `z`, and
the system has a solution in `𝒮` over some probability space. -/
theorem finrate_hypotheses :
    let C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1 :=
      satFeedbackCoeffs 1 (fun x => max x 0) unitFloor
    TimeIndependent 1 C
      ∧ (∀ μ : P2 (TupleH (Measure.dirac (0 : ℝ)) 1 1 1),
        ¬ ∃ (A : EuclideanSpace ℝ (Fin 1 × Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1 × Fin 1))
          (B : EuclideanSpace ℝ (Fin 1 × Fin 1)), ∀ z, C.σ 0 (0, 0, z, 0) μ = A z + B)
      ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
        (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
        (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
        (U : Fin 1 → ℝ → Ω → ℝ → ℝ),
        (JointBorel 1 C ∧ Assumption22 (enlJoint ⊥ D bot_le) P 1 C (fun _ => 0)
          ∧ Assumption23 (enlJoint ⊥ D bot_le) P 1 (satFeedbackLip 1 unitFloor) C
          ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
          ∧ Assumption25 (enlJoint ⊥ D bot_le) P 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1 C
          ∧ CoeffTimeRegular 1 C ∧ ∀ τ : ℝ, timeModulus 1 C τ = 0)
        ∧ PaperSpec.ContinuousSolution D bot_le hind₀ 1 C (fun _ => 0) X Y Z U := by
  refine ⟨timeIndependent_satFeedback 1, satFeedback_σ_not_affine one_pos 0, ?_⟩
  obtain ⟨Ω, i, P, iP, D, hind₀, X, Y, Z, U, γ, h, -⟩ := exists_satFeedback_jump_instance one_pos
  exact ⟨Ω, i, P, iP, D, hind₀, X, Y, Z, U, satFeedback_assumptions monotone_posPart_real
    lipschitzWith_posPart_real unitFloor stronglyMeasurable_const (memLp_const 0), γ, h⟩

/-- **The hypotheses of `znl_rate` are satisfiable.** With `g(x) = max x 0`, which is nondecreasing
and `1`-Lipschitz, `ξ₀ = 0` and `T = 1`, the system has a solution in `𝒮` over some probability
space. -/
theorem znl_rate_hypotheses :
    Monotone (fun x : ℝ => max x 0) ∧ LipschitzWith 1 (fun x : ℝ => max x 0)
      ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P 1 (0 : Measure ℝ))
        (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
        (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
        (U : Fin 1 → ℝ → Ω → ℝ → ℝ),
        PaperSpec.ContinuousSolution D bot_le hind₀ 1 (satFeedbackCoeffs 1 (fun x => max x 0) 0)
          (fun _ => 0) X Y Z U := by
  refine ⟨monotone_posPart_real, lipschitzWith_posPart_real, ?_⟩
  obtain ⟨Ω, i, P, iP, D, hind₀, X, Y, Z, U, γ, h, -⟩ :=
    exists_satFeedback_brownian_instance one_pos
  exact ⟨Ω, i, P, iP, D, hind₀, X, Y, Z, U, γ, h⟩

end APosteriori.Acceptance
