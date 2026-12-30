/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Uniform.NodeEnergy
import APosteriori.Uniform.RegBound

/-!
# First-order path regularity at finite activity with constants depending on the data only

For a finite mark measure `Reg(τ) ≤ K (τ + ω(τ)²)` on every uniform grid, with `K` depending on the
dimensions, the horizon `T`, the structural constants `L, α, β₁, β₂, G`, a bound `Λ` of `ν(E)`, a
bound `K₀` of the squared origin values of the coefficients and a bound `Kξ` of `𝔼|ξ₀|²` alone. The
same constant serves every probability space, driver, mark space, coefficients and solution.

## Main statements

* `exists_reg_le_uniform` — the bound of the path-regularity modulus.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter WithLp
open scoped ENNReal

namespace APosteriori

open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ
  MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.System
  APosteriori.WellPosedness.System APosteriori.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.Law APosteriori.FrozenLaw

variable {n m d : ℕ} {T : ℝ}

/-- **First-order path regularity at finite activity, with a constant depending on the data only.**
-/
theorem exists_reg_le_uniform (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) (hT : 0 < T)
    (L α β₁ β₂ : ℝ) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G.rank = min m n) (Λ K₀ Kξ : ℝ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
      {E : Type v} [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
      [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
      {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
      {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ}
      {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
      {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ},
      SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ → ν.real Set.univ ≤ Λ → JointBorel T C →
      OriginValues T C → Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C →
      Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C → CoeffTimeRegular T C →
      OriginLE T C K₀ → ∫⁻ ω, esq (fun i => ξ₀ i ω) ∂P ≤ ENNReal.ofReal Kξ →
      ∀ N : ℕ, 0 < N → reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U
        ≤ K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2) := by
  by_cases hc : Constants n m α β₁ β₂
  swap
  · exact ⟨0, ENNReal.zero_ne_top, fun _ _ _ _ _ h25 => absurd h25.constants hc⟩
  by_cases hL : 0 ≤ L
  swap
  · exact ⟨0, ENNReal.zero_ne_top, fun _ _ _ _ h23 => absurd h23.nonneg hL⟩
  by_cases hK₀ : 0 ≤ K₀
  swap
  · exact ⟨0, ENNReal.zero_ne_top, fun _ _ _ _ _ _ _ h0 =>
      absurd ((sq_nonneg _).trans h0.terminal) hK₀⟩
  obtain ⟨C₁, τ₁, hτ₁, hM⟩ := OneStep.exists_martingale_energy_le_of_assumptions_uniform.{u, v, w}
    hd hG hm.ne' hn.ne' hc hL hT Λ hK₀ (max Kξ 0)
  obtain ⟨K, hK, H⟩ := exists_reg_le_of_martingale_energy_le_uniform.{u, v, w} (L := L) (α := α)
    (β₁ := β₁) (β₂ := β₂) hn hm hd hT hG (B := ENNReal.ofReal K₀) ENNReal.ofReal_ne_top
    (Mξ := ENNReal.ofReal Kξ) ENNReal.ofReal_ne_top C₁ hτ₁
  refine ⟨K, hK, ?_⟩
  intro Ω 𝒢₀ mΩ E _ P _ ν _ _ D h𝒢₀ hind₀ C ξ₀ X Y Z U γ h hΛ hJ horig h23 h25 hreg h0 hξ₀
  obtain ⟨X₁, Y₁, -, -, hs₁⟩ := h.toPaperWeakSolution.exists_solves hT
  have hX₁ : ∀ a, X₁ a 0 =ᵐ[P] ξ₀ a := fun a => (hs₁.linearFSDEJ a).initial_ae_eq hT.le
  set ξ : Ω → EuclideanSpace ℝ (Fin n) := fun ω => toLp 2 fun a => X₁ a 0 ω with hξdef
  have hξ : MemLp ξ 2 P := memLp_piLp_iff.2 fun a =>
    (hs₁.linearFSDEJ a).memLp ⟨le_rfl, hT.le⟩
  have hξm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ :=
    (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
      ((@measurable_pi_iff _ _ _ (enlJoint 𝒢₀ D h𝒢₀ 0) _ _).2 fun a =>
        (hs₁.linearFSDEJ a).X_adapted 0).stronglyMeasurable
  have hξK : ∫ ω, ‖ξ ω‖ ^ 2 ∂P ≤ max Kξ 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
      (hξ.1.norm.pow 2)]
    refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ?_
    refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      (hξ₀.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    filter_upwards [ae_all_iff.2 hX₁] with ω hω
    have e : ξ ω = toLp 2 fun a => ξ₀ a ω := by rw [hξdef]; simp only [hω]
    rw [e, esq_eq_enorm_sq, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  exact H h hJ horig h23 h25 hreg (fun t ht => h0.originSq_le ht) h0.enorm_terminal_sq_le hξ₀
    fun N hτ hN Θπ hs hf h0' =>
      hM D h𝒢₀ hind₀ hΛ hJ h23 h25 hreg h0 N hτ hN ξ hξ hξm hξK Θπ hs hf
        fun a => (h0' a).trans (hX₁ a).symm

end APosteriori
