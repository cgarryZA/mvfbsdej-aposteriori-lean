/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.MartingaleEnergy
import APosteriori.Interpolation.Equivalence

/-!
# First-order path regularity for a finite mark measure

A first-order bound of the energy of the orthogonal martingale of the discrete scheme on fine grids
gives `Reg(τ) ≤ K (τ + ω(τ)²)` on every uniform grid. For coefficients with the pointwise
conditions and a finite mark measure the bound of the martingale holds, and the solution of the
system therefore has path regularity of first order up to the time modulus of the coefficients.

## Main statements

* `SolutionSEnl.exists_reg_le_of_martingale_energy_le` — the passage from the scheme.
* `exists_originBound` — uniform bounds of the values at the origin.
* `SolutionSEnl.exists_reg_le_of_pointwiseHyps` — the bound for pointwise coefficients.
-/

open MeasureTheory ProbabilityTheory Filter Topology WithLp
open scoped ENNReal NNReal

universe u v w

namespace APosteriori
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ
  MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.System
  APosteriori.WellPosedness.System APosteriori.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.Law APosteriori.FrozenLaw

section General

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {n m : ℕ} {T L α β₁ β₂ : ℝ}
  {G : Matrix (Fin m) (Fin n) ℝ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **First-order path regularity from the scheme**: if on fine uniform grids the orthogonal
martingale of every exact solution of the scheme satisfies `E|Mπ_N|² ≤ C₁ τ`, there is `K < ∞` with
`Reg(τ) ≤ K (τ + ω(τ)²)` on every uniform grid. -/
theorem SolutionSEnl.exists_reg_le_of_martingale_energy_le
    (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hT : 0 < T) (hJ : JointBorel T C) (horig : OriginValues T C)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C) (hreg : CoeffTimeRegular T C)
    {C₁ τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    (hM : ∀ (N : ℕ) (hτ : 0 < T / N), T / N ≤ τ₁ →
      ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θπ.IsScheme →
        Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
        ∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P ≤ C₁ * (T / N)) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ N : ℕ, 0 < N → reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U
      ≤ K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2) := by
  have ht := h.toPaperWeakTuple
  obtain ⟨K₁, hK₁, τ₀, hτ₀, h₁⟩ := h.exists_scheme_reg_two_sided hn hm hd hT hJ horig h23 hG h25
    hreg
  obtain ⟨K₂, hK₂, h₂⟩ := h.exists_regState_le hn hm hd hT hJ horig h23 hG h25 hreg
  set Q := ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖zMat Z ω s‖ₑ ^ 2 ∂volume ∂P
    + ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖uFib ν U ω s‖ₑ ^ 2 ∂volume ∂P with hQ
  have hQt : Q ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨(zMat_energy_lt_top ht).ne, (uFib_energy_lt_top ht).ne⟩
  set τ₂ := min τ₀ τ₁
  have hτ₂ : 0 < τ₂ := lt_min hτ₀ hτ₁
  have hτ₂' : ENNReal.ofReal τ₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hτ₂).ne'
  refine ⟨K₁ * (1 + ENNReal.ofReal |C₁|) + (K₂ + Q / ENNReal.ofReal τ₂),
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hK₁ (by finiteness),
      ENNReal.add_ne_top.mpr ⟨hK₂, ENNReal.div_ne_top hQt hτ₂'⟩⟩, fun N hN => ?_⟩
  have hτ : 0 < T / N := div_pos hT (Nat.cast_pos.2 hN)
  rcases le_or_gt (T / N) τ₂ with hle | hlt
  · obtain ⟨⟨Θπ, hs, hf, hξ⟩, hb⟩ := h₁ N hτ (hle.trans (min_le_left _ _))
    refine ((hb Θπ hs hf hξ).1.trans ?_).trans (mul_le_mul_left le_self_add _)
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    have hM' : ∑ c, ∫⁻ ω, ‖(Θπ.bwd c).M (Fin.last N) ω‖ₑ ^ 2 ∂P
        = ENNReal.ofReal (∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun c _ => integral_nonneg fun ω => sq_nonneg _]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ofReal_integral_eq_lintegral_ofReal ((Θπ.bwd c).memLp_M _).integrable_sq
        (ae_of_all _ fun ω => sq_nonneg _)]
      refine lintegral_congr fun ω => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    have h3 := (hM N hτ (hle.trans (min_le_right _ _)) Θπ hs hf hξ).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) hτ.le)
    rw [hM', add_mul, one_mul]
    refine add_le_add_right ((ENNReal.ofReal_le_ofReal h3).trans ?_) _
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_right le_self_add _
  · refine le_trans ?_ (mul_le_mul_left le_add_self _)
    rw [reg, add_mul]
    refine add_le_add ((h₂ N hN).trans (mul_le_mul_right le_self_add _)) ?_
    calc _ ≤ Q := by
          rw [regIntegrand_eq ht, hQ]
          exact add_le_add
            (cellDefect_le hT.le (stronglyMeasurable_zMat_of_tuple ht) (zMat_energy_lt_top ht))
            (cellDefect_le hT.le (stronglyMeasurable_uFib_of_tuple ht) (uFib_energy_lt_top ht))
      _ = Q / ENNReal.ofReal τ₂ * ENNReal.ofReal τ₂ :=
          (ENNReal.div_mul_cancel hτ₂' ENNReal.ofReal_ne_top).symm
      _ ≤ _ := mul_le_mul_right ((ENNReal.ofReal_le_ofReal hlt.le).trans le_self_add) _

end General

section Pointwise

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [IsFiniteMeasure ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {n m : ℕ} {T L α β₁ β₂ : ℝ}
  {G : Matrix (Fin m) (Fin n) ℝ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

omit [IsFiniteMeasure ν] in
/-- **The values at the origin are bounded uniformly in the grid** for time-regular
coefficients. -/
theorem exists_originBound [SigmaFinite ν] (hT : 0 < T) (hreg : CoeffTimeRegular T C) :
    ∃ K₀ : ℝ, ∀ N : ℕ, OneStep.OriginBound C T N K₀ := by
  obtain ⟨B, hB, hle⟩ := hreg.exists_originSq_le
  refine ⟨B.toReal + ‖C.g 0 (P2.dirac 0)‖ ^ 2, fun N => ⟨fun i hi => ?_, ?_⟩⟩
  · have h1 := ENNReal.toReal_mono hB
      (hle _ (Set.Ico_subset_Icc_self (gridPt_mem_Ico hT hi)))
    unfold originSq at h1
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
      (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at h1
    simp only [ENNReal.toReal_pow, toReal_enorm] at h1
    exact h1.trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- **First-order path regularity for a finite mark measure**: if the coefficients are Lipschitz
and `G`-monotone at every pair of points and laws, and are time-regular, then for every solution in
the class `𝒮` there is `K < ∞` with `Reg(τ) ≤ K (τ + ω(τ)²)` on every uniform grid. No smallness of
the horizon and no differentiability of the coefficients is assumed. -/
theorem SolutionSEnl.exists_reg_le_of_pointwiseHyps
    (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hT : 0 < T) (hL : 0 ≤ L) (hC : PointwiseHyps G L α β₁ β₂ C) (hG : G.rank = min m n)
    (hc : Constants n m α β₁ β₂) (hJ : JointBorel T C) (horig : OriginValues T C)
    (hreg : CoeffTimeRegular T C) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ N : ℕ, 0 < N → reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U
      ≤ K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2) := by
  obtain ⟨K₀, hK₀⟩ := exists_originBound hT hreg
  obtain ⟨X₁, Y₁, -, -, hs₁⟩ := h.toPaperWeakSolution.exists_solves hT
  have hX₁ : ∀ a, X₁ a 0 =ᵐ[P] ξ₀ a := fun a => (hs₁.linearFSDEJ a).initial_ae_eq hT.le
  set ξ : Ω → EuclideanSpace ℝ (Fin n) := fun ω => toLp 2 fun a => X₁ a 0 ω with hξdef
  have hξ : MemLp ξ 2 P := memLp_piLp_iff.2 fun a =>
    (hs₁.linearFSDEJ a).memLp ⟨le_rfl, hT.le⟩
  have hξm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ :=
    (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
      ((@measurable_pi_iff _ _ _ (enlJoint 𝒢₀ D h𝒢₀ 0) _ _).2 fun a =>
        (hs₁.linearFSDEJ a).X_adapted 0).stronglyMeasurable
  obtain ⟨C₁, τ₁, -, hτ₁, hM⟩ := OneStep.exists_martingale_energy_le (L := L) 𝒢₀ D h𝒢₀ hind₀ hd hG
    hm.ne' hn.ne' hc hL hT K₀ (∫ ω, ‖ξ ω‖ ^ 2 ∂P)
  exact h.exists_reg_le_of_martingale_energy_le hn hm hd hT hJ horig (hC.assumption23 hL) hG
    (hC.assumption25 hL hJ hc) hreg hτ₁ fun N hτ hN Θπ hs hf h0 =>
      hM N hτ hN C hC hJ (hK₀ N) ξ hξ hξm le_rfl Θπ hs hf fun a => (h0 a).trans (hX₁ a).symm

end Pointwise

end APosteriori
