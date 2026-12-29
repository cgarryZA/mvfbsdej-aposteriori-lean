/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Matching.State
import LevyStochCalc.BSDEJ.HilbertCellDifference

/-!
# First-order bounds for the difference of two solutions

Two solutions of the system of matching data whose initial data differ by at most `ρ` stay within
a multiple of `ρ` of each other in mean, so the integrals over `[0, r]` of the differences of their
drivers and of the drifts of their states `S = X + κ Gᵀ Y` are of order `ρ r` in mean.

## Main statements

* `MatchingData.Admissible.lintegral_enorm_sub_le` — the states.
* `MatchingData.Admissible.lintegral_driver_sub_le`, `lintegral_stateDrift_sub_le` — the drifts.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.BrownianPoisson
open MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.Existence

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {T L α β₁ β₂ : ℝ}
  {M : MatchingData ν n m d}

/-- The mean of the time integral of `β` is at most `r` times a bound of its mean at almost every
time. -/
theorem lintegral_enorm_setIntegral_le {β : Ω → ℝ → ℝ} (hβ : Measurable (Function.uncurry β))
    {r : ℝ} {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) r)), ∫⁻ ω, ‖β ω s‖ₑ ∂P ≤ C) :
    ∫⁻ ω, ‖∫ s in Set.Icc (0 : ℝ) r, β ω s‖ₑ ∂P ≤ C * ENNReal.ofReal r := by
  calc ∫⁻ ω, ‖∫ s in Set.Icc (0 : ℝ) r, β ω s‖ₑ ∂P
      ≤ ∫⁻ ω, (∫⁻ s in Set.Icc (0 : ℝ) r, ‖β ω s‖ₑ) ∂P :=
        lintegral_mono fun ω => enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ s in Set.Icc (0 : ℝ) r, ∫⁻ ω, ‖β ω s‖ₑ ∂P := by
        rw [lintegral_lintegral_swap]
        exact hβ.enorm.aemeasurable
    _ ≤ ∫⁻ _ in Set.Icc (0 : ℝ) r, C := lintegral_mono_ae hC
    _ = C * ENNReal.ofReal r := by simp

/-- The norm of a Euclidean vector is at most the sum of the norms of its coordinates. -/
theorem enorm_toLp_le_sum {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : ‖x‖ₑ ≤ ∑ i, ‖x i‖ₑ := by
  have h : x = ∑ i, EuclideanSpace.single i (x i) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc ‖x‖ₑ = ‖∑ i, EuclideanSpace.single i (x i)‖ₑ := by rw [← h]
    _ ≤ ∑ i, ‖EuclideanSpace.single i (x i)‖ₑ := enorm_sum_le _ _
    _ = ∑ i, ‖x i‖ₑ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ofReal_norm, ← ofReal_norm, PiLp.norm_single]

namespace MatchingData

namespace Admissible

variable {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}
  {ξ₁ ξ₂ : Fin n → Ω → ℝ} {X₁ X₂ : Fin n → ℝ → Ω → ℝ} {Y₁ Y₂ : Fin m → ℝ → Ω → ℝ}
  {Z₁ Z₂ : Fin m → ℝ → Ω → Fin d → ℝ} {U₁ U₂ : Fin m → ℝ → Ω → E → ℝ}
  {γ₁ γ₂ : Fin n → ℝ → Ω → E → ℝ} {A ρ r : ℝ}

/-- **Two solutions whose initial data differ by at most `ρ`** differ by at most `2 √A ρ` in
mean at each time, for `A` the constant of the stability estimate. -/
theorem lintegral_enorm_sub_le (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (h₁ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₁ X₁ Y₁ Z₁ U₁ γ₁)
    (h₂ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₂ X₂ Y₂ Z₂ U₂ γ₂)
    (hA : stabConst M T L α β₁ β₂ ≤ A) (hρ : 0 ≤ ρ)
    (hξ : ∀ᵐ ω ∂P, ‖(WithLp.toLp 2 fun i => ξ₁ i ω - ξ₂ i ω : EuclideanSpace ℝ (Fin n))‖ ≤ ρ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫⁻ ω, ‖stateVec X₁ t ω - stateVec X₂ t ω‖ₑ ∂P + ∫⁻ ω, ‖stateVec Y₁ t ω - stateVec Y₂ t ω‖ₑ ∂P
      ≤ ENNReal.ofReal (2 * (√A * ρ)) := by
  have key := h.lintegral_sub_sq_le hT h₁ h₂ ht
  have hbd : ENNReal.ofReal (stabConst M T L α β₁ β₂)
        * ∫⁻ ω, ‖(WithLp.toLp 2 fun i => ξ₁ i ω - ξ₂ i ω : EuclideanSpace ℝ (Fin n))‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (√A * ρ) ^ 2 := by
    calc _ ≤ ENNReal.ofReal A * ∫⁻ _, ENNReal.ofReal ρ ^ 2 ∂P := by
          gcongr ?_ * ?_
          · exact ENNReal.ofReal_le_ofReal hA
          · refine lintegral_mono_ae (hξ.mono fun ω hω => ?_)
            rw [← ofReal_norm]
            gcongr
      _ ≤ _ := by
          rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            mul_pow]
          gcongr
          rcases le_total 0 A with hA0 | hA0
          · rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hA0]
          · simp [ENNReal.ofReal_of_nonpos hA0]
  have hone : ∀ {k : ℕ} {f : Ω → EuclideanSpace ℝ (Fin k)}, StronglyMeasurable f →
      ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (√A * ρ) ^ 2 →
      ∫⁻ ω, ‖f ω‖ₑ ∂P ≤ ENNReal.ofReal (√A * ρ) := by
    intro k f hf hle
    have h1 : eLpNorm f 1 P ≤ eLpNorm f 2 P :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hf.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm] at h1
    refine h1.trans ?_
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rwa [LevyStochCalc.BSDEJ.HilbertCell.eLpNorm_two_sq_eq_lintegral]
  have hXm := ((h₁.stronglyMeasurable_X t).mono ((enlJoint 𝒢₀ D h𝒢₀).le t)).sub
    ((h₂.stronglyMeasurable_X t).mono ((enlJoint 𝒢₀ D h𝒢₀).le t))
  have hYm := ((h₁.stronglyMeasurable_Y t).mono ((enlJoint 𝒢₀ D h𝒢₀).le t)).sub
    ((h₂.stronglyMeasurable_Y t).mono ((enlJoint 𝒢₀ D h𝒢₀).le t))
  rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (hone hXm (le_self_add.trans (key.trans hbd)))
    (hone hYm (le_add_self.trans (key.trans hbd)))

/-- The mean of the vector of the time integrals of the differences of two processes, when the
coordinates are dominated by `c (|δX| + |δY|)`. -/
theorem lintegral_enorm_toLp_setIntegral_le {k : ℕ} (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (h₁ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₁ X₁ Y₁ Z₁ U₁ γ₁)
    (h₂ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₂ X₂ Y₂ Z₂ U₂ γ₂)
    (hA : stabConst M T L α β₁ β₂ ≤ A) (hρ : 0 ≤ ρ)
    (hξ : ∀ᵐ ω ∂P, ‖(WithLp.toLp 2 fun i => ξ₁ i ω - ξ₂ i ω : EuclideanSpace ℝ (Fin n))‖ ≤ ρ)
    (hr : r ∈ Set.Icc 0 T) {β : Fin k → Ω → ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hβ : ∀ i, Measurable (Function.uncurry (β i)))
    (hβc : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ ω i, ‖β i ω s‖
      ≤ c * (‖stateVec X₁ s ω - stateVec X₂ s ω‖ + ‖stateVec Y₁ s ω - stateVec Y₂ s ω‖)) :
    ∫⁻ ω, ‖(WithLp.toLp 2 fun i => ∫ s in Set.Icc (0 : ℝ) r, β i ω s : EuclideanSpace ℝ (Fin k))‖ₑ
      ∂P ≤ ENNReal.ofReal (k * (c * (2 * (√A * ρ))) * r) := by
  have hm : ∀ i, Measurable fun ω => ∫ s in Set.Icc (0 : ℝ) r, β i ω s := fun i =>
    ((hβ i).stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Icc 0 r))).measurable
  have hXm : ∀ t, Measurable fun ω => ‖stateVec X₁ t ω - stateVec X₂ t ω‖ₑ := fun t =>
    (((h₁.stronglyMeasurable_X t).mono ((enlJoint 𝒢₀ D h𝒢₀).le t)).sub
      ((h₂.stronglyMeasurable_X t).mono ((enlJoint 𝒢₀ D h𝒢₀).le t))).enorm
  have hone : ∀ i, ∫⁻ ω, ‖∫ s in Set.Icc (0 : ℝ) r, β i ω s‖ₑ ∂P
      ≤ ENNReal.ofReal (c * (2 * (√A * ρ))) * ENNReal.ofReal r := fun i => by
    refine lintegral_enorm_setIntegral_le (hβ i) ?_
    filter_upwards [ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right hr.2) le_rfl) hβc,
      ae_restrict_mem measurableSet_Icc] with s hs hsr
    calc ∫⁻ ω, ‖β i ω s‖ₑ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal c * (‖stateVec X₁ s ω - stateVec X₂ s ω‖ₑ
            + ‖stateVec Y₁ s ω - stateVec Y₂ s ω‖ₑ) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
            (norm_nonneg _), ← ENNReal.ofReal_mul hc]
          exact ENNReal.ofReal_le_ofReal (hs ω i)
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (2 * (√A * ρ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hXm s)]
          gcongr
          exact h.lintegral_enorm_sub_le hT h₁ h₂ hA hρ hξ ⟨hsr.1, hsr.2.trans hr.2⟩
      _ = _ := (ENNReal.ofReal_mul hc).symm
  calc _ ≤ ∫⁻ ω, ∑ i, ‖∫ s in Set.Icc (0 : ℝ) r, β i ω s‖ₑ ∂P :=
        lintegral_mono fun ω => enorm_toLp_le_sum _
    _ = ∑ i, ∫⁻ ω, ‖∫ s in Set.Icc (0 : ℝ) r, β i ω s‖ₑ ∂P :=
        lintegral_finsetSum _ fun i _ => (hm i).enorm
    _ ≤ ∑ _ : Fin k, ENNReal.ofReal (c * (2 * (√A * ρ))) * ENNReal.ofReal r :=
        Finset.sum_le_sum fun i _ => hone i
    _ = _ := by
        have hq : 0 ≤ c * (2 * (√A * ρ)) := by positivity
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc]

/-- **The integrated difference of the drivers** along two solutions whose initial data differ by
at most `ρ` is of order `ρ r` in mean. -/
theorem lintegral_driver_sub_le (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (h₁ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₁ X₁ Y₁ Z₁ U₁ γ₁)
    (h₂ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₂ X₂ Y₂ Z₂ U₂ γ₂)
    (hA : stabConst M T L α β₁ β₂ ≤ A) (hρ : 0 ≤ ρ)
    (hξ : ∀ᵐ ω ∂P, ‖(WithLp.toLp 2 fun i => ξ₁ i ω - ξ₂ i ω : EuclideanSpace ℝ (Fin n))‖ ≤ ρ)
    (hr : r ∈ Set.Icc 0 T) :
    ∫⁻ ω, ‖(WithLp.toLp 2 fun k => ∫ s in Set.Icc (0 : ℝ) r,
        (driverProc P T M.coeffs X₁ Y₁ Z₁ U₁ k ω s - driverProc P T M.coeffs X₂ Y₂ Z₂ U₂ k ω s) :
        EuclideanSpace ℝ (Fin m))‖ₑ ∂P
      ≤ ENNReal.ofReal (m * (L * (2 * (√A * ρ))) * r) := by
  refine h.lintegral_enorm_toLp_setIntegral_le hT h₁ h₂ hA hρ hξ hr h.L_nonneg
    (fun k => (h₁.linearBSDEJ k).φ_meas.sub (h₂.linearBSDEJ k).φ_meas) ?_
  filter_upwards [h.lip, ae_restrict_mem measurableSet_Icc] with s hs hsT ω k
  rw [driverProc_of_mem hsT, driverProc_of_mem hsT]
  refine le_trans ?_ ((le_add_of_nonneg_left (norm_nonneg _)).trans
    (hs (stateVec X₁ s ω) (stateVec X₂ s ω) (stateVec Y₁ s ω) (stateVec Y₂ s ω)))
  exact PiLp.norm_apply_le (M.f s (stateVec X₁ s ω) (stateVec Y₁ s ω)
    - M.f s (stateVec X₂ s ω) (stateVec Y₂ s ω)) k

/-- **The integrated difference of the drifts of `S = X + κ Gᵀ Y`** along two solutions whose
initial data differ by at most `ρ` is of order `ρ r` in mean. -/
theorem lintegral_stateDrift_sub_le (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (h₁ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₁ X₁ Y₁ Z₁ U₁ γ₁)
    (h₂ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₂ X₂ Y₂ Z₂ U₂ γ₂)
    (hA : stabConst M T L α β₁ β₂ ≤ A) (hρ : 0 ≤ ρ)
    (hξ : ∀ᵐ ω ∂P, ‖(WithLp.toLp 2 fun i => ξ₁ i ω - ξ₂ i ω : EuclideanSpace ℝ (Fin n))‖ ≤ ρ)
    (hr : r ∈ Set.Icc 0 T) :
    ∫⁻ ω, ‖(WithLp.toLp 2 fun i => ∫ s in Set.Icc (0 : ℝ) r,
        (M.stateDrift T X₁ Y₁ i ω s - M.stateDrift T X₂ Y₂ i ω s) : EuclideanSpace ℝ (Fin n))‖ₑ ∂P
      ≤ ENNReal.ofReal (n * ((1 + M.κ * ‖GX M.Gᵀ‖) * L * (2 * (√A * ρ))) * r) := by
  have hκ := h.κ_nonneg
  have hL := h.L_nonneg
  refine h.lintegral_enorm_toLp_setIntegral_le hT h₁ h₂ hA hρ hξ hr (by positivity)
    (fun i => (linearFSDEJ_stateS h₁ hT.le i).b_meas.sub (linearFSDEJ_stateS h₂ hT.le i).b_meas) ?_
  filter_upwards [h.lip, ae_restrict_mem measurableSet_Icc] with s hs hsT ω i
  have hs' := hs (stateVec X₁ s ω) (stateVec X₂ s ω) (stateVec Y₁ s ω) (stateVec Y₂ s ω)
  simp only [stateDrift, Set.indicator_of_mem hsT]
  set B₁ := M.b s (stateVec X₁ s ω) (stateVec Y₁ s ω)
  set B₂ := M.b s (stateVec X₂ s ω) (stateVec Y₂ s ω)
  set F₁ := M.f s (stateVec X₁ s ω) (stateVec Y₁ s ω)
  set F₂ := M.f s (stateVec X₂ s ω) (stateVec Y₂ s ω)
  calc ‖(B₁ - M.κ • GX M.Gᵀ F₁) i - (B₂ - M.κ • GX M.Gᵀ F₂) i‖
      ≤ ‖(B₁ - M.κ • GX M.Gᵀ F₁) - (B₂ - M.κ • GX M.Gᵀ F₂)‖ :=
        PiLp.norm_apply_le ((B₁ - M.κ • GX M.Gᵀ F₁) - (B₂ - M.κ • GX M.Gᵀ F₂)) i
    _ = ‖(B₁ - B₂) - M.κ • GX M.Gᵀ (F₁ - F₂)‖ := by
        rw [map_sub, smul_sub]
        congr 1
        abel
    _ ≤ ‖B₁ - B₂‖ + M.κ * (‖GX M.Gᵀ‖ * ‖F₁ - F₂‖) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hκ]
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 + M.κ * ‖GX M.Gᵀ‖) * (‖B₁ - B₂‖ + ‖F₁ - F₂‖) := by
        have : 0 ≤ M.κ * ‖GX M.Gᵀ‖ := by positivity
        nlinarith [norm_nonneg (B₁ - B₂), norm_nonneg (F₁ - F₂)]
    _ ≤ (1 + M.κ * ‖GX M.Gᵀ‖) * L * (‖stateVec X₁ s ω - stateVec X₂ s ω‖
          + ‖stateVec Y₁ s ω - stateVec Y₂ s ω‖) := by
        rw [mul_assoc]
        gcongr

end Admissible

end MatchingData

end APosteriori
