/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.WellPosedness.Stability.LinearInitialWeight
import LevyStochCalc.Driver.JointRange

/-!
# The linear forward equation with jumps on a shorter horizon

A solution of the linear forward equation on `[0, T]` solves it on `[0, T']`, `T' ≤ T`, with any
admissible integrands that agree with the given ones almost everywhere on `[0, T']`. Its terminal
value is the sum of the initial value, the integral of the drift and a joint stochastic integral;
the last has mean zero against bounded weights known at time `0`.

## Main statements

* `LinearFSDEJ.congr_of_ae`.
* `LinearFSDEJ.exists_jointIntegral`, `LinearFSDEJ.integral_mul_sub_eq_zero`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MVFBSDEJ.WellPosedness.Stability

open LevyStochCalc.BSDEJ.Solves LevyStochCalc MVFBSDEJ.WellPosedness.BrownianPoisson
open LevyStochCalc.Probability MVFBSDEJ.WellPosedness.Existence

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {T T' : ℝ} {ξ₀ : Ω → ℝ} {b b' : Ω → ℝ → ℝ} {X : ℝ → Ω → ℝ} {σ σ' : ℝ → Ω → (Fin d → ℝ)}
  {γ γ' : ℝ → Ω → E → ℝ}

namespace LinearFSDEJ

/-- **The linear forward equation depends on its integrands up to null sets**, and restricts to
shorter horizons. -/
theorem congr_of_ae (h : LinearFSDEJ D ℱ hℱW hℱN T ξ₀ b X σ γ) (hT' : T' ≤ T)
    (σ_meas : ∀ j : Fin d, Measurable (Function.uncurry fun ω s => σ' s ω j))
    (σ_prog : ∀ j : Fin d, ProgressivelyMeasurable ℱ fun ω s => σ' s ω j)
    (σ_vanish : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T' → σ' s ω = 0)
    (γ_meas : Measurable fun p : Ω × ℝ × E => γ' p.2.1 p.1 p.2.2)
    (γ_prog : MarkedProgressivelyMeasurable ℱ fun ω s e => γ' s ω e)
    (γ_vanish : ∀ ω s e, s ∉ Set.Icc (0 : ℝ) T' → γ' s ω e = 0)
    (b_meas : Measurable (Function.uncurry b')) (b_prog : ProgressivelyMeasurable ℱ b')
    (b_vanish : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T' → b' ω s = 0)
    (hσ : ∀ j, ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T')), σ s ω j = σ' s ω j)
    (hγ : ∀ᵐ q ∂(Poisson.Compensated.markedEnergyMeasure P ν T'),
      γ q.2.1 q.1 q.2.2 = γ' q.2.1 q.1 q.2.2)
    (hb : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T')), b ω s = b' ω s) :
    LinearFSDEJ D ℱ hℱW hℱN T' ξ₀ b' X σ' γ' := by
  have hen : ∀ {A B : Ω → ℝ → ℝ}, Brownian.Ito.energy P T A ≠ ⊤ →
      (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T')), A ω s = B ω s) →
      Brownian.Ito.energy P T' B ≠ ⊤ := by
    intro A B hA hAB
    refine ne_top_of_le_ne_top hA (?_ : _ ≤ Brownian.Ito.energy P T A)
    refine le_trans (le_of_eq ?_) (lintegral_mono fun ω =>
      lintegral_mono_set (Set.Icc_subset_Icc_right hT'))
    refine lintegral_congr_ae ?_
    filter_upwards [hAB] with ω hω
    exact lintegral_congr_ae (hω.mono fun s hs => by simp only [hs])
  have hσq := fun j => hen (h.σ_sq j) (hσ j)
  have hγq : Poisson.Compensated.markedEnergy P ν T' (fun ω s e => γ' s ω e) ≠ ⊤ := by
    have h1 := Poisson.Compensated.markedEnergy_eq_eLpNorm_sq (P := P) (ν := ν)
      (φ := fun ω s e => γ' s ω e) γ_meas T'
    have h2 := Poisson.Compensated.markedEnergy_eq_eLpNorm_sq (P := P) (ν := ν)
      (φ := fun ω s e => γ s ω e) h.γ_meas T'
    rw [h1, ← eLpNorm_congr_ae hγ, ← h2]
    exact ne_top_of_le_ne_top h.γ_sq (lintegral_mono fun ω =>
      lintegral_mono_set (Set.Icc_subset_Icc_right hT'))
  refine
    { σ_meas := σ_meas
      σ_prog := σ_prog
      σ_vanish := σ_vanish
      σ_sq := hσq
      γ_meas := γ_meas
      γ_prog := γ_prog
      γ_vanish := γ_vanish
      γ_sq := hγq
      b_meas := b_meas
      b_prog := b_prog
      b_vanish := b_vanish
      b_sq := hen h.b_sq hb
      ξ₀_sq := h.ξ₀_sq
      X_adapted := h.X_adapted
      X_rightCont := h.X_rightCont
      eqn := fun t ht => ?_ }
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T' := Set.Icc_subset_Icc_right ht.2
  have hres : volume.restrict (Set.Icc (0 : ℝ) t) ≤ volume.restrict (Set.Icc (0 : ℝ) T') :=
    Measure.restrict_mono hsub le_rfl
  have hI : ∀ᵐ ω ∂P, ∫ s in Set.Icc (0 : ℝ) t, b ω s = ∫ s in Set.Icc (0 : ℝ) t, b' ω s := by
    filter_upwards [hb] with ω hω
    exact integral_congr_ae (ae_mono hres hω)
  have hWN : ∀ᵐ ω ∂P, Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW σ
        h.σ_meas h.σ_prog (sq_int_global_of_vanishing h.σ_vanish h.σ_sq) t ω
      = Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW σ'
        σ_meas σ_prog (sq_int_global_of_vanishing σ_vanish hσq) t ω ∧
      Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => γ s ω' e) h.γ_meas h.γ_prog
        (marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq) t ω
      = Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => γ' s ω' e) γ_meas γ_prog
        (marked_sq_int_global_of_vanishing γ_vanish hγq) t ω := by
    rcases ht.1.eq_or_lt with rfl | ht0
    · filter_upwards [
        Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral_ae_zero_of_nonpos D.W ℱ hℱW σ
          h.σ_meas h.σ_prog (sq_int_global_of_vanishing h.σ_vanish h.σ_sq) le_rfl,
        Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral_ae_zero_of_nonpos D.W ℱ hℱW σ'
          σ_meas σ_prog (sq_int_global_of_vanishing σ_vanish hσq) le_rfl,
        Poisson.Compensated.stochasticIntegral_ae_zero_of_nonpos (φ := fun ω s e => γ s ω e) D.N
          hℱN h.γ_meas h.γ_prog (marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq) le_rfl,
        Poisson.Compensated.stochasticIntegral_ae_zero_of_nonpos (φ := fun ω s e => γ' s ω e) D.N
          hℱN γ_meas γ_prog (marked_sq_int_global_of_vanishing γ_vanish hγq) le_rfl]
        with ω h1 h2 h3 h4
      exact ⟨h1.trans h2.symm, h3.trans h4.symm⟩
    · have hW := ae_all_iff.2 fun j => Brownian.Ito.stochasticIntegralBrownian_congr_ae
        (D.W.W j) ℱ (hℱW j) (H₁ := fun ω s => σ s ω j) (H₂ := fun ω s => σ' s ω j)
        (h.σ_meas j) (h.σ_prog j) (sq_int_global_of_vanishing h.σ_vanish h.σ_sq j)
        (σ_meas j) (σ_prog j) (sq_int_global_of_vanishing σ_vanish hσq j) ht0
        ((hσ j).mono fun ω hω => ae_mono hres hω)
      have hm : Poisson.Compensated.markedEnergyMeasure P ν t
          ≤ Poisson.Compensated.markedEnergyMeasure P ν T' := by
        unfold Poisson.Compensated.markedEnergyMeasure
        gcongr
      filter_upwards [hW, Poisson.Compensated.stochasticIntegral_congr_ae D.N hℱN
        (fun ω s e => γ s ω e) (fun ω s e => γ' s ω e) h.γ_meas γ_meas h.γ_prog γ_prog
        (marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq)
        (marked_sq_int_global_of_vanishing γ_vanish hγq) ht0 (ae_mono hm hγ)] with ω h1 h2
      exact ⟨Finset.sum_congr rfl fun j _ => h1 j, h2⟩
  filter_upwards [h.eqn t ⟨ht.1, ht.2.trans hT'⟩, hI, hWN] with ω h1 h2 h3
  rw [h1, h2, h3.1, h3.2]

/-- **The terminal value of the linear forward equation as a joint stochastic integral.** -/
theorem exists_jointIntegral (h : LinearFSDEJ D ℱ hℱW hℱN T ξ₀ b X σ γ) (hT : 0 ≤ T) :
    ∃ (G : ∀ _ : Fin d, Brownian.Ito.HorizonIntegrand P ℱ T)
      (K : Poisson.Compensated.MarkedHorizonIntegrand P ν ℱ T),
      (∀ j ω s, (G j).toFun ω s = σ s ω j) ∧ (∀ ω s e, K.toFun ω s e = γ s ω e)
      ∧ X T =ᵐ[P] fun ω => ξ₀ ω + (∫ s in Set.Icc (0 : ℝ) T, b ω s)
          + Driver.LevyDriver.jointIntegral hℱW hℱN G K ω := by
  refine ⟨fun j => ⟨fun ω s => σ s ω j, h.σ_meas j, h.σ_prog j,
      fun ω s hs => congrFun (h.σ_vanish ω s hs) j, h.σ_sq j⟩,
    ⟨fun ω s e => γ s ω e, h.γ_meas, h.γ_prog, h.γ_vanish, h.γ_sq⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  filter_upwards [h.eqn T ⟨hT, le_rfl⟩] with ω hω
  rw [hω, add_assoc]
  rfl

/-- **The martingale part has mean zero against bounded weights known at time `0`.** -/
theorem integral_mul_sub_eq_zero (h : LinearFSDEJ D ℱ hℱW hℱN T ξ₀ b X σ γ) (hT : 0 ≤ T)
    {η : Ω → ℝ} {K : ℝ} (hη : ∀ t, StronglyMeasurable[ℱ t] η) (hK : ∀ ω, |η ω| ≤ K) :
    ∫ ω, η ω * (X T ω - ξ₀ ω - ∫ s in Set.Icc (0 : ℝ) T, b ω s) ∂P = 0 := by
  obtain ⟨G, J, -, -, hG⟩ := (h.mulInitial hη hK).exists_jointIntegral hT
  refine (integral_congr_ae ?_).trans
    (Driver.LevyDriver.integral_jointIntegral_eq_zero hℱW hℱN hT G J)
  filter_upwards [hG] with ω hω
  rw [integral_const_mul] at hω
  linear_combination hω

end LinearFSDEJ

end MVFBSDEJ.WellPosedness.Stability
