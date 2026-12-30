/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Matching.Rate
import APosteriori.Uniform.AprioriBound

/-!
# The energies of the drift and of the driver by the size of the solution

## Main statements

* `energy_drift_add_driver_le` — `𝔼 ∫₀ᵀ (|b|² + |f|²) dt` along a solution, by the size of the
  solution and the origin values of the coefficients.
* `MatchingData.sum_energy_stateDrift_le` — the energy of the drift of `S = X + κ Gᵀ Y`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc Topology
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.BrownianPoisson
open MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.Existence
open LevyStochCalc.BSDEJ.HilbertCell LevyStochCalc.Poisson.Compensated LevyStochCalc.Probability

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {T L α β₁ β₂ : ℝ}
  {M : MatchingData ν n m d}

section Energy

variable {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {C : Coeffs ν n m d}
  {ξ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **The energies of the drift and of the driver along a solution**: `𝔼 ∫₀ᵀ (|b|² + |f|²) dt` is
at most `20 (2L)² (T + 1)` times the size of the solution plus `2 ∫₀ᵀ ∑_ψ |ψ(s, 0, δ₀)|² ds`. -/
theorem energy_drift_add_driver_le (h : Solves D ℱ hℱW hℱN T C ξ X Y Z U γ) (hT : 0 ≤ T)
    (hJ : JointBorel T C) (h23 : Assumption23 ℱ P T L C) :
    ∑ i, Brownian.Ito.energy P T (driftProc P T C X Y Z U i)
        + ∑ k, Brownian.Ito.energy P T (driverProc P T C X Y Z U k)
      ≤ ENNReal.ofReal (20 * (2 * L) ^ 2) * ((ENNReal.ofReal T + 1) * supSize P ν T X Y Z U)
        + 2 * ∫⁻ s in Set.Icc (0 : ℝ) T, originSq C s := by
  have hΘ := ProgTuple.of_legs h.linearFSDEJ h.linearBSDEJ
  have hC : CoeffBorel T C := (jointBorel_iff.mp hJ).1.toCoeffBorel
  have key := hΘ.coeffEnergy_le (fun i => (h.linearFSDEJ i).energy_state_ne_top hT)
    (fun k => ((h.linearBSDEJ k).linearFSDEJ (EventuallyEq.refl _ _) hT).energy_state_ne_top hT)
    (hC.crossEval hΘ) h23.interior.diagonalLipschitz_two_mul
  refine le_trans ?_ (key.trans ?_)
  · gcongr
    rw [add_assoc]
    exact le_self_add
  · gcongr
    have hX := sum_energy_le_mul_lintegral_biSup_esq (P := P) (T := T) X
    have hY := sum_energy_le_mul_lintegral_biSup_esq (P := P) (T := T) Y
    refine (add_le_add hX (add_le_add_left (add_le_add_left hY _) _)).trans ?_
    unfold supSize
    set a := ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, esq (fun i => X i t ω)) ∂P
    set b := ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, esq (fun k => Y k t ω)) ∂P
    set c := ∑ k, ∑ j, Brownian.Ito.energy P T (fun ω s => Z k s ω j)
    set e := ∑ k, Poisson.Compensated.markedEnergy P ν T (fun ω s e => U k s ω e)
    calc _ = ENNReal.ofReal T * (a + b) + (c + e) := by ring
      _ ≤ ENNReal.ofReal T * (a + b + c + e) + (a + b + c + e) := by
          gcongr ENNReal.ofReal T * ?_ + ?_
          · rw [add_assoc (a + b)]
            exact le_self_add
          · rw [add_assoc (a + b)]
            exact le_add_self
      _ = _ := by ring

namespace MatchingData

/-- **The energy of the drift of `S = X + κ Gᵀ Y`** by those of the drift and of the driver. -/
theorem sum_energy_stateDrift_le (h : Solves D ℱ hℱW hℱN T M.coeffs ξ X Y Z U γ) :
    ∑ i, ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖M.stateDrift T X Y i ω s‖ₑ ^ 2 ∂volume ∂P
      ≤ (2 + 2 * n * ‖M.κ • GX M.Gᵀ‖ₑ ^ 2)
        * (∑ i, Brownian.Ito.energy P T (driftProc P T M.coeffs X Y Z U i)
          + ∑ k, Brownian.Ito.energy P T (driverProc P T M.coeffs X Y Z U k)) := by
  set c := ‖M.κ • GX M.Gᵀ‖ₑ ^ 2
  set B := fun i => Brownian.Ito.energy P T (driftProc P T M.coeffs X Y Z U i)
  set F := fun k => Brownian.Ito.energy P T (driverProc P T M.coeffs X Y Z U k)
  have hpt : ∀ i ω, ∀ s ∈ Set.Icc 0 T, ‖M.stateDrift T X Y i ω s‖ₑ ^ 2
      ≤ 2 * ‖driftProc P T M.coeffs X Y Z U i ω s‖ₑ ^ 2
        + 2 * c * ∑ k, ‖driverProc P T M.coeffs X Y Z U k ω s‖ₑ ^ 2 := by
    intro i ω s hs
    set f := M.f s (stateVec X s ω) (stateVec Y s ω)
    have e1 : M.stateDrift T X Y i ω s = driftProc P T M.coeffs X Y Z U i ω s
        - ((M.κ • GX M.Gᵀ) f) i := by
      simp only [stateDrift, driftProc, Set.indicator_of_mem hs]
      rfl
    have e2 : ∑ k, ‖driverProc P T M.coeffs X Y Z U k ω s‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
      have h1 := enorm_toLp_sq fun k => driverProc P T M.coeffs X Y Z U k ω s
      simp only [← enorm_eq_nnnorm] at h1
      rw [← h1]
      congr 2
      ext k
      simp only [driverProc, Set.indicator_of_mem hs]
      rfl
    rw [e1, e2]
    refine (enorm_sub_sq_le _ _).trans ?_
    rw [mul_assoc 2 c, ← mul_pow]
    gcongr
    exact (PiLp.enorm_apply_le ((M.κ • GX M.Gᵀ) f) i).trans ((M.κ • GX M.Gᵀ).le_opENorm f)
  have hi : ∀ i, ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖M.stateDrift T X Y i ω s‖ₑ ^ 2 ∂volume ∂P
      ≤ 2 * B i + 2 * c * ∑ k, F k := by
    intro i
    have hbm : Measurable fun q : Ω × ℝ => ‖driftProc P T M.coeffs X Y Z U i q.1 q.2‖ₑ ^ 2 :=
      (h.linearFSDEJ i).b_meas.enorm.pow_const 2
    have hfm : ∀ k, Measurable fun q : Ω × ℝ =>
        ‖driverProc P T M.coeffs X Y Z U k q.1 q.2‖ₑ ^ 2 := fun k =>
      (h.linearBSDEJ k).φ_meas.enorm.pow_const 2
    have hSm := Finset.measurable_sum Finset.univ fun k _ => hfm k
    calc _ ≤ ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, (2 * ‖driftProc P T M.coeffs X Y Z U i ω s‖ₑ ^ 2
          + 2 * c * ∑ k, ‖driverProc P T M.coeffs X Y Z U k ω s‖ₑ ^ 2) ∂volume ∂P :=
          lintegral_mono fun ω => setLIntegral_mono' measurableSet_Icc (hpt i ω)
      _ = ∫⁻ q, (2 * ‖driftProc P T M.coeffs X Y Z U i q.1 q.2‖ₑ ^ 2
          + 2 * c * ∑ k, ‖driverProc P T M.coeffs X Y Z U k q.1 q.2‖ₑ ^ 2)
            ∂(P.prod (volume.restrict (Set.Icc 0 T))) :=
          (lintegral_prod _ ((hbm.const_mul 2).add (hSm.const_mul _)).aemeasurable).symm
      _ = _ := by
          rw [lintegral_add_left (hbm.const_mul 2), lintegral_const_mul _ hbm,
            lintegral_const_mul _ hSm, lintegral_finsetSum _ fun k _ => hfm k,
            lintegral_prod _ hbm.aemeasurable]
          simp only [fun k => lintegral_prod _ (hfm k).aemeasurable (μ := P)
            (ν := volume.restrict (Set.Icc 0 T))]
          rfl
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  calc _ = 2 * ∑ i, B i + 2 * n * c * ∑ k, F k := by ring
    _ ≤ (2 + 2 * n * c) * ∑ i, B i + (2 + 2 * n * c) * ∑ k, F k := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = _ := by ring

end MatchingData

end Energy

end APosteriori
