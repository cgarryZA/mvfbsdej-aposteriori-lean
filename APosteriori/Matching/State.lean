/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Matching.Flow
import APosteriori.WellPosedness.Stability.LinearCongr
import LevyStochCalc.Poisson.DeterministicKernel
import MVFBSDEJ.WellPosedness.System.JumpLeftEnergy

/-!
# The state with additive noise

Along a solution of the system of matching data, `S = X + κ Gᵀ Y` solves a linear forward equation
whose diffusion `σ₀` and jump coefficient `H₀` are constant: the feedback of the noise cancels.

## Main definitions

* `MatchingData.stateS`, `MatchingData.stateDrift` — the state `S` and its drift
  `b(t, X, Y) - κ Gᵀ f(t, X, Y)`.

## Main statements

* `MatchingData.linearFSDEJ_stateS` — the equation of `S`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.BrownianPoisson
open MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.Existence

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {T : ℝ}
  {M : MatchingData ν n m d} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}

/-- **A finite combination of solutions of linear forward equations** added to a solution. -/
theorem _root_.MVFBSDEJ.WellPosedness.Stability.LinearFSDEJ.add_sum {ι : Type*} {ξ₀ : Ω → ℝ}
    {b : Ω → ℝ → ℝ} {X : ℝ → Ω → ℝ} {σ : ℝ → Ω → (Fin d → ℝ)} {γ : ℝ → Ω → E → ℝ}
    {ξ' : ι → Ω → ℝ} {b' : ι → Ω → ℝ → ℝ} {X' : ι → ℝ → Ω → ℝ} {σ' : ι → ℝ → Ω → (Fin d → ℝ)}
    {γ' : ι → ℝ → Ω → E → ℝ} (h : LinearFSDEJ D ℱ hℱW hℱN T ξ₀ b X σ γ)
    (h' : ∀ k, LinearFSDEJ D ℱ hℱW hℱN T (ξ' k) (b' k) (X' k) (σ' k) (γ' k)) (hT : 0 ≤ T)
    (c : ι → ℝ) (s : Finset ι) :
    LinearFSDEJ D ℱ hℱW hℱN T (fun ω => ξ₀ ω + ∑ k ∈ s, c k * ξ' k ω)
      (fun ω t => b ω t + ∑ k ∈ s, c k * b' k ω t) (fun t ω => X t ω + ∑ k ∈ s, c k * X' k t ω)
      (fun t ω j => σ t ω j + ∑ k ∈ s, c k * σ' k t ω j)
      (fun t ω e => γ t ω e + ∑ k ∈ s, c k * γ' k t ω e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, add_zero] using h
  | insert a s ha ih =>
    have := ih.linComb (h' a) 1 (c a) hT
    simp only [one_mul] at this
    simp only [Finset.sum_insert ha]
    simp only [add_comm (c a * _), ← add_assoc]
    exact this

namespace MatchingData

variable [MeasurableSpace.CountablyGenerated E]

/-- The state `S = X + κ Gᵀ Y`, coordinatewise. -/
def stateS (M : MatchingData ν n m d) (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ) (i : Fin n)
    (t : ℝ) (ω : Ω) : ℝ :=
  X i t ω + ∑ k, M.κ * M.G k i * Y k t ω

/-- The drift `b(t, X, Y) - κ Gᵀ f(t, X, Y)` of the state `S` on `[0, T]`, zero off it. -/
noncomputable def stateDrift (M : MatchingData ν n m d) (T : ℝ) (X : Fin n → ℝ → Ω → ℝ)
    (Y : Fin m → ℝ → Ω → ℝ) (i : Fin n) (ω : Ω) (t : ℝ) : ℝ :=
  (Set.Icc 0 T).indicator (fun t => (M.b t (stateVec X t ω) (stateVec Y t ω)
    - M.κ • GX M.Gᵀ (M.f t (stateVec X t ω) (stateVec Y t ω))) i) t

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] mΩ in
theorem stateVec_stateS (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    stateVec (M.stateS X Y) t ω = stateVec X t ω + M.κ • GX M.Gᵀ (stateVec Y t ω) := by
  ext i
  simp [stateVec, stateS, GX_toLp, mulVec, dotProduct, Finset.mul_sum, mul_assoc]

variable {ξ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **The noise of `S` is additive**: the jump integrand of `X`, corrected by that of `Y`, is
`H₀`. -/
theorem ae_jumpProc_add_eq (h : Solves D ℱ hℱW hℱN T M.coeffs ξ X Y Z U γ) (i : Fin n) :
    ∀ᵐ q ∂(Poisson.Compensated.markedEnergyMeasure P ν T),
      jumpProc T γ i q.2.1 q.1 q.2.2 + ∑ k, M.κ * M.G k i * U k q.2.1 q.1 q.2.2
        = M.H₀ q.2.2 i := by
  have hγm := (h.linearFSDEJ i).γ_meas
  have hUm := fun k => (h.linearBSDEJ k).U_meas
  have hHm : Measurable fun e => M.H₀ e i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (Lp.stronglyMeasurable M.H₀).measurable
  refine ae_markedEnergyMeasure_of_ae_ae_ae
    (p := fun q => jumpProc T γ i q.2.1 q.1 q.2.2 + ∑ k, M.κ * M.G k i * U k q.2.1 q.1 q.2.2
      = M.H₀ q.2.2 i)
    (measurableSet_eq_fun
      (hγm.add (Finset.measurable_sum _ fun k _ => (hUm k).const_mul (M.κ * M.G k i)))
      (hHm.comp measurable_snd.snd)) ?_
  filter_upwards [h.jump_rep, h.ae_ae_memLp_jump, ae_restrict_mem measurableSet_Icc]
    with s h1 h2 hsT
  filter_upwards [h1, h2] with ω h3 h4
  set w := uLift ν fun e k => U k s ω e
  filter_upwards [h3, coeFn_uLift h4, Lp.coeFn_sub M.H₀ (M.κ • GU M.Gᵀ ν w),
    Lp.coeFn_smul M.κ (GU M.Gᵀ ν w), coeFn_GU M.Gᵀ ν w] with e e1 e2 e3 e4 e5
  rw [jumpProc_of_mem hsT]
  have e6 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) e1
  change _ = ((M.H₀ - M.κ • GU M.Gᵀ ν w : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) e) i at e6
  rw [e3, Pi.sub_apply, e4, Pi.smul_apply, e5, e2] at e6
  simp only [GX_toLp, PiLp.sub_apply, PiLp.smul_apply, mulVec, dotProduct, smul_eq_mul,
    Finset.mul_sum, transpose_apply, ← mul_assoc] at e6
  rw [show γ i s ω e = _ from e6, sub_add_cancel]

/-- **The equation of `S = X + κ Gᵀ Y`**: drift `b - κ Gᵀ f`, diffusion `σ₀` and jump coefficient
`H₀`. -/
theorem linearFSDEJ_stateS (h : Solves D ℱ hℱW hℱN T M.coeffs ξ X Y Z U γ) (hT : 0 ≤ T)
    (i : Fin n) :
    LinearFSDEJ D ℱ hℱW hℱN T (fun ω => ξ i ω + ∑ k, M.κ * M.G k i * Y k 0 ω)
      (M.stateDrift T X Y i) (M.stateS X Y i)
      (fun s _ j => (Set.Icc 0 T).indicator (fun _ => M.σ₀ (i, j)) s)
      (fun s _ e => (Set.Icc 0 T).indicator (fun _ => M.H₀ e i) s) := by
  have key := (h.linearFSDEJ i).add_sum
    (fun k => (h.linearBSDEJ k).linearFSDEJ (EventuallyEq.refl _ _) hT) hT
    (fun k => M.κ * M.G k i) Finset.univ
  have hHm : Measurable fun e => M.H₀ e i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (Lp.stronglyMeasurable M.H₀).measurable
  have hd : (fun ω t => driftProc P T M.coeffs X Y Z U i ω t
      + ∑ k, M.κ * M.G k i * -driverProc P T M.coeffs X Y Z U k ω t) = M.stateDrift T X Y i := by
    funext ω t
    by_cases ht : t ∈ Set.Icc 0 T
    · simp only [stateDrift, driftProc_of_mem ht, driverProc_of_mem ht, Set.indicator_of_mem ht]
      have e : ∀ y : EuclideanSpace ℝ (Fin m),
          (M.κ • GX M.Gᵀ y) i = ∑ k, M.κ * M.G k i * y k := fun y => by
        change M.κ * (M.Gᵀ *ᵥ y) i = _
        simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [PiLp.sub_apply, e]
      simp only [mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      rfl
    · simp [stateDrift, driftProc, driverProc, Set.indicator_of_notMem ht]
  have hσm : ∀ j, Measurable fun s : ℝ => (Set.Icc 0 T).indicator (fun _ => M.σ₀ (i, j)) s :=
    fun j => measurable_const.indicator measurableSet_Icc
  rw [← hd]
  refine key.congr_of_ae le_rfl (fun j => ?_) (fun j => ?_) (fun ω s hs => ?_) ?_ ?_
    (fun ω s e hs => Set.indicator_of_notMem hs _) key.b_meas key.b_prog key.b_vanish
    (fun j => Eventually.of_forall fun ω => (ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_)
    ?_ (Eventually.of_forall fun ω => Eventually.of_forall fun s => rfl)
  · exact (hσm j).comp measurable_snd
  · exact fun r => (((hσm j).indicator measurableSet_Iic).comp
      (@measurable_snd Ω ℝ (ℱ r) inferInstance)).stronglyMeasurable
  · funext j
    exact Set.indicator_of_notMem hs _
  · exact ((hHm.comp measurable_snd.snd).indicator
      (measurable_snd.fst (measurableSet_Icc (a := (0:ℝ)) (b := T))) :)
  · refine Poisson.Compensated.markedProgressivelyMeasurable_deterministic ℱ
      (k := fun p => (Set.Icc 0 T).indicator (fun _ => M.H₀ p.2 i) p.1) ?_
    exact ((hHm.comp measurable_snd).indicator
      (measurable_fst (measurableSet_Icc (a := (0:ℝ)) (b := T))) :)
  · simp only [diffusionProc_of_mem hs, Set.indicator_of_mem hs]
    change (M.σ₀ - M.κ • GZ M.Gᵀ (zMat Z ω s)) (i, j) + _ = _
    rw [PiLp.sub_apply, PiLp.smul_apply, zMat, GZ_toLp_apply]
    simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  · filter_upwards [ae_jumpProc_add_eq h i,
      Poisson.Compensated.ae_mem_Ioc_markedEnergyMeasure (P := P) (ν := ν) hT] with q hq hq'
    rw [Set.indicator_of_mem (Set.Ioc_subset_Icc_self hq')]
    exact hq

end MatchingData

end APosteriori
