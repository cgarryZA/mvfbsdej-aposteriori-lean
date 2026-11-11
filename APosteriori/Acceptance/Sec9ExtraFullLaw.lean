/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec9ExtraFullLaw
import APosteriori.FullTupleReference
import APosteriori.HVecEnlTheorems
import APosteriori.Acceptance.Sec8FullLaw

/-!
# §7.1.2 of the a-posteriori paper, the drift of the full-tuple-law benchmark: proofs

## Main statements

* `APosteriori.Acceptance.sec9_fulllaw_drift` — the drift moves by
  `λ_Z 𝔼[δZᵢ] + λ_U 𝔼[∫_E δUᵢ dν]`, and `sec9_fulllaw_drift_hypotheses` — its hypotheses hold
  at an exact solution of the printed data with a nonzero shift of its Brownian integrand.
-/

open MeasureTheory ProbabilityTheory Filter WithLp

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver MVFBSDEJ.Law APosteriori.Law
  MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
  APosteriori.WellPosedness.System

universe u v w

namespace Sec9FullLawAux

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
  [MeasurableSpace.CountablyGenerated E] {N : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 ν))}

/-- The coordinate of the full-tuple statistic, a continuous linear functional on `H`. -/
noncomputable def statL (lX lY lZ lU : ℝ) : TupleH ν 1 1 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
    (correctedFullTupleStat ν lX lY lZ lU)

/-- The statistic at a node state, in the coordinates of the tuple. -/
theorem statL_nodeState (lX lY lZ lU : ℝ) (Ψ : HVecTuple D 1 1) (i : Fin N) (ω : Ω) :
    statL lX lY lZ lU (Ψ.nodeState i ω) = lX * (Ψ.fwd 0).X i.castSucc ω
      + lY * (Ψ.bwd 0).Y i.castSucc ω + lZ * ((Ψ.bwd 0).Z i ω).fst 0
      + lU * ∫ e, ((Ψ.bwd 0).Z i ω).snd e ∂ν := by
  have h1 : (Ψ.zuAt i ω).fst (0, 0) = ((Ψ.bwd 0).Z i ω).fst 0 :=
    (HVecTuple.fst_Z_apply (Θ := Ψ) i ω 0 0).symm
  have h2 : (∫ e, (Ψ.zuAt i ω).snd e ∂ν) 0 = ∫ e, ((Ψ.bwd 0).Z i ω).snd e ∂ν := by
    have hc := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      |>.integral_comp_comm ((Lp.memLp (Ψ.zuAt i ω).snd).integrable one_le_two)
    simp only [PiLp.proj_apply] at hc
    rw [← hc, integral_congr_ae (coeFn_lpCoord (0 : Fin 1) (Ψ.zuAt i ω).snd).symm,
      ← HVecTuple.snd_Z_eq (Θ := Ψ)]
  simp only [statL, ContinuousLinearMap.comp_apply, PiLp.proj_apply, correctedFullTupleStat_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, HVecTuple.nodeState, HVecTuple.xAt_apply,
    HVecTuple.yAt_apply, matOneEquiv_apply, h1, h2]

/-- The drift of the full-tuple benchmark at a node state is the mean of the statistic minus
`β₁ Yᵢ`. -/
theorem evalB_eq_integral {β₁ β₂ lX lY lZ lU T : ℝ} {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)}
    {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν} (Ψ : HVecTuple D 1 1) (i : Fin N) (ω : Ω) :
    Ψ.evalB (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) T i 0 ω
      = ∫ ω', statL lX lY lZ lU (Ψ.nodeState i ω') ∂μ - β₁ * (Ψ.bwd 0).Y i.castSucc ω := by
  rw [HVecTuple.evalB_fullTuple, HVecTuple.fullStat, tupleMean_lawP2 (Ψ.memLp_nodeState i)]
  change statL lX lY lZ lU (∫ ω', Ψ.nodeState i ω' ∂μ) - _ = _
  rw [← (statL lX lY lZ lU).integral_comp_comm ((Ψ.memLp_nodeState i).integrable one_le_two)]

theorem integrable_statL (lX lY lZ lU : ℝ) (Ψ : HVecTuple D 1 1) (i : Fin N) :
    Integrable (fun ω => statL lX lY lZ lU (Ψ.nodeState i ω)) μ :=
  (statL lX lY lZ lU).integrable_comp ((Ψ.memLp_nodeState i).integrable one_le_two)

end Sec9FullLawAux

open Sec9FullLawAux in
/-- §7.1.2, the drift of the full-tuple-law benchmark under a perturbation of the integrands. -/
theorem sec9_fulllaw_drift : APosteriori.PaperSpec.sec9_fulllaw_drift.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T N hτ β₁ β₂ lX lY lZ lU σ₀ h₀ Θπ Θ hX hY i
  set Ψ := Θ.toTuple with hΨ
  have hz : ∀ (Φ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
      Integrable (fun ω => ((Φ.bwd 0).Z i ω).fst 0) P := fun Φ => by
    refine (integrable_statL 0 0 1 0 Φ i).congr (Eventually.of_forall fun ω => ?_)
    simp only [statL_nodeState]
    ring
  have hu : ∀ (Φ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
      Integrable (fun ω => ∫ e, ((Φ.bwd 0).Z i ω).snd e ∂ν) P := fun Φ => by
    refine (integrable_statL 0 0 0 1 Φ i).congr (Eventually.of_forall fun ω => ?_)
    simp only [statL_nodeState]
    ring
  have hdiff : ∫ ω', statL lX lY lZ lU (Ψ.nodeState i ω') ∂P
      - ∫ ω', statL lX lY lZ lU (Θπ.nodeState i ω') ∂P
      = lZ * ∫ ω', ((Θ.Z 0 i ω').fst 0 - ((Θπ.bwd 0).Z i ω').fst 0) ∂P
        + lU * ∫ ω', ∫ e, ((Θ.Z 0 i ω').snd e - ((Θπ.bwd 0).Z i ω').snd e) ∂ν ∂P := by
    change _ = lZ * ∫ ω', (((Ψ.bwd 0).Z i ω').fst 0 - ((Θπ.bwd 0).Z i ω').fst 0) ∂P
        + lU * ∫ ω', ∫ e, (((Ψ.bwd 0).Z i ω').snd e - ((Θπ.bwd 0).Z i ω').snd e) ∂ν ∂P
    rw [← integral_sub (integrable_statL _ _ _ _ Ψ i) (integrable_statL _ _ _ _ Θπ i)]
    have hinner : ∀ ω', ∫ e, (((Ψ.bwd 0).Z i ω').snd e - ((Θπ.bwd 0).Z i ω').snd e) ∂ν
        = ∫ e, ((Ψ.bwd 0).Z i ω').snd e ∂ν - ∫ e, ((Θπ.bwd 0).Z i ω').snd e ∂ν := fun ω' =>
      integral_sub ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two)
    simp only [hinner]
    have hA : Integrable (fun a => lZ * ((Ψ.bwd 0).Z i a).fst 0
        - lZ * ((Θπ.bwd 0).Z i a).fst 0) P := ((hz Ψ).const_mul _).sub ((hz Θπ).const_mul _)
    have hB : Integrable (fun a => lU * ∫ e, ((Ψ.bwd 0).Z i a).snd e ∂ν
        - lU * ∫ e, ((Θπ.bwd 0).Z i a).snd e ∂ν) P :=
      ((hu Ψ).const_mul _).sub ((hu Θπ).const_mul _)
    rw [integral_sub (hz Ψ) (hz Θπ), integral_sub (hu Ψ) (hu Θπ), mul_sub, mul_sub,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hz Ψ).const_mul _) ((hz Θπ).const_mul _),
      ← integral_sub ((hu Ψ).const_mul _) ((hu Θπ).const_mul _),
      ← integral_add hA hB]
    refine integral_congr_ae ?_
    filter_upwards [hX i.castSucc, hY i.castSucc] with ω h1 h2
    simp only [statL_nodeState]
    change lX * Θ.X 0 i.castSucc ω + lY * Θ.Y 0 i.castSucc ω + lZ * (Θ.Z 0 i ω).fst 0
        + lU * ∫ e, (Θ.Z 0 i ω).snd e ∂ν - _ = _
    rw [h1, h2]
    change _ = lZ * (Θ.Z 0 i ω).fst 0 - lZ * ((Θπ.bwd 0).Z i ω).fst 0
      + (lU * ∫ e, (Θ.Z 0 i ω).snd e ∂ν - lU * ∫ e, ((Θπ.bwd 0).Z i ω).snd e ∂ν)
    ring
  filter_upwards [hY i.castSucc] with ω hω
  rw [evalB_eq_integral, evalB_eq_integral, ← hdiff]
  change _ - β₁ * Θ.Y 0 i.castSucc ω - _ = _
  rw [hω]
  ring

/-- **The hypotheses of the drift identity hold at the printed data, with a nonzero
perturbation.** At the exact solution of `sec8_fulllaw_reference_hypotheses` (one mark,
`ν(E) = 1`, `κ_F = κ_B = 1`, `(λ_X, λ_Y, λ_Z, λ_U) = (0.15, 0.10, 0.08, 0.06)`,
`σ₀ = h₀ = 1/2`, `T = 1`), the candidate whose Brownian integrand is shifted by `1` has the
forward and backward states of the exact solution and `𝔼[δZᵢ] = 1` at every step. -/
theorem sec9_fulllaw_drift_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac ()))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (Θπ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1)
      (Θ : HVecCand (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      Θπ.IsScheme
      ∧ Θπ.Follows (correctedFullTupleCoeffs (Measure.dirac ()) 1 1 (3 / 20) (1 / 10) (2 / 25)
          (3 / 50) (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac ()) (EuclideanSpace.single 0 (1 / 2)))) 1
      ∧ (∀ k, Θ.X 0 k =ᵐ[P] (Θπ.fwd 0).X k) ∧ (∀ k, Θ.Y 0 k =ᵐ[P] (Θπ.bwd 0).Y k)
      ∧ ∀ i : Fin N, ∫ ω, ((Θ.Z 0 i ω).fst 0 - ((Θπ.bwd 0).Z i ω).fst 0) ∂P = 1 := by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, -, Θπ, -, -, hs, hf, -, -⟩ :=
    sec8_fulllaw_reference_hypotheses
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θπ,
    Θπ.cand.shiftZ fun _ => WithLp.toLp 2 (EuclideanSpace.single 0 1, 0), hs, hf,
    fun _ => EventuallyEq.rfl, fun _ => EventuallyEq.rfl, fun i => ?_⟩
  change ∫ ω, (((Θπ.bwd 0).Z i ω + WithLp.toLp 2 (EuclideanSpace.single 0 1, 0)).fst 0
    - ((Θπ.bwd 0).Z i ω).fst 0) ∂P = 1
  simp

end APosteriori.Acceptance
