/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.SlopeChain.Chain

/-!
# The candidate of the rotated chain

Rotating the chain `ζ` back by the time left `h_j`, the states

`X_j = ζ_j cosh h_j + V_j(ζ_j) sinh h_j`,  `Y_j = ζ_j sinh h_j + V_j(ζ_j) cosh h_j`,

the integrands `Z_i = G(h_i, p_i(ζ_i))` and the martingale `M_j = ∑_{i < j} cosh h_{i+1} m_i` form
a bare candidate of the discrete scheme with one forward, one backward and one noise coordinate.

## Main definitions

* `RotatedChain.cand` — the candidate.

## Main statements

* `RotatedChain.cand_X_zero` — its initial state is the initial datum.
* `RotatedChain.zuAt_cand_fst` — its integrand state.
* `RotatedChain.incr_mul_unit` — the increment of an integrand of the past given as a multiple of
  the unit integrand.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

universe u v w

namespace APosteriori.SlopeChain

open MVFBSDEJ LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ APosteriori.Slope
  MVFBSDEJ.WellPosedness.Enlarged

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {S : SlopeCoeff T}
  {N : ℕ} {g : ℝ → ℝ} {B : ℝ}

namespace RotatedChain

variable {𝒮 : SlopeScheme S N g B} {D : LevyDriver.{u, v, w} P 1 (0 : Measure E)} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {hτ : 0 < T / N} {ξ₀ : Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem memLp_smul_unit {a : Ω → ℝ} (ha : MemLp a 2 P) :
    MemLp (fun ω => a ω • unitIntegrand E) 2 P :=
  (ContinuousLinearMap.toSpanSingleton ℝ (unitIntegrand E)).comp_memLp' ha

theorem stronglyMeasurable_smul_unit {Ω' : Type*} {m : MeasurableSpace Ω'} {a : Ω' → ℝ}
    (ha : StronglyMeasurable a) : StronglyMeasurable fun ω => a ω • unitIntegrand E :=
  ha.smul_const _

/-- The increment of `a (1, 0)` over the cell is `a ΔW_i`, for `a` in the past. -/
theorem incr_mul_unit {a : Ω → ℝ} (i : Fin N) (ha : MemLp a 2 P)
    (ham : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] a) :
    (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr i (fun ω => a ω • unitIntegrand E)
      =ᵐ[P] fun ω => a ω * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω := by
  refine (incr_eq_mul_cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i (memLp_smul_unit ha)
    (stronglyMeasurable_smul_unit ham)).trans (ae_of_all _ fun ω => ?_)
  have e : (a ω • unitIntegrand E).fst 0 = a ω := by simp [unitIntegrand]
  simp only [e]

variable (Γ : RotatedChain 𝒮 D h𝒢₀ hind₀ hτ ξ₀) (hξ : MemLp ξ₀ 2 P)
  (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀)
include hξ hξm

/-- The observable along the chain is bounded and measurable with respect to the past. -/
theorem memLp_obs (i : Fin N) : MemLp (fun ω => 𝒮.obs i (Γ.ζ i.castSucc ω)) 2 P := by
  have hT := horizon_nonneg hτ
  refine MemLp.of_bound ((𝒮.continuous_obs hT i.isLt).comp_aestronglyMeasurable
    (Γ.memLp_ζ hξ hξm _).1) S.zs (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (𝒮.obs_nonneg hT i.isLt _)]
  exact 𝒮.obs_le hT i.isLt _

theorem stronglyMeasurable_obs (i : Fin N) :
    StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc]
      fun ω => 𝒮.obs i (Γ.ζ i.castSucc ω) :=
  (𝒮.continuous_obs (horizon_nonneg hτ) i.isLt).comp_stronglyMeasurable
    (Γ.stronglyMeasurable_ζ hξ hξm _)

/-- **The candidate of the rotated chain.** -/
noncomputable def cand : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1 :=
  have hdiff : ∀ (i : Fin N) (ω : Ω),
      cum (fun i : Fin N => Real.cosh (timeLeft T N (i + 1)) * Γ.dM i ω) i.succ
        - cum (fun i : Fin N => Real.cosh (timeLeft T N (i + 1)) * Γ.dM i ω) i.castSucc
      = Real.cosh (timeLeft T N (i + 1)) * Γ.dM i ω := fun i ω => by
    rw [cum_succ, add_sub_cancel_left]
  { X := fun _ j ω => Γ.ζ j ω * Real.cosh (timeLeft T N j)
      + 𝒮.V j (Γ.ζ j ω) * Real.sinh (timeLeft T N j)
    Y := fun _ j ω => Γ.ζ j ω * Real.sinh (timeLeft T N j)
      + 𝒮.V j (Γ.ζ j ω) * Real.cosh (timeLeft T N j)
    Z := fun _ i ω => 𝒮.obs i (Γ.ζ i.castSucc ω) • unitIntegrand E
    M := fun _ j ω => cum (fun i : Fin N => Real.cosh (timeLeft T N (i + 1)) * Γ.dM i ω) j
    memLp_X := fun _ j => ((Γ.memLp_ζ hξ hξm j).mul_const _).add
      ((Γ.memLp_V hξ hξm j).mul_const _)
    adapted_X := fun _ j => ((Γ.stronglyMeasurable_ζ hξ hξm j).mul_const _).add
      ((Γ.stronglyMeasurable_V hξ hξm j).mul_const _)
    memLp_Y := fun _ j => ((Γ.memLp_ζ hξ hξm j).mul_const _).add
      ((Γ.memLp_V hξ hξm j).mul_const _)
    adapted_Y := fun _ j => ((Γ.stronglyMeasurable_ζ hξ hξm j).mul_const _).add
      ((Γ.stronglyMeasurable_V hξ hξm j).mul_const _)
    memLp_Z := fun _ i => memLp_smul_unit (Γ.memLp_obs hξ hξm i)
    adapted_Z := fun _ i => stronglyMeasurable_smul_unit (Γ.stronglyMeasurable_obs hξ hξm i)
    memLp_M := fun _ j => memLp_finsetSum _ fun i _ => (Γ.memLp_dM hξ hξm _).const_mul _
    adapted_M := fun _ j => by
      refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
      exact ((Γ.stronglyMeasurable_dM hξ hξm _).const_mul _).mono
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).mono (Fin.le_def.2 i.isLt))
    M_zero := fun _ => ae_of_all _ fun ω => by simp
    M_mart := fun _ i => by
      simp only [hdiff]
      have h1 : P[fun ω => Real.cosh (timeLeft T N (i + 1)) * Γ.dM i ω
          | (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc]
          =ᵐ[P] Real.cosh (timeLeft T N (i + 1)) • P[Γ.dM i
            | (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] :=
        condExp_smul (Real.cosh (timeLeft T N (i + 1))) (Γ.dM i) _
      filter_upwards [h1, Γ.condExp_dM hξ hξm i] with ω h2 h3
      rw [h2, Pi.smul_apply, h3]
      simp
    M_orth := fun _ i U => by
      rw [← MemLp.toLp_sub]
      have e : MemLp.toLp _ ((memLp_finsetSum _ fun i _ => (Γ.memLp_dM hξ hξm _).const_mul _ :
          MemLp (fun ω => cum (fun i : Fin N => Real.cosh (timeLeft T N (i + 1)) * Γ.dM i ω)
            i.succ) 2 P).sub (memLp_finsetSum _ fun i _ => (Γ.memLp_dM hξ hξm _).const_mul _ :
          MemLp (fun ω => cum (fun i : Fin N => Real.cosh (timeLeft T N (i + 1)) * Γ.dM i ω)
            i.castSucc) 2 P))
          = Real.cosh (timeLeft T N (i + 1)) • (Γ.memLp_dM hξ hξm i).toLp _ := by
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun ω => hdiff i ω)
      refine (congrArg (inner ℝ _) e).trans ?_
      rw [inner_smul_right, Γ.inner_step_I_dM hξ hξm i U, mul_zero] }

/-- The initial state of the candidate is the initial datum. -/
theorem cand_X_zero (ω : Ω) : (Γ.cand hξ hξm).X 0 0 ω = ξ₀ ω := by
  have h := 𝒮.initial_start (horizon_nonneg hτ) (ξ₀ ω)
  change Γ.ζ 0 ω * _ + 𝒮.V 0 (Γ.ζ 0 ω) * _ = _
  rw [Γ.ζ_zero]
  exact h

theorem cand_Z_fst (i : Fin N) (ω : Ω) :
    ((Γ.cand hξ hξm).Z 0 i ω).fst 0 = 𝒮.obs i (Γ.ζ i.castSucc ω) := by
  change (𝒮.obs i (Γ.ζ i.castSucc ω) • unitIntegrand E).fst 0 = _
  simp [unitIntegrand]

/-- The integrand state of the candidate. -/
theorem zuAt_cand_fst (i : Fin N) (ω : Ω) :
    ((Γ.cand hξ hξm).toTuple.zuAt i ω).fst (0, 0) = 𝒮.obs i (Γ.ζ i.castSucc ω) := by
  have h := (Γ.cand hξ hξm).toTuple.integrandCoordEquiv_zuAt i ω 0
  rw [integrandCoordEquiv_apply] at h
  have h1 := congrArg (fun w : LevyL2Integrand 1 (0 : Measure E) => w.fst 0) h
  exact h1.trans (Γ.cand_Z_fst hξ hξm i ω)

end RotatedChain

end APosteriori.SlopeChain
