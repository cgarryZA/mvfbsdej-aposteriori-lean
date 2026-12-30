/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.SaturatedFeedback
import APosteriori.Slope.Saturated
import APosteriori.SlopeChain.ResidualEnergy

/-!
# The residual of the rotated candidate

For the saturated system `b = −y`, `σ = 1 − z − tanh z`, `f = x`, the residuals of the candidate of
the rotated chain over one step from `h = h_j` to `h' = h_{j+1}` are

`ζ (cosh h' − cosh h + τ sinh h) + V(ζ) (sinh h' − sinh h + τ cosh h)
  + A ((cosh h' − cosh h) + p (sinh h' − sinh h)) ΔW + sinh h' m`

in the forward equation, and the same with `sinh` and `cosh` exchanged and without `m` in the
backward equation.

## Main statements

* `RotatedChain.incr_evalS_cand`, `RotatedChain.incr_Z_cand` — the noise terms of the equations.
* `RotatedChain.resX_cand`, `RotatedChain.resY_cand` — the residuals.
* `RotatedChain.Epi_cand_le` — `Eπ ≤ K τ + ε²` when the terminal field is within `ε` of the
  terminal function, with `K` independent of the grid.
-/

open Set MeasureTheory ProbabilityTheory Filter MVFBSDEJ.Law MVFBSDEJ.WellPosedness
open scoped ENNReal NNReal

universe u v w

namespace APosteriori.SlopeChain

open MVFBSDEJ LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ APosteriori.Slope
  MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.System APosteriori

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ} {N : ℕ} {g : ℝ → ℝ} {B : ℝ}

namespace RotatedChain

variable {𝒮 : SlopeScheme (satSlope T) N g B} {D : LevyDriver.{u, v, w} P 1 (0 : Measure E)}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {hτ : 0 < T / N} {ξ₀ : Ω → ℝ}
  (Γ : RotatedChain 𝒮 D h𝒢₀ hind₀ hτ ξ₀) (hξ : MemLp ξ₀ 2 P)
  (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀)
include hξ hξm

omit [MeasurableSpace.CountablyGenerated E] in
/-- The noise term of the backward equation. -/
theorem incr_Z_cand (j : Fin N) :
    (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j ((Γ.cand hξ hξm).Z 0 j)
      =ᵐ[P] fun ω => 𝒮.obs j (Γ.ζ j.castSucc ω) * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j ω :=
  incr_mul_unit j (Γ.memLp_obs hξ hξm j) (Γ.stronglyMeasurable_obs hξ hξm j)

/-- The noise term of the forward equation. -/
theorem incr_evalS_cand (g₀ : ℝ → ℝ) (j : Fin N) :
    (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j
        ((Γ.cand hξ hξm).toTuple.evalS (satFeedbackCoeffs 1 g₀ 0) T j 0)
      =ᵐ[P] fun ω => (1 - 𝒮.obs j (Γ.ζ j.castSucc ω) - Real.tanh (𝒮.obs j (Γ.ζ j.castSucc ω)))
        * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j ω := by
  set a : Ω → ℝ := fun ω =>
    1 - 𝒮.obs j (Γ.ζ j.castSucc ω) - Real.tanh (𝒮.obs j (Γ.ζ j.castSucc ω)) with ha
  have e : (Γ.cand hξ hξm).toTuple.evalS (satFeedbackCoeffs 1 g₀ 0) T j 0
      = fun ω => a ω • unitIntegrand E := by
    funext ω
    refine (eq_smul_unitIntegrand _).trans (congrArg (· • unitIntegrand E) ?_)
    rw [HVecTuple.evalS, integrandCoordEquiv_apply]
    have h : ((Γ.cand hξ hξm).toTuple.nodeState j ω).2.2.1 (0, 0)
        = 𝒮.obs j (Γ.ζ j.castSucc ω) := Γ.zuAt_cand_fst hξ hξm j ω
    change 1 - ((Γ.cand hξ hξm).toTuple.nodeState j ω).2.2.1 (0, 0)
      - Real.tanh (((Γ.cand hξ hξm).toTuple.nodeState j ω).2.2.1 (0, 0)) = a ω
    rw [h]
  have hφ : LipschitzWith 2 fun z : ℝ => 1 - z - Real.tanh z :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq]
      have h1 := abs_tanh_sub_tanh_le x y
      have h2 : 1 - x - Real.tanh x - (1 - y - Real.tanh y)
          = -(x - y) - (Real.tanh x - Real.tanh y) := by ring
      rw [h2]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      norm_num
      linarith
  rw [e]
  refine incr_mul_unit j ?_ (hφ.continuous.comp_stronglyMeasurable
    (Γ.stronglyMeasurable_obs hξ hξm j))
  refine (((memLp_const (1 : ℝ)).add ((Γ.memLp_obs hξ hξm j).norm.const_mul 2))).of_le
    (hφ.continuous.comp_aestronglyMeasurable (Γ.memLp_obs hξ hξm j).1) (ae_of_all _ fun ω => ?_)
  have h := hφ.dist_le_mul (𝒮.obs j (Γ.ζ j.castSucc ω)) 0
  rw [Real.dist_eq, Real.dist_eq] at h
  simp only [Real.tanh_zero, sub_zero, NNReal.coe_ofNat] at h
  refine le_trans ?_ (le_abs_self _)
  have h1 := abs_sub_abs_le_abs_sub (a ω) 1
  rw [abs_one] at h1
  change |a ω| ≤ 1 + 2 * |𝒮.obs j (Γ.ζ j.castSucc ω)|
  linarith

/-- **The forward residual.** -/
theorem resX_cand (g₀ : ℝ → ℝ) (i : Fin N) :
    (Γ.cand hξ hξm).resX (satFeedbackCoeffs 1 g₀ 0) T i 0 =ᵐ[P] fun ω =>
      cum (fun j : Fin N =>
        (Γ.ζ j.castSucc ω * (Real.cosh (timeLeft T N (j + 1)) - Real.cosh (timeLeft T N j)
            + T / N * Real.sinh (timeLeft T N j))
          + 𝒮.V j (Γ.ζ j.castSucc ω) * (Real.sinh (timeLeft T N (j + 1))
            - Real.sinh (timeLeft T N j) + T / N * Real.cosh (timeLeft T N j)))
        + (𝒮.vol j (Γ.ζ j.castSucc ω) * ((Real.cosh (timeLeft T N (j + 1))
            - Real.cosh (timeLeft T N j)) + 𝒮.p j (Γ.ζ j.castSucc ω)
              * (Real.sinh (timeLeft T N (j + 1)) - Real.sinh (timeLeft T N j)))
            * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j ω
          + Real.sinh (timeLeft T N (j + 1)) * Γ.dM j ω)) i.succ := by
  have hT := horizon_nonneg hτ
  filter_upwards [ae_all_iff.2 fun j => Γ.incr_evalS_cand hξ hξm g₀ j] with ω h
  rw [HVecCand.resX, ← cum_telescope (fun k => (Γ.cand hξ hξm).X 0 k ω), ← cum_sub]
  congr 1
  funext j
  have h1 := satSlope_rotation_cosh (timeLeft_mem hT j.isLt.le) (𝒮.p_mem j j.isLt
    (Γ.ζ j.castSucc ω))
  have h2 := Γ.dM_eq j ω
  have h3 := congrFun (Γ.ζ_succ j) ω
  have e1 : (Γ.cand hξ hξm).toTuple.evalB (satFeedbackCoeffs 1 g₀ 0) T j 0 ω
      = -(Γ.ζ j.castSucc ω * Real.sinh (timeLeft T N j)
        + 𝒮.V j (Γ.ζ j.castSucc ω) * Real.cosh (timeLeft T N j)) := rfl
  have e2 : (Γ.cand hξ hξm).X 0 j.succ ω = Γ.ζ j.succ ω * Real.cosh (timeLeft T N (j + 1))
      + 𝒮.V (j + 1) (Γ.ζ j.succ ω) * Real.sinh (timeLeft T N (j + 1)) := rfl
  have e3 : (Γ.cand hξ hξm).X 0 j.castSucc ω = Γ.ζ j.castSucc ω * Real.cosh (timeLeft T N j)
      + 𝒮.V j (Γ.ζ j.castSucc ω) * Real.sinh (timeLeft T N j) := rfl
  have e4 : 𝒮.V (j + 1) (Γ.ζ j.succ ω) = Γ.dM j ω + 𝒮.V j (Γ.ζ j.castSucc ω)
      + 𝒮.p j (Γ.ζ j.castSucc ω) * 𝒮.vol j (Γ.ζ j.castSucc ω)
        * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j ω := by
    rw [h2]; ring
  have e5 : 1 - 𝒮.obs j (Γ.ζ j.castSucc ω) - Real.tanh (𝒮.obs j (Γ.ζ j.castSucc ω))
      = 𝒮.vol j (Γ.ζ j.castSucc ω) * Real.cosh (timeLeft T N j)
        + 𝒮.p j (Γ.ζ j.castSucc ω) * 𝒮.vol j (Γ.ζ j.castSucc ω)
          * Real.sinh (timeLeft T N j) := h1.symm
  rw [h j, e1, e2, e3, e4, h3, e5, levyL2GridDriversEnl_τ]
  ring

/-- **The backward residual.** -/
theorem resY_cand (g₀ : ℝ → ℝ) (i : Fin N) :
    (Γ.cand hξ hξm).resY (satFeedbackCoeffs 1 g₀ 0) T i 0 =ᵐ[P] fun ω =>
      cum (fun j : Fin N =>
        (Γ.ζ j.castSucc ω * (Real.sinh (timeLeft T N (j + 1)) - Real.sinh (timeLeft T N j)
            + T / N * Real.cosh (timeLeft T N j))
          + 𝒮.V j (Γ.ζ j.castSucc ω) * (Real.cosh (timeLeft T N (j + 1))
            - Real.cosh (timeLeft T N j) + T / N * Real.sinh (timeLeft T N j)))
        + (𝒮.vol j (Γ.ζ j.castSucc ω) * ((Real.sinh (timeLeft T N (j + 1))
            - Real.sinh (timeLeft T N j)) + 𝒮.p j (Γ.ζ j.castSucc ω)
              * (Real.cosh (timeLeft T N (j + 1)) - Real.cosh (timeLeft T N j)))
            * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j ω
          + 0 * Γ.dM j ω)) i.succ := by
  have hT := horizon_nonneg hτ
  filter_upwards [ae_all_iff.2 fun j => Γ.incr_Z_cand hξ hξm j] with ω h
  have e0 : (Γ.cand hξ hξm).M 0 i.succ ω
      = cum (fun j : Fin N => Real.cosh (timeLeft T N (j + 1)) * Γ.dM j ω) i.succ := rfl
  rw [HVecCand.resY, ← cum_telescope (fun k => (Γ.cand hξ hξm).Y 0 k ω), ← cum_add, e0, ← cum_sub]
  congr 1
  funext j
  have h1 := satSlope_rotation_sinh (timeLeft_mem hT j.isLt.le) (𝒮.p_mem j j.isLt
    (Γ.ζ j.castSucc ω))
  have h2 := Γ.dM_eq j ω
  have h3 := congrFun (Γ.ζ_succ j) ω
  have e1 : (Γ.cand hξ hξm).toTuple.evalF (satFeedbackCoeffs 1 g₀ 0) T j 0 ω
      = Γ.ζ j.castSucc ω * Real.cosh (timeLeft T N j)
        + 𝒮.V j (Γ.ζ j.castSucc ω) * Real.sinh (timeLeft T N j) := rfl
  have e2 : (Γ.cand hξ hξm).Y 0 j.succ ω = Γ.ζ j.succ ω * Real.sinh (timeLeft T N (j + 1))
      + 𝒮.V (j + 1) (Γ.ζ j.succ ω) * Real.cosh (timeLeft T N (j + 1)) := rfl
  have e3 : (Γ.cand hξ hξm).Y 0 j.castSucc ω = Γ.ζ j.castSucc ω * Real.sinh (timeLeft T N j)
      + 𝒮.V j (Γ.ζ j.castSucc ω) * Real.cosh (timeLeft T N j) := rfl
  have e4 : 𝒮.V (j + 1) (Γ.ζ j.succ ω) = Γ.dM j ω + 𝒮.V j (Γ.ζ j.castSucc ω)
      + 𝒮.p j (Γ.ζ j.castSucc ω) * 𝒮.vol j (Γ.ζ j.castSucc ω)
        * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j ω := by
    rw [h2]; ring
  have e5 : 𝒮.obs j (Γ.ζ j.castSucc ω)
      = 𝒮.vol j (Γ.ζ j.castSucc ω) * Real.sinh (timeLeft T N j)
        + 𝒮.p j (Γ.ζ j.castSucc ω) * 𝒮.vol j (Γ.ζ j.castSucc ω)
          * Real.cosh (timeLeft T N j) := h1.symm
  rw [h j, e1, e2, e3, e4, h3, e5, levyL2GridDriversEnl_τ]
  ring

omit [MeasurableSpace.CountablyGenerated E] hξ hξm in
/-- The bound of the noise coefficients of the residuals. -/
theorem abs_vol_mul_le (hT : 0 ≤ T) (j : Fin N) (y : ℝ) {c s K : ℝ} (hc : |c| ≤ K) (hs : |s| ≤ K) :
    |𝒮.vol j y * (c + 𝒮.p j y * s)| ≤ 2 * K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hc
  have hp := 𝒮.p_mem j j.isLt y
  have h1 : |c + 𝒮.p j y * s| ≤ 2 * K := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hp.1]
    linarith [mul_le_mul hp.2 hs (abs_nonneg _) zero_le_one]
  rw [abs_mul]
  exact (mul_le_mul (𝒮.abs_vol_le hT j.isLt y) h1 (abs_nonneg _)
    zero_le_one).trans (one_mul _).le

/-- The energies of the residuals. -/
theorem integral_res_cand_sq_le (g₀ : ℝ → ℝ) (i : Fin N) :
    ∫ ω, (Γ.cand hξ hξm).resX (satFeedbackCoeffs 1 g₀ 0) T i 0 ω ^ 2 ∂P
        ≤ residConst (satSlope T) B (g 0) (∫ ω, ξ₀ ω ^ 2 ∂P) * (T / N) ∧
      ∫ ω, (Γ.cand hξ hξm).resY (satFeedbackCoeffs 1 g₀ 0) T i 0 ω ^ 2 ∂P
        ≤ residConst (satSlope T) B (g 0) (∫ ω, ξ₀ ω ^ 2 ∂P) * (T / N) := by
  have hT := horizon_nonneg hτ
  have hmem : ∀ j : Fin N, timeLeft T N j ≤ T ∧ 0 ≤ timeLeft T N j - T / N := fun j => by
    rw [← timeLeft_succ]
    exact ⟨(timeLeft_mem hT j.isLt.le).2, (timeLeft_mem hT (Nat.succ_le_of_lt j.isLt)).1⟩
  have hc := fun j : Fin N => abs_cosh_step_le (hmem j).2 hτ.le (hmem j).1
  have hs := fun j : Fin N => abs_sinh_step_le (hmem j).2 hτ.le (hmem j).1
  simp only [← timeLeft_succ] at hc hs
  have hac : ∀ (j : Fin N) (c s : ℝ), Continuous fun y => 𝒮.vol j y * (c + 𝒮.p j y * s) :=
    fun j c s => (𝒮.continuous_vol hT j.isLt).mul
      (continuous_const.add ((𝒮.continuous_p j.isLt).mul continuous_const))
  constructor
  · have h := Γ.integral_residual_sq_le hξ hξm (b := fun j => Real.sinh (timeLeft T N (j + 1)))
      (fun j => (hc j).2) (fun j => (hs j).2) (fun j => by
        have h0 := timeLeft_mem hT (Nat.succ_le_of_lt j.isLt)
        exact abs_sinh_le_cosh (by rw [abs_of_nonneg h0.1]; exact h0.2))
      (fun j => hac j _ _) (fun j y => (abs_vol_mul_le hT j y (hc j).1 (hs j).1).trans
        (mul_assoc _ _ _).ge) i.succ
    refine le_of_eq_of_le (integral_congr_ae ?_) h
    filter_upwards [Γ.resX_cand hξ hξm g₀ i] with ω e
    rw [e]
  · have h := Γ.integral_residual_sq_le hξ hξm (b := fun _ => 0)
      (fun j => (hs j).2) (fun j => (hc j).2) (fun j => by
        rw [abs_zero]; exact (Real.cosh_pos T).le)
      (fun j => hac j _ _) (fun j y => (abs_vol_mul_le hT j y (hs j).1 (hc j).1).trans
        (mul_assoc _ _ _).ge) i.succ
    refine le_of_eq_of_le (integral_congr_ae ?_) h
    filter_upwards [Γ.resY_cand hξ hξm g₀ i] with ω e
    rw [e]

end RotatedChain

/-- **The estimator of the rotated candidate**: `Eπ ≤ 2 K τ + ε²` when the terminal field of the
scheme is within `ε` of the terminal function `g₀`, with `K = residConst` independent of the
grid. -/
theorem RotatedChain.Epi_cand_le [NeZero N] {𝒮 : SlopeScheme (satSlope T) N g B}
    {D : LevyDriver.{u, v, w} P 1 (0 : Measure E)} {h𝒢₀ : 𝒢₀ ≤ mΩ}
    {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {hτ : 0 < T / N}
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)}
    (Γ : RotatedChain 𝒮 D h𝒢₀ hind₀ hτ fun ω => ξ₀ ω 0) (hξ : MemLp (fun ω => ξ₀ ω 0) 2 P)
    (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] fun ω => ξ₀ ω 0)
    {g₀ : ℝ → ℝ} {ε : ℝ} (hε : ∀ x, |g x - g₀ x| ≤ ε) :
    (Γ.cand hξ hξm).Epi (satFeedbackCoeffs 1 g₀ 0) T (fun a ω => ξ₀ ω a)
      ≤ 2 * residConst (satSlope T) B (g 0) (∫ ω, ξ₀ ω 0 ^ 2 ∂P) * (T / N) + ε ^ 2 := by
  have h1 : ∑ a, ∫ ω, ((Γ.cand hξ hξm).X a 0 ω - ξ₀ ω a) ^ 2 ∂P = 0 := by
    rw [Fin.sum_univ_one]
    simp [Γ.cand_X_zero hξ hξm]
  have h2 : ∑ c, ∫ ω, ((Γ.cand hξ hξm).Y c (Fin.last N) ω
      - (Γ.cand hξ hξm).toTuple.evalG (satFeedbackCoeffs 1 g₀ 0) c ω) ^ 2 ∂P ≤ ε ^ 2 := by
    rw [Fin.sum_univ_one]
    have e : ∀ ω, (Γ.cand hξ hξm).Y 0 (Fin.last N) ω
        - (Γ.cand hξ hξm).toTuple.evalG (satFeedbackCoeffs 1 g₀ 0) 0 ω
        = g (Γ.ζ (Fin.last N) ω) - g₀ (Γ.ζ (Fin.last N) ω) := fun ω => by
      change Γ.ζ (Fin.last N) ω * Real.sinh (timeLeft T N N)
          + 𝒮.V N (Γ.ζ (Fin.last N) ω) * Real.cosh (timeLeft T N N)
        - g₀ (Γ.ζ (Fin.last N) ω * Real.cosh (timeLeft T N N)
          + 𝒮.V N (Γ.ζ (Fin.last N) ω) * Real.sinh (timeLeft T N N)) = _
      rw [timeLeft_last, 𝒮.V_last]
      simp
    simp only [e]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const (ε ^ 2))
      (ae_of_all _ fun ω => ?_)).trans (by simp)
    change _ ^ 2 ≤ ε ^ 2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hε _) 2
  have h3 := Finset.sup'_le (s := Finset.univ) Finset.univ_nonempty
    (fun i : Fin N => ∑ a, ∫ ω, (Γ.cand hξ hξm).resX (satFeedbackCoeffs 1 g₀ 0) T i a ω ^ 2 ∂P)
    fun i _ => (Fin.sum_univ_one _).trans_le (Γ.integral_res_cand_sq_le hξ hξm g₀ i).1
  have h4 := Finset.sup'_le (s := Finset.univ) Finset.univ_nonempty
    (fun i : Fin N => ∑ c, ∫ ω, (Γ.cand hξ hξm).resY (satFeedbackCoeffs 1 g₀ 0) T i c ω ^ 2 ∂P)
    fun i _ => (Fin.sum_univ_one _).trans_le (Γ.integral_res_cand_sq_le hξ hξm g₀ i).2
  unfold HVecCand.Epi
  rw [h1]
  linarith

end APosteriori.SlopeChain
