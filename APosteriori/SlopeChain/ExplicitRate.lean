/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.SaturatedFeedback
import APosteriori.ContError
import APosteriori.RefinedCells
import APosteriori.SlopeChain.CellSum
import APosteriori.SlopeChain.Residual
import APosteriori.SlopeChain.Smoothing
import APosteriori.SlopeStep.SchemeExists

/-!
# The explicit constant for the saturated scalar system

Let `(X, Y, Z, U)` be a solution of `dX = −Y dt + (1 − Z − tanh Z) dW`, `dY = −X dt + Z dW`,
`Y_T = g(X_T)` for a nondecreasing `1`-Lipschitz `g`, and let `2 z_* + tanh z_* = 1`. If the
continuous error of every candidate on a fine grid is at most `K (Eπ + τ)`, with `K` independent of
the grid and of the candidate, then the conditional cell averages satisfy

`∑_{j < N₀} 𝔼 ∫ |Z_s − Ž_j|² ds ≤ 2 z_*² T / N₀`

for every `N₀ ≥ 1`. The candidates are the rotated chains of the smoothed terminal function `g_ε` on
the grids with `N₀ k` steps, and the bound is the limit `k → ∞`, then `ε → 0`, then `δ → 0` of

`(1 + δ) (T / N₀) (2 z_*² + 2 z_* K_ε T √τ) + (1 + δ⁻¹) K (C_ε τ + ε² + τ)`,  `τ = T / (N₀ k)`.

## Main statements

* `RotatedChain.cellDefect_zMat_le` — the bound on the coarse grid by one rotated chain.
* `exists_cellDefect_zMat_le` — the bound for every fine grid, at fixed `ε` and `δ`.
* `cellDefect_zMat_le_zstar` — the bound with the constant `2 z_*²`.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u v w

namespace APosteriori.SlopeChain

open MVFBSDEJ LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ APosteriori.Slope
  MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.System
  APosteriori.WellPosedness.System APosteriori

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ} {D : LevyDriver.{u, v, w} P 1 (0 : Measure E)}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}
  {X : Fin 1 → ℝ → Ω → ℝ} {Y : Fin 1 → ℝ → Ω → ℝ}
  {Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ} {U : Fin 1 → ℝ → Ω → E → ℝ}

/-- A real number as a `1 × 1` matrix. -/
noncomputable def scalarMat (x : ℝ) : EuclideanSpace ℝ (Fin 1 × Fin 1) := WithLp.toLp 2 fun _ => x

theorem enorm_scalarMat_sub_sq (x y : ℝ) :
    ‖scalarMat x - scalarMat y‖ₑ ^ 2 = ENNReal.ofReal ((x - y) ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simp [scalarMat]

theorem scalarMat_eq_smul (x : ℝ) : scalarMat x = x • scalarMat 1 := by
  ext p
  simp [scalarMat]

omit [MeasurableSpace.CountablyGenerated E] in
/-- **The coarse cell defect by one rotated chain**: for `δ > 0`, on the grid with `N₀` steps the
cell defect of `Z` is at most `1 + δ⁻¹` times the continuous error of the candidate on the grid
with `N₀ k` steps plus `1 + δ` times the oscillation of its integrand over the coarse cells. -/
theorem RotatedChain.cellDefect_zMat_le
    (ht : PaperWeakTuple (enlJoint 𝒢₀ D h𝒢₀) P (0 : Measure E) T X Y Z U) {S : SlopeCoeff T}
    {N₀ k : ℕ} {g : ℝ → ℝ} {B K : ℝ} {𝒮 : SlopeScheme S (N₀ * k) g B}
    {hτ : 0 < T / (N₀ * k : ℕ)} {ξ₀ : Ω → ℝ} (Γ : RotatedChain 𝒮 D h𝒢₀ hind₀ hτ ξ₀)
    (hξ : MemLp ξ₀ 2 P)
    (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ (N₀ * k)).ℱ 0] ξ₀)
    (hK0 : 0 ≤ K) (hK : 𝒮.DriftBound K) {δ : ℝ} (hδ : 0 < δ) :
    cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N₀ (zMat Z)
      ≤ ENNReal.ofReal (1 + δ⁻¹) * contErr T X Y Z U (Γ.cand hξ hξm)
        + ENNReal.ofReal ((1 + δ)
          * (T / N₀ * (2 * S.zs ^ 2 + 2 * S.zs * (K * T * √(T / (N₀ * k : ℕ)))))) := by
  have hT : 0 ≤ T := horizon_nonneg hτ
  have hk : k ≠ 0 := fun h => by simp [h] at hτ
  set A : ℕ → Ω → EuclideanSpace ℝ (Fin 1 × Fin 1) := fun i ω => scalarMat (Γ.integrand i ω)
    with hAdef
  have hAe : A = fun i ω => Γ.integrand i ω • scalarMat 1 := by
    funext i ω
    exact scalarMat_eq_smul _
  have hA : ∀ i < N₀ * k, StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridPt T (N₀ * k) i)] (A i) :=
    fun i hi => by
      rw [hAe]
      exact (Γ.stronglyMeasurable_integrand hξ hξm ⟨i, hi⟩).smul_const _
  have hA2 : ∀ i < N₀ * k, MemLp (A i) 2 P := fun i hi => by
    rw [hAe]
    exact (ContinuousLinearMap.toSpanSingleton ℝ (scalarMat 1)).comp_memLp'
      (Γ.memLp_integrand hξ hξm hi)
  refine (cellDefect_le_refined hT (stronglyMeasurable_zMat_of_tuple ht) (zMat_energy_lt_top ht)
    hk hA hA2 hδ).trans (add_le_add (mul_le_mul_right ?_ _) ?_)
  · rw [Finset.sum_range]
    refine le_trans (Finset.sum_le_sum fun i _ => lintegral_mono fun ω => lintegral_mono fun s =>
      ?_) (le_add_self.trans le_self_add)
    have e : ((Γ.cand hξ hξm).toTuple.zuAt i ω).fst = A i ω := by
      ext p
      obtain rfl : p = (0, 0) := Subsingleton.elim _ _
      rw [Γ.zuAt_cand_fst hξ hξm i ω, ← Γ.integrand_coe]
      rfl
    rw [e, enorm_sub_rev]
    exact le_self_add
  · rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right (le_trans (le_of_eq ?_)
      (ENNReal.ofReal_le_ofReal (Γ.cell_sum_le hξ hξm hK0 hK rfl))) _
    have h0 : ∀ j l, 0 ≤ T / (N₀ * k : ℕ)
        * ∫ ω, (Γ.integrand (j * k + l) ω - Γ.integrand (j * k) ω) ^ 2 ∂P := fun j l =>
      mul_nonneg hτ.le (integral_nonneg fun _ => sq_nonneg _)
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun l _ => h0 j l]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ => h0 j l]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hi : j * k + l < N₀ * k := by
      calc j * k + l < j * k + k := Nat.add_lt_add_left (Finset.mem_range.1 hl) _
        _ = (j + 1) * k := by ring
        _ ≤ N₀ * k := Nat.mul_le_mul_right k (Finset.mem_range.1 hj)
    have h1 : Integrable (fun ω => (Γ.integrand (j * k + l) ω - Γ.integrand (j * k) ω) ^ 2) P :=
      ((Γ.memLp_integrand hξ hξm hi).sub (Γ.memLp_integrand hξ hξm
        ((Nat.le_add_right _ _).trans_lt hi))).integrable_sq
    rw [ENNReal.ofReal_mul hτ.le,
      ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => sq_nonneg _)]
    simp only [hAdef, enorm_scalarMat_sub_sq]

variable {g : ℝ → ℝ} {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)} {τ₁ K₁ : ℝ}

/-- **The bound at fixed smoothing**: for `ε, δ > 0` there are constants `K`, `C` such that for all
large `k`, with `τ = T / (N₀ k)`, the cell defect of `Z` on the grid with `N₀` steps is at most
`(1 + δ⁻¹) K₁ (C τ + ε² + τ) + (1 + δ) (T / N₀) (2 z_*² + 2 z_* K T √τ)`. -/
theorem exists_cellDefect_zMat_le (hT : 0 < T) (hgm : Monotone g) (hgL : LipschitzWith 1 g)
    (hξm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀) (hξ : MemLp ξ₀ 2 P)
    (ht : PaperWeakTuple (enlJoint 𝒢₀ D h𝒢₀) P (0 : Measure E) T X Y Z U)
    (hτ₁ : 0 < τ₁) (hK₁ : 0 ≤ K₁)
    (hcont : ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N), T / N < τ₁ →
      ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
        contErr T X Y Z U Θ ≤ ENNReal.ofReal K₁ * (ENNReal.ofReal
          (Θ.Epi (satFeedbackCoeffs 1 g 0) T fun a ω => ξ₀ ω a) + ENNReal.ofReal (T / N)))
    {N₀ : ℕ} (hN₀ : 0 < N₀) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ K C : ℝ, ∀ᶠ k : ℕ in atTop, cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N₀ (zMat Z)
      ≤ ENNReal.ofReal ((1 + δ⁻¹) * (K₁ * (max (C * (T / (N₀ * k : ℕ)) + ε ^ 2) 0
            + T / (N₀ * k : ℕ)))
          + (1 + δ) * (T / N₀ * (2 * zstar ^ 2
            + 2 * zstar * (K * T * √(T / (N₀ * k : ℕ)))))) := by
  obtain ⟨gε, gε', hf, hL, hclose⟩ := exists_slopeField_approx hε hgm hgL
  obtain ⟨B, K, τ₀, hK0, hτ₀, -, H⟩ := exists_slopeScheme_driftBound (satSlope T) hT
    (3 / 2 * (1 / ε)).toNNReal
  refine ⟨K, 2 * residConst (satSlope T) B (gε 0) (∫ ω, ξ₀ ω 0 ^ 2 ∂P), ?_⟩
  have hlim : Tendsto (fun k : ℕ => T / (N₀ * k : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (tendsto_id.const_mul_atTop' hN₀))
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_min hτ₀ hτ₁)), eventually_gt_atTop 0]
    with k hk1 hk0
  have hN : 0 < N₀ * k := Nat.mul_pos hN₀ hk0
  have hNz : NeZero (N₀ * k) := ⟨hN.ne'⟩
  have hτ : 0 < T / (N₀ * k : ℕ) := div_pos hT (Nat.cast_pos.2 hN)
  obtain ⟨𝒮, -, hDB⟩ := H gε gε' hf hL (N₀ * k) hN (hk1.le.trans (min_le_left _ _))
  obtain ⟨Γ⟩ := RotatedChain.nonempty (𝒮 := 𝒮) (D := D) (h𝒢₀ := h𝒢₀) (hind₀ := hind₀) (hτ := hτ)
    (ξ₀ := fun ω => ξ₀ ω 0)
  have hx2 : MemLp (fun ω => ξ₀ ω 0) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' hξ
  have hxm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ (N₀ * k)).ℱ 0]
      fun ω => ξ₀ ω 0 := by
    have e : gridNode (T / (N₀ * k : ℕ)) ((0 : Fin (N₀ * k + 1)) : ℕ) = 0 := by simp [gridNode]
    rw [levyL2GridDriversEnl_ℱ, e]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_stronglyMeasurable hξm
  have hE := Γ.Epi_cand_le hx2 hxm hclose
  refine (Γ.cellDefect_zMat_le ht hx2 hxm hK0 hDB hδ).trans ?_
  have hz : 0 ≤ zstar := zstar_pos.le
  set R := max (2 * residConst (satSlope T) B (gε 0) (∫ ω, ξ₀ ω 0 ^ 2 ∂P) * (T / (N₀ * k : ℕ))
    + ε ^ 2) 0
  have hR : 0 ≤ R := le_max_right _ _
  have e1 : (0 : ℝ) ≤ 1 + δ⁻¹ := by positivity
  have h1 : contErr T X Y Z U (Γ.cand hx2 hxm)
      ≤ ENNReal.ofReal (K₁ * (R + T / (N₀ * k : ℕ))) := by
    refine (hcont (N₀ * k) hτ (hk1.trans_le (min_le_right _ _)) (Γ.cand hx2 hxm)).trans ?_
    rw [ENNReal.ofReal_mul hK₁, ENNReal.ofReal_add hR hτ.le]
    exact mul_le_mul_right (add_le_add_left
      (ENNReal.ofReal_le_ofReal (hE.trans (le_max_left _ _))) _) _
  rw [ENNReal.ofReal_add (mul_nonneg e1 (by positivity)) (by positivity),
    ENNReal.ofReal_mul (p := 1 + δ⁻¹) e1]
  exact add_le_add (mul_le_mul_right h1 _) le_rfl

/-- **The explicit constant**: if the continuous error of every candidate on a fine grid is at most
`K₁ (Eπ + τ)`, the cell defect of `Z` on every uniform grid is at most `2 z_*² T / N₀`. -/
theorem cellDefect_zMat_le_zstar (hT : 0 < T) (hgm : Monotone g) (hgL : LipschitzWith 1 g)
    (hξm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀) (hξ : MemLp ξ₀ 2 P)
    (ht : PaperWeakTuple (enlJoint 𝒢₀ D h𝒢₀) P (0 : Measure E) T X Y Z U)
    (hτ₁ : 0 < τ₁) (hK₁ : 0 ≤ K₁)
    (hcont : ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N), T / N < τ₁ →
      ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
        contErr T X Y Z U Θ ≤ ENNReal.ofReal K₁ * (ENNReal.ofReal
          (Θ.Epi (satFeedbackCoeffs 1 g 0) T fun a ω => ξ₀ ω a) + ENNReal.ofReal (T / N)))
    {N₀ : ℕ} (hN₀ : 0 < N₀) :
    cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N₀ (zMat Z)
      ≤ ENNReal.ofReal (2 * zstar ^ 2 * (T / N₀)) := by
  have hlim : Tendsto (fun k : ℕ => T / (N₀ * k : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (tendsto_id.const_mul_atTop' hN₀))
  -- the limit `k → ∞`
  have h1 : ∀ ε δ : ℝ, 0 < ε → 0 < δ → cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N₀ (zMat Z)
      ≤ ENNReal.ofReal ((1 + δ⁻¹) * (K₁ * ε ^ 2) + (1 + δ) * (T / N₀ * (2 * zstar ^ 2))) := by
    intro ε δ hε hδ
    obtain ⟨K, C, h⟩ := exists_cellDefect_zMat_le hT hgm hgL hξm hξ ht hτ₁ hK₁ hcont hN₀ hε hδ
    have hF : Continuous fun τ : ℝ => ENNReal.ofReal ((1 + δ⁻¹) * (K₁ * (max (C * τ + ε ^ 2) 0
        + τ)) + (1 + δ) * (T / N₀ * (2 * zstar ^ 2 + 2 * zstar * (K * T * √τ)))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h2 := ge_of_tendsto ((hF.tendsto 0).comp hlim) h
    simpa [max_eq_left (sq_nonneg ε)] using h2
  -- the limit `ε → 0`
  have h2 : ∀ δ : ℝ, 0 < δ → cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N₀ (zMat Z)
      ≤ ENNReal.ofReal ((1 + δ) * (T / N₀ * (2 * zstar ^ 2))) := by
    intro δ hδ
    have hF : Continuous fun ε : ℝ => ENNReal.ofReal
        ((1 + δ⁻¹) * (K₁ * ε ^ 2) + (1 + δ) * (T / N₀ * (2 * zstar ^ 2))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h3 := ge_of_tendsto ((hF.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Ioi 0) fun ε hε => h1 ε δ hε hδ)
    simpa using h3
  -- the limit `δ → 0`
  have hF : Continuous fun δ : ℝ => ENNReal.ofReal ((1 + δ) * (T / N₀ * (2 * zstar ^ 2))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have h3 := ge_of_tendsto ((hF.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Ioi 0) h2)
  simpa [mul_comm] using h3

end APosteriori.SlopeChain
