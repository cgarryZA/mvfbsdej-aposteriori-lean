/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppDCertificates
import APosteriori.IntegrandEffectivity
import APosteriori.Spec.InventoryExamples
import MVFBSDEJ.WellPosedness.Robustness.JumpMargin
import APosteriori.CoupledFBSDEJ.Dissipation

/-!
# The benchmark certificates of Appendix D: proofs

## Main statements

* `APosteriori.Acceptance.app_inventory_beta1_forced` — additive noise forces `β₁ = 0` in the
  inventory model, through the Brownian integrand when `d ≥ 1` and through the jump integrand
  when `ν ≠ 0`.
* `APosteriori.Acceptance.tab_certcard_rank_geometry` — the rank-case matrices of Remark D.1
  have full rank and satisfy the determinant condition of Remark D.1.
* `APosteriori.Acceptance.tab_certcard_scalar` — the scalar settings of Remark D.1 meet Assumption
  2.5 with the exact floor `β + (1 − √2)/10`.
-/

open MeasureTheory Filter Matrix

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
        MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness.Existence
            APosteriori.WellPosedness.Existence APosteriori.Spec

universe u v

/-- Appendix D.2 and §6.2.4, additive noise forces `β₁ = 0`: the pairing of Assumption 2.5
vanishes on an input that moves only the Brownian integrand (`d ≥ 1`) or only the jump integrand
(`ν ≠ 0`, a set of finite positive measure carrying a nonzero element of `L²(ν)`). -/
theorem app_inventory_beta1_forced : APosteriori.PaperSpec.app_inventory_beta1_forced.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ n d T κ abar R Q Qbar QT QbarT α β₁ β₂ σ₀ h₀ hn hd hT h25
  have hne : volume.restrict (Set.Icc (0 : ℝ) T) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero,
      not_le]
    exact hT
  haveI : (ae (volume.restrict (Set.Icc (0 : ℝ) T))).NeBot := ae_neBot.mpr hne
  obtain ⟨t, hM⟩ := h25.interior.exists
  refine le_antisymm ?_ h25.constants.β₁_nonneg
  rcases hd with hd | hν
  · set z : EuclideanSpace ℝ (Fin n × Fin d) := EuclideanSpace.single (⟨0, hn⟩, ⟨0, hd⟩) 1
    have hz : ‖z‖ = 1 := by simp [z]
    have hmono := (hM (fun _ => ((0, 0, z, 0) : TupleH ν n n d), lawP2 P fun _ => (0, 0, z, 0))
      (mk_mem_diagonalInputs stronglyMeasurable_const (memLp_const _))
      (fun _ => (0 : TupleH ν n n d), lawP2 P fun _ => (0 : TupleH ν n n d))
      (mk_mem_diagonalInputs stronglyMeasurable_const (memLp_const 0))).2
    simp only [lawP2_const, integral_const, probReal_univ, pairing27, inventoryCoeffs,
      sub_self, sub_zero, Prod.fst_zero, Prod.snd_zero, map_zero, inner_zero_right,
      inner_zero_left, norm_zero, add_zero, zero_add, Matrix.transpose_one,
      WellPosedness.System.GZ_one, ContinuousLinearMap.id_apply, hz, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, one_pow, mul_one, smul_eq_mul] at hmono
    linarith
  · obtain ⟨s, hs, -, hs0, hsT⟩ := Measure.exists_subset_measure_lt_top (μ := ν)
      MeasurableSet.univ (Measure.measure_univ_pos.mpr hν)
    set u : Lp (EuclideanSpace ℝ (Fin n)) 2 ν :=
      indicatorConstLp 2 hs hsT.ne (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ))
    have hu : 0 < ‖u‖ := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
      have h1 : 0 < ν.real s := ENNReal.toReal_pos hs0.ne' hsT.ne
      have h2 : ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 := by simp
      rw [h2, one_mul]
      positivity
    have hmono := (hM (fun _ => ((0, 0, 0, u) : TupleH ν n n d), lawP2 P fun _ => (0, 0, 0, u))
      (mk_mem_diagonalInputs stronglyMeasurable_const (memLp_const _))
      (fun _ => (0 : TupleH ν n n d), lawP2 P fun _ => (0 : TupleH ν n n d))
      (mk_mem_diagonalInputs stronglyMeasurable_const (memLp_const 0))).2
    simp only [lawP2_const, integral_const, probReal_univ, pairing27, inventoryCoeffs,
      sub_self, sub_zero, Prod.fst_zero, Prod.snd_zero, map_zero, inner_zero_right,
      inner_zero_left, norm_zero, add_zero, zero_add, Matrix.transpose_one,
      WellPosedness.System.GU_one, ContinuousLinearMap.id_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, smul_eq_mul] at hmono
    nlinarith [pow_pos hu 2]

/-- **The hypotheses hold at the reported costs.** On a one-point probability space with the
trivial filtration, for `n = d = 1` (so both channels are nontrivial: `d ≥ 1` and `ν = δ₀ ≠ 0`),
`T = 1`, `κ = 1/2`, `ā = 3/10`, `R = 1`, `Q = 1`, `Q̄ = 4/5`, `Q_T = 9/10`, `Q̄_T = 7/10`,
`σ₀ = 1/2` and `h₀ = 0`, the inventory coefficients satisfy Assumption 2.5 with `G = 1`,
`α = min(Q_T, Q̄_T)`, `β₁ = 0` and `β₂ = min(Q, Q̄)`. -/
theorem app_inventory_beta1_forced_hypotheses :
    (0 : ℕ) < 1 ∧ ((0 : ℕ) < 1 ∨ Measure.dirac (0 : ℝ) ≠ 0) ∧ (0 : ℝ) < 1 ∧
      Assumption25 (⊥ : MeasureTheory.Filtration ℝ (inferInstance : MeasurableSpace Unit))
        (Measure.dirac ()) 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (min (9 / 10) (7 / 10)) 0
        (min 1 (4 / 5)) (inventoryCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) (3 / 10) 1 1 (4 / 5)
          (9 / 10) (7 / 10) (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (1 / 2)) 0) := by
  obtain ⟨-, -, -, h25, -⟩ := Spec.inventory_assumptionsB
    (ℱ := (⊥ : MeasureTheory.Filtration ℝ (inferInstance : MeasurableSpace Unit)))
    (P := Measure.dirac ()) (ν := Measure.dirac (0 : ℝ)) (κ := 1 / 2) (abar := 3 / 10) (T := 1)
    (R := 1) (Q := 1) (Qbar := 4 / 5) (QT := 9 / 10) (QbarT := 7 / 10) (d := 1)
    (σ₀ := EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (1 / 2)) (h₀ := 0) one_pos
    zero_le_one one_pos (by norm_num) (by norm_num) (by norm_num)
    (ξ₀ := fun _ => (0 : EuclideanSpace ℝ (Fin 1))) stronglyMeasurable_const (memLp_const 0)
  exact ⟨one_pos, Or.inl one_pos, one_pos, h25⟩

/-- Remark D.1, the three rank geometries. -/
theorem tab_certcard_rank_geometry : APosteriori.PaperSpec.tab_certcard_rank_geometry := by
  unfold APosteriori.PaperSpec.tab_certcard_rank_geometry
  intro Gwide Gsquare Gtall
  have hW : Gwide * Gwideᴴ = !![(5 / 4 : ℝ)] := by
    ext i j
    fin_cases i; fin_cases j
    simp [Gwide, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hT : Gtallᴴ * Gtall = !![(5 / 4 : ℝ)] := by
    ext i j
    fin_cases i; fin_cases j
    simp [Gtall, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hS : Gsquareᴴ * Gsquare = !![(26 / 25 : ℝ), 1 / 2; 1 / 2, 109 / 100] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Gsquare, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hunit1 : IsUnit (!![(5 / 4 : ℝ)]) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one_of]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hdetS : IsUnit Gsquare := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hrW : Gwide.rank = 1 := by
    rw [← rank_self_mul_conjTranspose, hW, Matrix.rank_of_isUnit _ hunit1, Fintype.card_fin]
  have hrT : Gtall.rank = 1 := by
    rw [← rank_conjTranspose_mul_self, hT, Matrix.rank_of_isUnit _ hunit1, Fintype.card_fin]
  have hrS : Gsquare.rank = 2 := by
    rw [Matrix.rank_of_isUnit _ hdetS, Fintype.card_fin]
  have h1 : ∀ w : Fin 1 → ℝ, 5 / 4 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (!![(5 / 4 : ℝ)] *ᵥ w) := fun w => by
    simp [dotProduct, Matrix.mulVec]
    nlinarith
  have hsW : 5 / 4 ≤ sMin Gwide ^ 2 := by
    rw [sMin_sq_of_ge Gwide (by norm_num)]
    exact Dissipation.le_iInf_eigenvalues_of_forall _ (by rw [hW]; exact h1)
  have hsT : 5 / 4 ≤ sMin Gtall ^ 2 := by
    rw [sMin_sq_of_le Gtall (by norm_num)]
    exact Dissipation.le_iInf_eigenvalues_of_forall _ (by rw [hT]; exact h1)
  have hsS : 1 / 2 ≤ sMin Gsquare ^ 2 := by
    rw [sMin_sq_of_le Gsquare le_rfl]
    refine Dissipation.le_iInf_eigenvalues_of_forall _ fun w => ?_
    rw [hS]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (w 0 + w 1), sq_nonneg (w 0), sq_nonneg (w 1)]
  have key : ∀ s : ℝ, 1 / 2 ≤ s → (3 / 20 : ℝ) ^ 2 * s⁻¹ / 4 < (1 + 3 / 20) * 1 := fun s hs => by
    have hs0 : 0 < s := by linarith
    have : s⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hs0 two_pos]
      linarith
    nlinarith [inv_pos.mpr hs0]
  exact ⟨hrW, hrS, hrT, key _ (by linarith), key _ hsS, key _ (by linarith), one_pos,
    by norm_num⟩

/-- Remark D.1, the scalar settings. -/
theorem tab_certcard_scalar : APosteriori.PaperSpec.tab_certcard_scalar.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ T β σ₀ h₀ hT hβ
  have hβpos : 0 < β := by rcases hβ with rfl | rfl | rfl <;> norm_num
  have hs : sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := sMin_one
  have h2 : Real.sqrt (2 / 25) = Real.sqrt 2 / 5 := by
    rw [Real.sqrt_div' 2 (by norm_num : (0 : ℝ) ≤ 25),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlam : benchLambdaMin (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) β β
      = β + (1 - Real.sqrt 2) / 10 := by
    unfold benchLambdaMin lambdaMin2
    rw [hs, show (β + 1 / 5 - β) ^ 2 + 4 * (-((1 / 5 : ℝ) * Real.sqrt ((1 ^ 2)⁻¹) / 2)) ^ 2
      = 2 / 25 by simp; norm_num, h2]
    ring
  have hdet : (1 / 5 : ℝ) ^ 2 * (sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2)⁻¹ / 4
      < (β + 1 / 5) * β := by
    rw [hs]
    rcases hβ with rfl | rfl | rfl <;> norm_num
  obtain ⟨-, -, -, -, h25, -⟩ := Spec.bench_assumptionsB_printed (ℱ := ℱ) (P := P) (ν := ν)
    (σ₀ := σ₀) (h₀ := h₀) (G := 1) (abar := 1 / 5) (cbar := 1 / 5) (Gbar := 1 / 5) (β₁ := β)
    (β₂ := β) hT MVFBSDEJ.WellPosedness.System.rank_one_eq_min hβpos hβpos.le
        (fun h => absurd h (lt_irrefl 1))
    (by norm_num) hdet (ξ₀ := fun _ => 0) stronglyMeasurable_const (memLp_const 0)
  have hsq : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hmin : min β (benchLambdaMin (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) β β)
      = β + (1 - Real.sqrt 2) / 10 := by
    rw [hlam, min_eq_right]
    linarith
  have hsq2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, hlam, ?_, hβpos, by norm_num⟩
  · rcases hβ with rfl | rfl | rfl <;> linarith
  · rw [hmin] at h25
    exact h25

/-- **The hypotheses of the scalar settings hold** at `T = 1` and `β = 1`. -/
theorem tab_certcard_scalar_hypotheses :
    (0 : ℝ) < 1 ∧ ((1 : ℝ) = 1 ∨ (1 : ℝ) = 2 ∨ (1 : ℝ) = 3 / 10) :=
  ⟨one_pos, Or.inl rfl⟩

end APosteriori.Acceptance
