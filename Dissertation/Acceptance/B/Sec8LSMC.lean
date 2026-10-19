/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8LSMC
import Dissertation.Aposteriori.LSMCIdentities
import Dissertation.Acceptance.B.Sec8Inventory

/-!
# §8.2.2 of the a-posteriori paper: proofs

## Main statements

* `Dissertation.Acceptance.B.sec8_lsmc_identities` — the identities for `Y` and `Z` and the weak
  identity for `U`.
* `Dissertation.Acceptance.B.sec8_lsmc_single_mark` — the formula for `U` for a single atom.
* `Dissertation.Acceptance.B.sec8_lsmc_hypotheses` — an exact discrete solution over a single
  atom, with integrands `Zᵢ ≠ 0` and `Uᵢ ≠ 0` at every interior node.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori LevyStochCalc.Driver

universe u v w

/-- §8.2.2, the identities for `Y` and `Z` and the weak identity for `U`. -/
theorem sec8_lsmc_identities : PaperSpec.B.sec8_lsmc_identities.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N hτ n m C Θπ hs hf i c
  refine ⟨?_, fun j => (hs.bwd c).Z_ae_eq i j,
    fun a ha ham => (hs.bwd c).condExp_Y_succ_mul_gridJump i ha ham⟩
  have h := (hs.bwd c).condExp_Y_succ i
  simp only [levyL2GridDriversEnl_ℱ, Fin.val_castSucc, levyL2GridDriversEnl_τ, hf.f i c] at h
  filter_upwards [h] with ω hω
  rw [hω]
  ring

/-- §8.2.2, the formula for `U` for a single atom. -/
theorem sec8_lsmc_single_mark : PaperSpec.B.sec8_lsmc_single_mark.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ P _ d D h𝒢₀ hind₀ T N hτ e₀ lam hlam hν n m Θπ hs i c
  exact (hs.bwd c).U_ae_eq_of_eq_smul_dirac i hlam hν

/-- The discrete Riccati recursion stays positive for a positive running and terminal cost. -/
theorem invRic_pos {k R q qT τ : ℝ} {N : ℕ} (hR : 0 < R) (hq : 0 < q) (hqT : 0 < qT)
    (hk : 0 ≤ k) (hτ : 0 < τ) (hkτ : k * τ ≤ 1) (i : Fin (N + 1)) :
    0 < invRic k R q qT τ N i := by
  induction i using Fin.reverseInduction with
  | last => rw [invRic_last]; exact hqT
  | cast i ih =>
    rw [invRic_castSucc]
    have h1 : 0 ≤ 1 - k * τ := by linarith
    exact div_pos (by nlinarith [mul_nonneg h1 ih.le, mul_pos hτ hq])
      (one_pos.trans_le (one_le_invRic_denom hR hq.le hqT.le hk hτ.le i.succ))

/-- **The hypotheses hold with nonzero integrands.** Over a probability space carrying a Lévy
driver with `d = 1` and the single atom `ν = δ₀ = 1 • δ₀` on `ℝ`, with `𝒢₀ = ⊥` and `T = 1`: the
exact discrete solution of the inventory benchmark of §8.2.4 at the reported costs (`σ₀ = h₀ = 1/2`)
solves the scheme, follows the coefficients, and has `Zᵢ ≠ 0` and `Uᵢ ≠ 0` at every interior
node. -/
theorem sec8_lsmc_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      Measure.dirac (0 : ℝ) = (1 : ℝ≥0) • Measure.dirac (0 : ℝ)
      ∧ Θ.IsScheme
      ∧ Θ.Follows (inventoryCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) (3 / 10) 1 1 (4 / 5)
          (9 / 10) (7 / 10) (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))) 1
      ∧ ∀ i : Fin N, ∀ᵐ ω ∂P, ((Θ.bwd 0).Z i ω).fst 0 ≠ 0
          ∧ ∀ᵐ e ∂(Measure.dirac (0 : ℝ)), ((Θ.bwd 0).Z i ω).snd e ≠ 0 := by
  obtain ⟨Ω, _, P, _, D, hind₀, h⟩ := sec8_inventory_reference_hypotheses
  obtain ⟨N, _, hτ, -, -, -, -, -, -, Θ, -, -, -, -, hs, hf, -⟩ := h 1 one_pos
  have hN1 : (1 : ℝ) / N ≤ 1 := by
    rw [div_le_one (one_div_pos.mp hτ)]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hκτ : (1 / 2 : ℝ) * (1 / N) ≤ 1 := by linarith
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θ,
    (one_smul _ _).symm, hs, hf, fun i => ?_⟩
  have hZ := HVecTuple.Z_apply_ae_inventory (κ := 1 / 2) (abar := 3 / 10) (R := 1) (Q := 1)
    (Qbar := 4 / 5) (QT := 9 / 10) (QbarT := 7 / 10) one_pos zero_le_one (by norm_num)
    (by positivity) hs hf i 0
  have hpos : 0 < invRic (1 / 2) 1 1 (9 / 10) (1 / (N : ℝ)) N i.succ :=
    invRic_pos one_pos one_pos (by norm_num) (by norm_num) hτ hκτ i.succ
  filter_upwards [hZ] with ω hω
  refine ⟨?_, ?_⟩
  · rw [hω.1 0]
    simp only [PiLp.single_apply, if_true]
    exact mul_ne_zero hpos.ne' (by norm_num)
  · filter_upwards [hω.2, Lp.coeFn_const 2 (Measure.dirac (0 : ℝ))
      (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ))] with e he hc
    rw [he, hc, Function.const_apply]
    simp only [PiLp.single_apply, if_true]
    exact mul_ne_zero hpos.ne' (by norm_num)

end Dissertation.Acceptance.B
