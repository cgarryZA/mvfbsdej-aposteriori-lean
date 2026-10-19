/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.KernelEffectivity
import Dissertation.Aposteriori.HVecEnlTheorems
import Dissertation.Aposteriori.HVecBenchmark

/-!
# Exact discrete solutions of the linear benchmark for couplings of full rank

Over a probability space carrying a Lévy driver with `d = 1` and `ν = δ₀` on `ℝ`, with `𝒢₀ = ⊥`
and `T = 1`, for every coupling matrix `G` of full rank and some number of steps the linear
benchmark has an exact discrete solution. The row `(1 0)` and the column `(1 0)ᵀ` have full rank.

## Main statements

* `bench_instance_rank` — the exact discrete solution.
* `rank_row`, `rank_col` — the ranks of `(1 0)` and `(1 0)ᵀ`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ LevyStochCalc.Driver

/-- **An exact solution of the linear benchmark for a coupling of full rank.** Over a probability
space carrying a Lévy driver with `d = 1` and `ν = δ₀` on `ℝ`, with `𝒢₀ = ⊥` and `T = 1`, for a
coupling `G ∈ ℝ^{m×n}` of full rank, `m, n ≥ 1`, and some number `N` of steps, the linear
benchmark of §8.1.1 at `ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = 0`, `h₀ = 0` has an exact
discrete solution with initial datum `0`. -/
theorem bench_instance_rank {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : G.rank = min m n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (Θπ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) n m),
      Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) G 0 (1 / 5) (1 / 5) 1 1 0 0) 1
      ∧ ∀ a, (Θπ.fwd a).X 0 = fun _ => 0 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  obtain ⟨hJ, hc, hN⟩ := Spec.bench_nodeHyps (ν := Measure.dirac (0 : ℝ))
    (ℱ := Dissertation.WellPosedness.Enlarged.enlJoint ⊥ D bot_le) (P := P) (T := 1)
    (G := G) (abar := 0) (cbar := 1 / 5) (Gbar := 1 / 5)
    (β₁ := 1) (β₂ := 1) (σ₀ := 0) (h₀ := 0) (d := 1) one_pos hG one_pos zero_le_one
    (fun _ => one_pos) (by norm_num) (by norm_num)
  have hτ₀ := apostMesh_pos (L := max (benchLip (d := 1) (Measure.dirac (0 : ℝ)) G 0 (1 / 5) 1 1)
    (benchLipT G (1 / 5))) hG hm hn zero_le_one hc
  obtain ⟨N, hN'⟩ := exists_nat_gt (1 / apostMesh G
    (max (benchLip (d := 1) (Measure.dirac (0 : ℝ)) G 0 (1 / 5) 1 1) (benchLipT G (1 / 5))) 1 1
    (min 1 (benchFloor G 0 (1 / 5) 1 1)) (min 1 (benchFloor G 0 (1 / 5) 1 1)))
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hτ₀).trans hN'
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs := ((one_div_lt hτ₀ hNpos).mp hN').le
  obtain ⟨Θπ, hs, hf, h0, -, -⟩ := HVecTuple.wellPosed_two_sided_levyL2GridDriversEnl ⊥ D bot_le
    hind₀ hτ hG hm hn hc (hN N) hJ hτs (ξ₀ := fun _ _ => (0 : ℝ))
    (fun _ => memLp_const 0) (fun _ => stronglyMeasurable_const)
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θπ, hs, hf, h0⟩

/-- The row `(1 0)` has rank `1 = min(1, 2)`. -/
theorem rank_row : (!![(1 : ℝ), 0]).rank = min 1 2 := by
  rw [← Matrix.rank_self_mul_transpose]
  have e : !![(1 : ℝ), 0] * (!![(1 : ℝ), 0])ᵀ = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e, Matrix.rank_one, Fintype.card_fin]
  rfl

/-- The column `(1 0)ᵀ` has rank `1 = min(2, 1)`. -/
theorem rank_col : (!![(1 : ℝ); 0]).rank = min 2 1 := by
  rw [← Matrix.rank_transpose_mul_self]
  have e : (!![(1 : ℝ); 0])ᵀ * !![(1 : ℝ); 0] = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e, Matrix.rank_one, Fintype.card_fin]
  rfl

end Dissertation.Aposteriori
