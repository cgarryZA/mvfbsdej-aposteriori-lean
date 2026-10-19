/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.IntegrandEffectivity
import Dissertation.Aposteriori.HVecEnlTheorems
import Dissertation.Aposteriori.HVecBenchmark

/-!
# An exact discrete solution of the base benchmark

Over a probability space carrying a Lévy driver with `d = 1` and `ν = δ₀` on `ℝ`, with `𝒢₀ = ⊥`
and `T = 1`, for some number `N` of steps the linear benchmark of §8.1.1 has an exact discrete
solution.

## Main statements

* `bench_instance` — the exact discrete solution of the base benchmark.
-/

open MeasureTheory ProbabilityTheory Filter

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ LevyStochCalc.Driver

/-- **An exact solution of the base benchmark.** Over a probability space carrying a Lévy driver
with `d = 1` and `ν = δ₀` on `ℝ`, with `𝒢₀ = ⊥` and `T = 1`, for some number `N` of steps the
linear benchmark of §8.1.1 at `n = m = 1`, `G = 1`, `ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`,
`σ₀ = 0`, `h₀ = 0` has an exact discrete solution with initial datum `0`. -/
theorem bench_instance :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (Θπ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5)
          (1 / 5) 1 1 0 0) 1
      ∧ ∀ a, (Θπ.fwd a).X 0 = fun _ => 0 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  have hI : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1 := by
    rw [Matrix.rank_one, Fintype.card_fin, min_self]
  obtain ⟨hJ, hc, hN⟩ := Spec.bench_nodeHyps (ν := Measure.dirac (0 : ℝ))
    (ℱ := Dissertation.WellPosedness.Enlarged.enlJoint ⊥ D bot_le) (P := P) (T := 1)
    (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (abar := 0) (cbar := 1 / 5) (Gbar := 1 / 5)
    (β₁ := 1) (β₂ := 1) (σ₀ := 0) (h₀ := 0) (d := 1) one_pos hI one_pos zero_le_one
    (fun h => absurd h (lt_irrefl 1)) (by norm_num) (by norm_num)
  have hτ₀ := apostMesh_pos (L := max (benchLip (d := 1) (Measure.dirac (0 : ℝ))
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1) (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 / 5))) hI one_ne_zero one_ne_zero zero_le_one hc
  obtain ⟨N, hN'⟩ := exists_nat_gt (1 / apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (max (benchLip (d := 1) (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1)
      (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5))) 1 1
    (min 1 (benchFloor (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1))
    (min 1 (benchFloor (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1)))
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hτ₀).trans hN'
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs := ((one_div_lt hτ₀ hNpos).mp hN').le
  obtain ⟨Θπ, hs, hf, h0, -, -⟩ := HVecTuple.wellPosed_two_sided_levyL2GridDriversEnl ⊥ D bot_le
    hind₀ hτ hI one_ne_zero one_ne_zero hc (hN N) hJ hτs (ξ₀ := fun _ _ => (0 : ℝ))
    (fun _ => memLp_const 0) (fun _ => stronglyMeasurable_const)
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θπ, hs, hf, h0⟩

end Dissertation.Aposteriori
