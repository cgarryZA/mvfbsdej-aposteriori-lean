/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkInstances

/-!
# Exact discrete solutions of the scalar benchmark over any mark measure

The linear benchmark `benchCoeffs` at `n = m = d = 1`, `G = 1`, `β₁ = β₂ = 1`, `T = 1`, over any
σ-finite mark measure `ν` on a countably generated mark space, with any jump floor `h₀ ∈ L²(ν)`,
any diffusion `σ₀`, `Ḡ ≥ 0` and the determinant condition `ā² < 4 (1 + c̄)` of Remark D.1, has an
exact discrete solution on a fine enough grid, over a probability space carrying a Lévy driver
with intensity `ν`.

## Main statements

* `APosteriori.exists_benchSolution_of_measure` — the exact discrete solution.
-/

open MeasureTheory ProbabilityTheory Filter MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
        MVFBSDEJ.WellPosedness.Enlarged

namespace APosteriori
open MVFBSDEJ APosteriori

open APosteriori.CoupledFBSDEJ APosteriori.Spec LevyStochCalc.Driver

/-- **The scalar linear benchmark has exact discrete solutions over any mark measure.** For a
σ-finite mark measure `ν` on a countably generated mark space, a jump floor `h₀ ∈ L²(ν)`, a
diffusion `σ₀`, `Ḡ ≥ 0` and `ā² < 4 (1 + c̄)`, some probability space carries a Lévy driver with
intensity `ν`, with `𝒢₀ = ⊥` and `T = 1`, on which, for some number `N` of steps, the linear
benchmark at `n = m = d = 1`, `G = 1`, `β₁ = β₂ = 1` has an exact discrete solution. -/
theorem exists_benchSolution_of_measure {E : Type} [MeasurableSpace E] (ν : Measure E)
    [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {abar cbar Gbar : ℝ}
    (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
    (hGbar : 0 ≤ Gbar) (hdet : abar ^ 2 < 4 * (1 + cbar)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 ν)
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      Θ.IsScheme
      ∧ Θ.Follows (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar 1 1 σ₀ h₀) 1 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 E ν
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  have hI : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1 := by
    rw [Matrix.rank_one, Fintype.card_fin, min_self]
  have hdet' : abar ^ 2 * (sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2)⁻¹ / 4
      < (1 + cbar) * 1 := by
    rw [sMin_one]
    linarith
  obtain ⟨hJ, hc, hN⟩ := bench_nodeHyps (ν := ν)
    (ℱ := enlJoint ⊥ D bot_le) (P := P) (T := 1)
    (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (abar := abar) (cbar := cbar) (Gbar := Gbar)
    (β₁ := 1) (β₂ := 1) (σ₀ := σ₀) (h₀ := h₀) (d := 1) one_pos hI
    one_pos zero_le_one (fun h => absurd h (lt_irrefl 1)) hGbar hdet'
  have hτ₀ := apostMesh_pos (L := max (benchLip (d := 1) ν
    (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar 1 1) (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ)
      Gbar)) hI one_ne_zero one_ne_zero zero_le_one hc
  obtain ⟨N, hN'⟩ := exists_nat_gt (1 / apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (max (benchLip (d := 1) ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar 1 1)
      (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ) Gbar)) 1 1
    (min 1 (benchFloor (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar 1 1))
    (min 1 (benchFloor (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar 1 1)))
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hτ₀).trans hN'
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs := ((one_div_lt hτ₀ hNpos).mp hN').le
  obtain ⟨Θ, hs, hf, -, -, -⟩ := HVecTuple.wellPosed_two_sided_levyL2GridDriversEnl ⊥ D bot_le
    hind₀ hτ hI one_ne_zero one_ne_zero hc (hN N) hJ hτs (ξ₀ := fun _ _ => (0 : ℝ))
    (fun _ => memLp_const 0) (fun _ => stronglyMeasurable_const)
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θ, hs, hf⟩

end APosteriori
