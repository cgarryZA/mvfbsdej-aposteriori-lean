/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.SlopeStep.Basic
import LevyStochCalc.Probability.GaussianAverageDeriv

/-!
# Gaussian smoothing of a nondecreasing `1`-Lipschitz function

For `g` nondecreasing and `1`-Lipschitz and `ε > 0` let `g_ε(y) = E g(y + w)`, `w ∼ N(0, ε²)`. Then
`g_ε` is of class `C¹` with derivative in `[0, 1]`, the derivative is `3 / (2 ε)`-Lipschitz, and
`|g_ε − g| ≤ ε`.

## Main statements

* `isSlopeField_gaussAvg` — the smoothed function is a slope field.
* `lipschitzWith_gaussD1_of_lipschitz` — its derivative is Lipschitz.
* `exists_slopeField_approx` — the three properties together.
-/

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace APosteriori.SlopeChain

open LevyStochCalc.Probability APosteriori.Slope

variable {g : ℝ → ℝ} {v : ℝ≥0}

/-- The Gaussian average of a nondecreasing `1`-Lipschitz function is a slope field. -/
theorem isSlopeField_gaussAvg (hgm : Monotone g) (hgL : LipschitzWith 1 g) (hv : v ≠ 0) :
    IsSlopeField (gaussAvg v g) (gaussD1 v g) where
  deriv := hasDerivAt_gaussAvg hv (.of_lipschitz hgL)
  cont := continuous_iff_continuousAt.2 fun y =>
    (hasDerivAt_gaussD1 hv (.of_lipschitz hgL) y).continuousAt
  mem y := by
    have hG := HasLinearGrowth.of_lipschitz hgL
    have hm : Monotone (gaussAvg v g) := fun x y hxy =>
      integral_mono (hG.integrable_translate v x) (hG.integrable_translate v y)
        fun w => hgm (add_le_add_left hxy w)
    refine ⟨?_, ?_⟩
    · rw [← (hasDerivAt_gaussAvg hv hG y).deriv]
      exact hm.deriv_nonneg
    · simpa using (le_abs_self _).trans (abs_gaussD1_le_of_lipschitz hv hgL y)

/-- For a `1`-Lipschitz function the derivative of the Gaussian average with variance `v` is
`3 / (2 √v)`-Lipschitz. -/
theorem lipschitzWith_gaussD1_of_lipschitz (hgL : LipschitzWith 1 g) (hv : v ≠ 0) :
    LipschitzWith (3 / 2 * (1 / √(v : ℝ))).toNNReal (gaussD1 v g) := by
  have hG := HasLinearGrowth.of_lipschitz hgL
  refine lipschitzWith_of_hasDerivAt_abs_le (hasDerivAt_gaussD1 hv hG) fun y => ?_
  have h := abs_gaussD2_le_of_affine (F := fun x => g x - g y) (y := y) (k := 0) (Λ := 1) hv
    zero_le_one fun w => by simpa [Real.dist_eq] using hgL.dist_le_mul (y + w) y
  rw [gaussD2_sub hG (.of_bounded continuous_const fun _ => le_rfl)] at h
  have h0 : gaussD2 v (fun _ => g y) y = 0 := by
    have := (hasDerivAt_gaussD1 hv (F := fun _ => g y)
      (.of_bounded continuous_const fun _ => le_rfl) y).deriv
    rw [← this, show gaussD1 v (fun _ => g y) = fun _ => 0 from funext (gaussD1_const v (g y))]
    simp
  rw [h0, sub_zero] at h
  simpa using h

/-- **Smoothing**: a nondecreasing `1`-Lipschitz function is within `ε` of a slope field whose
derivative is Lipschitz with a constant depending only on `ε`. -/
theorem exists_slopeField_approx {ε : ℝ} (hε : 0 < ε) (hgm : Monotone g)
    (hgL : LipschitzWith 1 g) :
    ∃ gε gε' : ℝ → ℝ, IsSlopeField gε gε' ∧ LipschitzWith (3 / 2 * (1 / ε)).toNNReal gε' ∧
      ∀ x, |gε x - g x| ≤ ε := by
  have hv : (ε ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have hs : √((ε ^ 2).toNNReal : ℝ) = ε := by
    rw [Real.coe_toNNReal _ (by positivity), Real.sqrt_sq hε.le]
  refine ⟨_, _, isSlopeField_gaussAvg hgm hgL hv, ?_, fun x => ?_⟩
  · have h := lipschitzWith_gaussD1_of_lipschitz hgL hv
    rwa [hs] at h
  · have h := abs_gaussAvg_sub_le_of_lipschitz hgL (ε ^ 2).toNNReal x
    rwa [hs, NNReal.coe_one, one_mul] at h

end APosteriori.SlopeChain
