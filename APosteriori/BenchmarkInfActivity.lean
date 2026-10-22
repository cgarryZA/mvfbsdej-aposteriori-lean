/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import APosteriori.BenchmarkReg
import LevyStochCalc.Driver.Existence

/-!
# The infinite-activity Lévy measure of §6.1.5

The weighted infinite-activity variant of the linear benchmark (§6.1.5 of the a-posteriori paper,
used by Proposition 6.2) takes the Lévy measure

`ν_∞(de) = Λ e⁻² de` on `(0, 1]`,

of infinite total mass for `Λ > 0` (`∫_0^1 e⁻² de = ∞`), with the mark profile
`χ_∞(e) = e (1 + (√2/2) cos(π e))`, which lies in `L²(ν_∞)` since `|χ_∞(e)| ≤ 2 e` gives
`‖χ_∞‖² ≤ 4 |Λ|`, and the jump floor `h₀ = χ_∞ h` for a vector `h ∈ ℝⁿ`. Here `ν_∞` is a
σ-finite measure on `ℝ` carried by `(0, 1]`.

## Main definitions

* `nuInf` — the Lévy measure `Λ e⁻² de` on `(0, 1]`.
* `chiInf` — the mark profile `χ_∞(e) = e (1 + (√2/2) cos(π e))`.
* `h0Inf` — the jump floor `χ_∞ h ∈ L²(ν_∞; ℝⁿ)`.

## Main statements

* `nuInf_univ` — `ν_∞` has infinite total mass for `Λ > 0`.
* `lintegral_enorm_chiInf_sq_le` — `‖χ_∞‖²_{L²(ν_∞)} ≤ 4 |Λ|`.
* `memLp_chiInf`, `memLp_chiInf_smul` — `χ_∞ ∈ L²(ν_∞)` and `χ_∞ h ∈ L²(ν_∞; ℝⁿ)`.
-/

open MeasureTheory Filter ProbabilityTheory MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.Enlarged

/-! ### The Lévy measure and the mark profile -/

section Measure

variable {Λ : ℝ}

/-- The Lévy measure `ν_∞(de) = Λ e⁻² de` on `(0, 1]` of §6.1.5, as a measure on `ℝ`. -/
noncomputable def nuInf (Λ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc (0 : ℝ) 1)).withDensity fun e => ENNReal.ofReal (Λ / e ^ 2)

/-- `ν_∞` is σ-finite. -/
instance (Λ : ℝ) : SigmaFinite (nuInf Λ) := by
  unfold nuInf
  infer_instance

/-- **`ν_∞` has infinite total mass** for `Λ > 0`: `ν_∞((0, δ]) ≥ Λ / δ` for `δ ∈ (0, 1]`. -/
theorem nuInf_univ (hΛ : 0 < Λ) : nuInf Λ Set.univ = ⊤ := by
  rw [nuInf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  set δ := min 1 (Λ / (r + 1)) with hδ
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hΛ hr)
  have hδr : (r : ℝ) ≤ Λ / δ := by
    rw [le_div_iff₀ hδ0]
    calc (r : ℝ) * δ ≤ (r + 1) * (Λ / (r + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) hδ0.le hr.le
      _ = Λ := by field_simp
  calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (Λ / δ) := ENNReal.ofReal_le_ofReal hδr
    _ = ∫⁻ _e in Set.Ioc 0 δ, ENNReal.ofReal (Λ / δ ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
          ← ENNReal.ofReal_mul (div_nonneg hΛ.le (sq_nonneg δ))]
        congr 1
        field_simp
    _ ≤ ∫⁻ e in Set.Ioc 0 δ, ENNReal.ofReal (Λ / e ^ 2) :=
        setLIntegral_mono' measurableSet_Ioc fun e he => ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_left hΛ.le (pow_pos he.1 2) (pow_le_pow_left₀ he.1.le he.2 2))
    _ ≤ ∫⁻ e in Set.Ioc 0 1, ENNReal.ofReal (Λ / e ^ 2) :=
        lintegral_mono_set (Set.Ioc_subset_Ioc_right (min_le_left _ _))

/-- The mark profile `χ_∞(e) = e (1 + (√2/2) cos(π e))` of §6.1.5. -/
noncomputable def chiInf (e : ℝ) : ℝ :=
  e * (1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e))

/-- The mark profile is continuous. -/
theorem continuous_chiInf : Continuous chiInf := by
  unfold chiInf
  fun_prop

/-- `|χ_∞(e)| ≤ 2 e` for `e ≥ 0`. -/
theorem abs_chiInf_le {e : ℝ} (he : 0 ≤ e) : |chiInf e| ≤ 2 * e := by
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hs0 := Real.sqrt_nonneg 2
  have hc := Real.abs_cos_le_one (Real.pi * e)
  have h1 : |1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e)| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg (div_nonneg hs0 zero_le_two)]
    nlinarith [abs_nonneg (Real.cos (Real.pi * e))]
  rw [chiInf, abs_mul, abs_of_nonneg he, mul_comm 2 e]
  exact mul_le_mul_of_nonneg_left h1 he

/-- **`∫ |χ_∞|² dν_∞ ≤ 4 |Λ|`**. -/
theorem lintegral_enorm_chiInf_sq_le (Λ : ℝ) :
    ∫⁻ e, ‖chiInf e‖ₑ ^ 2 ∂nuInf Λ ≤ ENNReal.ofReal (4 * |Λ|) := by
  rw [nuInf, lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop)
    (continuous_chiInf.measurable.enorm.pow_const 2).aemeasurable]
  calc ∫⁻ e in Set.Ioc 0 1,
        ((fun e => ENNReal.ofReal (Λ / e ^ 2)) * fun e => ‖chiInf e‖ₑ ^ 2) e
      ≤ ∫⁻ _e in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (4 * |Λ|) := by
        refine setLIntegral_mono' measurableSet_Ioc fun e he => ?_
        have he0 : e ≠ 0 := he.1.ne'
        have he2 : 0 < e ^ 2 := pow_pos he.1 2
        have hχ : |chiInf e| ^ 2 ≤ (2 * e) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_chiInf_le he.1.le) 2
        simp only [Pi.mul_apply]
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (le_abs_self Λ) he2.le)) le_rfl).trans ?_
        rw [← ENNReal.ofReal_mul (div_nonneg (abs_nonneg Λ) he2.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |Λ| / e ^ 2 * |chiInf e| ^ 2 ≤ |Λ| / e ^ 2 * (2 * e) ^ 2 :=
              mul_le_mul_of_nonneg_left hχ (div_nonneg (abs_nonneg Λ) he2.le)
          _ = 4 * |Λ| := by field_simp; ring
    _ = ENNReal.ofReal (4 * |Λ|) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

/-- **`χ_∞ ∈ L²(ν_∞)`**. -/
theorem memLp_chiInf (Λ : ℝ) : MemLp chiInf 2 (nuInf Λ) :=
  memLp_two_of_lintegral_enorm_sq_lt_top continuous_chiInf.aestronglyMeasurable
    ((lintegral_enorm_chiInf_sq_le Λ).trans_lt ENNReal.ofReal_lt_top)

/-- **`χ_∞ h ∈ L²(ν_∞; ℝⁿ)`** for every `h ∈ ℝⁿ`. -/
theorem memLp_chiInf_smul {n : ℕ} (Λ : ℝ) (h : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun e => chiInf e • h) 2 (nuInf Λ) :=
  (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) h).comp_memLp' (memLp_chiInf Λ)

/-- The jump floor `h₀ = χ_∞ h ∈ L²(ν_∞; ℝⁿ)` of §6.1.5. -/
noncomputable def h0Inf {n : ℕ} (Λ : ℝ) (h : EuclideanSpace ℝ (Fin n)) :
    Lp (EuclideanSpace ℝ (Fin n)) 2 (nuInf Λ) :=
  (memLp_chiInf_smul Λ h).toLp _

/-- The jump floor is represented by `e ↦ χ_∞(e) h`. -/
theorem coeFn_h0Inf {n : ℕ} (Λ : ℝ) (h : EuclideanSpace ℝ (Fin n)) :
    h0Inf Λ h =ᵐ[nuInf Λ] fun e => chiInf e • h :=
  MemLp.coeFn_toLp _

end Measure

end APosteriori
