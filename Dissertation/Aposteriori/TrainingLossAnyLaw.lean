/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The training-loss bound for any law inputs and any averaging measure

The training-loss bound of §8.2.1 of the a-posteriori paper, `Eπ^train ≤ max(1, T) 𝓛`, for a
candidate simulated forward (`r₀ˣ = 0`, `Cˣ ≡ 0`) with no orthogonal martingale, rests on the
cumulative backward residual being the cumulative per-step defect, `Cʸᵢ = ∑_{j ≤ i} ρⱼ`, and on
Cauchy–Schwarz, `|Cʸᵢ|² ≤ N ∑ⱼ |ρⱼ|²`. Neither step looks at how the defects were formed.

Here the defects `ρ_{j,c}` and the terminal mismatches `e_c` are arbitrary almost everywhere
measurable functions on a measure space `(Ω, μ)`. So the coefficients may be evaluated at any law
inputs, random ones included, such as the same-batch empirical laws `μ̂ᵢ`, `ρ̂_N` of the
training batch; and `μ` may be the population law or the empirical measure of the batch. The
expectations are `[0, ∞]`-valued, so no integrability is assumed.

## Main results

* `sq_sum_Iic_le` — `(∑_{j ≤ i} ρⱼ)² ≤ N ∑ⱼ ρⱼ²` on `Fin N`.
* `sum_lintegral_sq_sum_Iic_le` — `E|∑_{j ≤ i} ρⱼ|² ≤ N ∑ⱼ E|ρⱼ|²`.
* `trainBound_anyLaw` — `E|e|² + maxᵢ E|∑_{j ≤ i} ρⱼ|² ≤ max(1, T) (E|e|² + τ⁻¹ ∑ⱼ E|ρⱼ|²)`
  when `N τ ≤ T`.
-/

open MeasureTheory
open scoped ENNReal

namespace Dissertation.Aposteriori

/-- The square of a partial sum over `j ≤ i` in `Fin N` is at most `N` times the sum of all the
squares. -/
theorem sq_sum_Iic_le {N : ℕ} (ρ : Fin N → ℝ) (i : Fin N) :
    (∑ j ∈ Finset.Iic i, ρ j) ^ 2 ≤ N * ∑ j, ρ j ^ 2 := by
  have hcard : ((Finset.Iic i).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ _).trans (Fintype.card_fin N).le
  have hsub : ∑ j ∈ Finset.Iic i, ρ j ^ 2 ≤ ∑ j, ρ j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => sq_nonneg _
  have hnn : 0 ≤ ∑ j ∈ Finset.Iic i, ρ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  calc (∑ j ∈ Finset.Iic i, ρ j) ^ 2
      ≤ (Finset.Iic i).card * ∑ j ∈ Finset.Iic i, ρ j ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ N * ∑ j, ρ j ^ 2 := mul_le_mul hcard hsub hnn (Nat.cast_nonneg N)

variable {Ω : Type*} [MeasurableSpace Ω] {N m : ℕ}

/-- **The cumulative defect bound** (8.1): for per-step defects `ρ_{j,c}` on any measure space,
`∑_c E|∑_{j ≤ i} ρ_{j,c}|² ≤ N ∑ⱼ ∑_c E|ρ_{j,c}|²` at every node `i`, the expectations
`[0, ∞]`-valued. -/
theorem sum_lintegral_sq_sum_Iic_le (μ : Measure Ω) (ρ : Fin N → Fin m → Ω → ℝ)
    (hρ : ∀ j c, AEMeasurable (ρ j c) μ) (i : Fin N) :
    ∑ c, ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ Finset.Iic i, ρ j c ω) ^ 2) ∂μ
      ≤ ENNReal.ofReal N * ∑ j, ∑ c, ∫⁻ ω, ENNReal.ofReal (ρ j c ω ^ 2) ∂μ := by
  have hmeas : ∀ j c, AEMeasurable (fun ω => ENNReal.ofReal (ρ j c ω ^ 2)) μ :=
    fun j c => ((hρ j c).pow_const 2).ennreal_ofReal
  calc ∑ c, ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ Finset.Iic i, ρ j c ω) ^ 2) ∂μ
      ≤ ∑ c, ∫⁻ ω, ENNReal.ofReal N * ∑ j, ENNReal.ofReal (ρ j c ω ^ 2) ∂μ := by
        refine Finset.sum_le_sum fun c _ => lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        exact ENNReal.ofReal_le_ofReal (sq_sum_Iic_le (fun j => ρ j c ω) i)
    _ = ∑ c, ENNReal.ofReal N * ∑ j, ∫⁻ ω, ENNReal.ofReal (ρ j c ω ^ 2) ∂μ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' _ fun j _ => hmeas j c]
    _ = ENNReal.ofReal N * ∑ j, ∑ c, ∫⁻ ω, ENNReal.ofReal (ρ j c ω ^ 2) ∂μ := by
        rw [← Finset.mul_sum, Finset.sum_comm]

/-- **The training-loss bound for any law inputs and any averaging measure**: for terminal
mismatches `e_c` and per-step defects `ρ_{j,c}` on any measure space, with `τ > 0` and
`N τ ≤ T`,
`∑_c E|e_c|² + maxᵢ ∑_c E|∑_{j ≤ i} ρ_{j,c}|²
  ≤ max(1, T) (∑_c E|e_c|² + τ⁻¹ ∑ⱼ ∑_c E|ρ_{j,c}|²)`,
the expectations `[0, ∞]`-valued. -/
theorem trainBound_anyLaw (μ : Measure Ω) {τ T : ℝ} (hτ : 0 < τ) (hNT : (N : ℝ) * τ ≤ T)
    (e : Fin m → Ω → ℝ) (ρ : Fin N → Fin m → Ω → ℝ) (hρ : ∀ j c, AEMeasurable (ρ j c) μ) :
    (∑ c, ∫⁻ ω, ENNReal.ofReal (e c ω ^ 2) ∂μ)
        + Finset.univ.sup (fun i : Fin N =>
            ∑ c, ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ Finset.Iic i, ρ j c ω) ^ 2) ∂μ)
      ≤ ENNReal.ofReal (max 1 T) * ((∑ c, ∫⁻ ω, ENNReal.ofReal (e c ω ^ 2) ∂μ)
          + (ENNReal.ofReal τ)⁻¹ * ∑ j, ∑ c, ∫⁻ ω, ENNReal.ofReal (ρ j c ω ^ 2) ∂μ) := by
  set A := ∑ c, ∫⁻ ω, ENNReal.ofReal (e c ω ^ 2) ∂μ
  set S := ∑ j, ∑ c, ∫⁻ ω, ENNReal.ofReal (ρ j c ω ^ 2) ∂μ
  have hcum : ∀ i : Fin N,
      ∑ c, ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ Finset.Iic i, ρ j c ω) ^ 2) ∂μ
        ≤ ENNReal.ofReal N * S :=
    sum_lintegral_sq_sum_Iic_le μ ρ hρ
  have hsup : Finset.univ.sup (fun i : Fin N =>
      ∑ c, ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ Finset.Iic i, ρ j c ω) ^ 2) ∂μ)
        ≤ ENNReal.ofReal T * ((ENNReal.ofReal τ)⁻¹ * S) := by
    refine Finset.sup_le fun i _ => (hcum i).trans ?_
    have hτ0 : ENNReal.ofReal τ ≠ 0 := (ENNReal.ofReal_pos.mpr hτ).ne'
    calc ENNReal.ofReal N * S
        = ENNReal.ofReal N * (ENNReal.ofReal τ * (ENNReal.ofReal τ)⁻¹) * S := by
          rw [ENNReal.mul_inv_cancel hτ0 ENNReal.ofReal_ne_top, mul_one]
      _ = ENNReal.ofReal ((N : ℝ) * τ) * ((ENNReal.ofReal τ)⁻¹ * S) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          ring
      _ ≤ ENNReal.ofReal T * ((ENNReal.ofReal τ)⁻¹ * S) := by
          gcongr
  have hM1 : 1 ≤ ENNReal.ofReal (max 1 T) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hMT : ENNReal.ofReal T ≤ ENNReal.ofReal (max 1 T) :=
    ENNReal.ofReal_le_ofReal (le_max_right _ _)
  calc A + Finset.univ.sup (fun i : Fin N =>
          ∑ c, ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ Finset.Iic i, ρ j c ω) ^ 2) ∂μ)
      ≤ ENNReal.ofReal (max 1 T) * A
          + ENNReal.ofReal (max 1 T) * ((ENNReal.ofReal τ)⁻¹ * S) := by
        gcongr
        · exact le_mul_of_one_le_left (by simp) hM1
        · exact hsup.trans (mul_le_mul_of_nonneg_right hMT (by simp))
    _ = ENNReal.ofReal (max 1 T) * (A + (ENNReal.ofReal τ)⁻¹ * S) := by rw [mul_add]

end Dissertation.Aposteriori
