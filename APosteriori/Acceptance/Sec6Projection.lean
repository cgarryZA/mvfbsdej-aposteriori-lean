/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec6Projection
import APosteriori.Acceptance.Sec6

/-!
# The conditional cell average of Definition 5.2: proofs

## Main statements

* `APosteriori.Acceptance.def_reg_projection` — the conditional cell average is the unique
  square-integrable `ℱ_a`-measurable minimiser of the cell energy, by a Pythagorean identity.
* `APosteriori.Acceptance.def_reg_projection_hypotheses` — its hypotheses hold at the Brownian
  and jump integrands of a solution in `𝒮` of the linear benchmark.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
  LevyStochCalc.Driver

universe u w

/-- §5, the conditional cell average is the `ℱ_a`-measurable projection of the path. -/
theorem def_reg_projection : APosteriori.PaperSpec.def_reg_projection.{u, w} := by
  intro Ω mΩ P _ ℱ H _ _ _ V a b hab hV hq
  have hVm := memLp_cellAvg (ℱ := ℱ) hV hq
  have hcm : StronglyMeasurable (cellAvg ℱ P V a b) := stronglyMeasurable_cellAvg.mono (ℱ.le a)
  refine ⟨stronglyMeasurable_cellAvg, hVm, fun A hA hA2 => ?_⟩
  dsimp only
  have hsplit := lintegral_cell_sq_eq hV hq hA hA2
  have hvol : volume (Set.Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hin : ∀ ω, ∫⁻ s in Set.Icc a b, (2 * ‖cellAvg ℱ P V a b ω‖ₑ ^ 2 + 2 * ‖V ω s‖ₑ ^ 2)
      = 2 * volume (Set.Icc a b) * ‖cellAvg ℱ P V a b ω‖ₑ ^ 2
        + 2 * ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 := fun ω => by
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply
      MeasurableSet.univ, Set.univ_inter, lintegral_const_mul' _ _ (by norm_num)]
    ring
  have hfin : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖cellAvg ℱ P V a b ω - V ω s‖ₑ ^ 2 ∂volume ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      (lintegral_mono fun ω => lintegral_mono fun s => enorm_sub_sq_le _ _)
    simp_rw [hin]
    rw [lintegral_add_left ((hcm.enorm.pow_const 2).const_mul _),
      lintegral_const_mul _ (hcm.enorm.pow_const 2),
      lintegral_const_mul _ (measurable_enorm_sq hV).lintegral_prod_right']
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hvol)
      (lintegral_enorm_sq_lt_top hVm).ne, ENNReal.mul_ne_top (by norm_num) hq.ne⟩
  have hab' : ENNReal.ofReal (b - a) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hAm : AEMeasurable (fun ω => ‖A ω - cellAvg ℱ P V a b ω‖ₑ ^ 2) P :=
    (((hA.mono (ℱ.le a)).sub hcm.aestronglyMeasurable).enorm.pow_const 2)
  refine ⟨hsplit, by rw [hsplit]; exact le_add_self, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hsplit] at h
    have h0 : ENNReal.ofReal (b - a) * ∫⁻ ω, ‖A ω - cellAvg ℱ P V a b ω‖ₑ ^ 2 ∂P = 0 :=
      (ENNReal.add_left_inj hfin).mp (by rwa [zero_add])
    have h1 := (mul_eq_zero.mp h0).resolve_left hab'
    rw [lintegral_eq_zero_iff' hAm] at h1
    filter_upwards [h1] with ω hω
    simpa [sub_eq_zero] using hω
  · rw [hsplit, lintegral_congr_ae (g := fun _ => 0) (h.mono fun ω hω => by simp [hω]),
      lintegral_zero, mul_zero, zero_add]

/-- **The hypotheses of the projection hold at the integrands of a solution in `𝒮`.** For the
solution `(X, Y, Z, U)` of the linear benchmark of `sec6_hypotheses` (horizon `T = 1`), on the cell
`[0, 1]`, the Brownian integrand `zMat Z` (with values in `ℝ^{m×d}`) and the jump integrand
`uFib ν U` (with values in `L²(ν; ℝᵐ)`) are jointly strongly measurable and of finite energy. -/
theorem def_reg_projection_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)) (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1)
      (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ)
      (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ) (U : Fin 1 → ℝ → Ω → ℝ → ℝ),
      APosteriori.PaperSpec.ContinuousSolution D h𝒢₀ hind₀ 1 C ξ₀ X Y Z U
      ∧ (0 : ℝ) < 1
      ∧ StronglyMeasurable (Function.uncurry (zMat Z))
      ∧ (∫⁻ ω, ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖zMat Z ω t‖ₑ ^ 2 ∂volume ∂P) < ⊤
      ∧ StronglyMeasurable (Function.uncurry (uFib (Measure.dirac (0 : ℝ)) U))
      ∧ (∫⁻ ω, ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖uFib (Measure.dirac (0 : ℝ)) U ω t‖ₑ ^ 2 ∂volume ∂P)
        < ⊤ := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, -, -, -, -, X, Y, Z, U, -, -, -, -, -, -, -, -,
    hsol⟩ := sec6_hypotheses
  obtain ⟨γ, hs⟩ := id hsol
  exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, ξ₀, C, X, Y, Z, U, hsol, one_pos,
    stronglyMeasurable_zMat_of_tuple hs.toPaperWeakTuple, zMat_energy_lt_top hs.toPaperWeakTuple,
    stronglyMeasurable_uFib_of_tuple hs.toPaperWeakTuple, uFib_energy_lt_top hs.toPaperWeakTuple⟩

end APosteriori.Acceptance
