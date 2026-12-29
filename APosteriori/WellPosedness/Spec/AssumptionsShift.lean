/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.TimeModulus
import APosteriori.WellPosedness.System.Restart
import MVFBSDEJ.WellPosedness.Spec.Bridge23
import MVFBSDEJ.WellPosedness.Spec.Bridge25

/-!
# The standing assumptions for the restarted coefficients

Let `C` satisfy the standing assumptions on `[0, T]` over a filtration `ℱ`, and let `0 ≤ s`. The
coefficients `C(s + ·)` satisfy them on `[0, T - s]`, with the same constants, over every filtration
`𝒦` with `𝒦_t ⊆ ℱ_{s + t}` on `[0, T - s]`.

## Main statements

* `JointBorel.shift`, `OriginValues.shift`, `Assumption23.shift`, `Assumption25.shift`.
* `CoeffTimeRegular.shift` — the coefficient time modulus does not increase under a restart.
-/

open MeasureTheory Filter MVFBSDEJ.Law
open MVFBSDEJ.WellPosedness.System

namespace MVFBSDEJ.WellPosedness.Spec

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ 𝒦 : Filtration ℝ ‹MeasurableSpace Ω›}
  {T s L α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}

/-- **The joint Borel measurability (2.3) of the restarted coefficients.** -/
theorem JointBorel.shift (h : JointBorel T C) (hs : 0 ≤ s) : JointBorel (T - s) (C.shift s) := by
  have hc : Continuous fun p : Set.Icc (0 : ℝ) (T - s) × TupleH ν n m d × TupleP2WH ν n m d =>
      ((⟨s + p.1.1, by linarith [p.1.2.1], by linarith [p.1.2.2]⟩ : Set.Icc (0 : ℝ) T), p.2) := by
    fun_prop
  have hm := hc.borel_measurable
  exact ⟨h.b_meas.comp hm, h.σ_meas.comp hm, h.h_meas.comp hm, h.f_meas.comp hm, h.g_meas⟩

/-- A function in `L²(0, T)`, read from the time `s ≥ 0` on, lies in `L²(0, T - s)`. -/
theorem memLp_two_Ioo_add {F : Type*} [NormedAddCommGroup F] {a : ℝ → F} (hs : 0 ≤ s)
    (ha : MemLp a 2 (volume.restrict (Set.Ioo 0 T))) :
    MemLp (fun t => a (s + t)) 2 (volume.restrict (Set.Ioo 0 (T - s))) := by
  have hmp : MeasurePreserving (fun t : ℝ => s + t) (volume.restrict (Set.Ioo 0 (T - s)))
      (volume.restrict (Set.Ioo s T)) := by
    have := (measurePreserving_add_left volume s).restrict_preimage
      (measurableSet_Ioo (a := s) (b := T))
    rwa [Set.preimage_const_add_Ioo, sub_self] at this
  exact (ha.mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hs) le_rfl)
    ).comp_measurePreserving hmp

/-- **The origin values of the restarted coefficients** lie in `L²(0, T - s)`. -/
theorem OriginValues.shift (h : OriginValues T C) (hs : 0 ≤ s) :
    OriginValues (T - s) (C.shift s) := by
  exact ⟨memLp_two_Ioo_add hs h.b_memLp, memLp_two_Ioo_add hs h.σ_memLp,
    memLp_two_Ioo_add hs h.h_memLp, memLp_two_Ioo_add hs h.f_memLp⟩

/-- The diagonal inputs grow with the σ-algebra. -/
theorem diagonalInputs_mono {t t' : ℝ} (hle : 𝒦 t ≤ ℱ t') :
    diagonalInputs ν n m d 𝒦 P t ⊆ diagonalInputs ν n m d ℱ P t' :=
  fun _ hp => ⟨hp.1.mono hle, hp.2⟩

/-- **Assumption 2.3 for the restarted coefficients**, with the same constant, over a filtration
contained in the restarted one. -/
theorem Assumption23.shift (h : Assumption23 ℱ P T L C) (hs : 0 ≤ s) (hsT : s ≤ T)
    (hle : ∀ t, 0 ≤ t → 𝒦 t ≤ ℱ (s + t)) : Assumption23 𝒦 P (T - s) L (C.shift s) where
  nonneg := h.nonneg
  interior := by
    filter_upwards [ae_restrict_Icc_add hs h.interior, ae_restrict_mem measurableSet_Icc]
      with t ht ht0 p hp p' hp'
    exact ht p (diagonalInputs_mono (hle t ht0.1) hp) p' (diagonalInputs_mono (hle t ht0.1) hp')
  terminal XT XT' hX hX' hX2 hX2' := by
    have hT := hle (T - s) (sub_nonneg.2 hsT)
    rw [add_sub_cancel] at hT
    exact h.terminal XT XT' (hX.mono hT) (hX'.mono hT) hX2 hX2'

/-- **Assumption 2.5 for the restarted coefficients**, with the same coupling matrix and constants,
over a filtration contained in the restarted one. -/
theorem Assumption25.shift (h : Assumption25 ℱ P T G α β₁ β₂ C) (hs : 0 ≤ s) (hsT : s ≤ T)
    (hle : ∀ t, 0 ≤ t → 𝒦 t ≤ ℱ (s + t)) : Assumption25 𝒦 P (T - s) G α β₁ β₂ (C.shift s) where
  constants := h.constants
  interior := by
    filter_upwards [ae_restrict_Icc_add hs h.interior, ae_restrict_mem measurableSet_Icc]
      with t ht ht0 p hp p' hp'
    exact ht p (diagonalInputs_mono (hle t ht0.1) hp) p' (diagonalInputs_mono (hle t ht0.1) hp')
  terminal XT XT' hX hX' hX2 hX2' := by
    have hT := hle (T - s) (sub_nonneg.2 hsT)
    rw [add_sub_cancel] at hT
    exact h.terminal XT XT' (hX.mono hT) (hX'.mono hT) hX2 hX2'

end MVFBSDEJ.WellPosedness.Spec

namespace APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {T s : ℝ} {C : Coeffs ν n m d}

/-- The time modulus of a coefficient read from the time `s` on is at most its time modulus. -/
theorem coeffModulus_shift_le {W : Type*} [NormedAddCommGroup W] (hs : 0 ≤ s)
    (ψ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → W) (τ : ℝ) :
    coeffModulus (T - s) (fun t => ψ (s + t)) τ ≤ coeffModulus T ψ τ := by
  refine iSup₂_le fun t ht => iSup₂_le fun r hr => iSup_le fun htr => iSup₂_le fun θ μ => ?_
  exact le_coeffModulus (ψ := ψ) ⟨add_nonneg hs ht.1, by linarith [ht.2]⟩
    ⟨add_nonneg hs hr.1, by linarith [hr.2]⟩ (by rwa [add_sub_add_left_eq_sub]) θ μ

/-- **The coefficient time modulus does not increase under a restart.** -/
theorem timeModulus_shift_le (hs : 0 ≤ s) (τ : ℝ) :
    timeModulus (T - s) (C.shift s) τ ≤ timeModulus T C τ :=
  timeModulus_le ((coeffModulus_shift_le hs C.b τ).trans coeffModulus_le_timeModulus_b)
    ((coeffModulus_shift_le hs C.σ τ).trans coeffModulus_le_timeModulus_σ)
    ((coeffModulus_shift_le hs C.h τ).trans coeffModulus_le_timeModulus_h)
    ((coeffModulus_shift_le hs C.f τ).trans coeffModulus_le_timeModulus_f)

/-- **Coefficient time-regularity passes to the restarted coefficients.** -/
theorem CoeffTimeRegular.shift (h : CoeffTimeRegular T C) (hs : 0 ≤ s) :
    CoeffTimeRegular (T - s) (C.shift s) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (timeModulus_shift_le hs)

end APosteriori
