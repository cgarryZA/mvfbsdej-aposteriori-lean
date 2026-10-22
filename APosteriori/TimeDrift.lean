/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.TimeModulusExamples
import MVFBSDEJ.WellPosedness.Spec.Assumptions

/-!
# A drift term in time

For coefficients `C` and a map `φ : ℝ → ℝⁿ`, `C.addTimeDrift φ` has the drift `b(t, θ, μ) + φ(t)`
and the other coefficients of `C`. The term depends neither on the tuple nor on the law, so the
coefficient differences at a fixed time are those of `C`, and the term passes the hypotheses of the
paper from `C` to `C.addTimeDrift φ`:

* the joint Borel measurability of §2.2, when `φ` is measurable;
* Assumption 2.2, when `φ ∈ L²(0, T)`;
* Assumptions 2.3 and 2.5, with the same constants.

For time-independent `C` the time modulus (5.3) of `C.addTimeDrift φ` is bounded by the
increments of `φ`: if `|φ(t) − φ(s)| ≤ c` on `[0, T]`, then `ω(τ) ≤ c` for every `τ`. The
indicator drift `φ = 1_{[a, T]} e`, `0 < a ≤ T`, `e ≠ 0`, has `ω(τ) ≤ |e|` for every `τ` and
`ω(τ) ≥ |e| / w(0, δ₀) > 0` for every `τ > 0`, `w` the growth weight, so its time modulus is
finite and Assumption 5.4 fails.

## Main definitions

* `Coeffs.addTimeDrift` — the coefficients with the drift term.

## Main statements

* `jointBorel_addTimeDrift`, `assumption22_addTimeDrift`, `assumption23_addTimeDrift`,
  `assumption25_addTimeDrift` — the hypotheses of the paper pass to the drift term.
* `norm_indicator_sub_le` — an indicator of a constant moves by at most its norm.
* `growthHolder_zero_of_norm_sub_le` — bounded time increments are `0`-Hölder.
* `timeModulus_addTimeDrift_le` — the time modulus of a time-independent `C` with the drift term.
* `not_coeffTimeRegular_addTimeDrift_indicator` — the indicator drift fails Assumption 5.4.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-- The coefficients `C` with the drift term `φ(t)`: the drift `b(t, θ, μ) + φ(t)`, and the
diffusion, jump coefficient, driver and terminal function of `C`. -/
noncomputable def _root_.MVFBSDEJ.WellPosedness.System.Coeffs.addTimeDrift
    (C : Coeffs ν n m d) (φ : ℝ → EuclideanSpace ℝ (Fin n)) : Coeffs ν n m d where
  b t θ μ := C.b t θ μ + φ t
  σ := C.σ
  h := C.h
  f := C.f
  g := C.g

variable {C : Coeffs ν n m d} {φ : ℝ → EuclideanSpace ℝ (Fin n)}

/-- The drift differences at a fixed time are those of `C`. -/
theorem addTimeDrift_b_sub (t : ℝ) (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) :
    (C.addTimeDrift φ).b t θ μ - (C.addTimeDrift φ).b t θ' μ' = C.b t θ μ - C.b t θ' μ' := by
  simp only [Coeffs.addTimeDrift, add_sub_add_right_eq_sub]

/-- The pairing of the interior inequality of Assumption 2.5 is that of `C`. -/
theorem pairing27_addTimeDrift (G : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) (θ θ' : TupleH ν n m d)
    (μ μ' : P2 (TupleH ν n m d)) :
    pairing27 G (C.addTimeDrift φ) t θ θ' μ μ' = pairing27 G C t θ θ' μ μ' := by
  simp only [pairing27, addTimeDrift_b_sub]
  rfl

section Hypotheses

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {Ω : Type*} [MeasurableSpace Ω]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} {T L : ℝ}

/-- The joint Borel measurability of §2.2 passes to the drift term for a measurable `φ`. -/
theorem jointBorel_addTimeDrift (hJ : JointBorel T C) (hφ : Measurable φ) :
    JointBorel T (C.addTimeDrift φ) where
  b_meas := by
    have hc : Measurable[borel (Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d), borel ℝ]
        fun p : Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d => (p.1 : ℝ) :=
      (continuous_subtype_val.comp continuous_fst).borel_measurable
    have hb := hJ.b_meas
    rw [← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin n))] at hb ⊢
    rw [← BorelSpace.measurable_eq (α := ℝ)] at hc
    exact hb.add (hφ.comp hc)
  σ_meas := hJ.σ_meas
  h_meas := hJ.h_meas
  f_meas := hJ.f_meas
  g_meas := hJ.g_meas

/-- Assumption 2.2 passes to the drift term when `φ ∈ L²(0, T)`. -/
theorem assumption22_addTimeDrift {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (h : Assumption22 ℱ P T C ξ₀) (hφ : MemLp φ 2 (volume.restrict (Set.Ioo 0 T))) :
    Assumption22 ℱ P T (C.addTimeDrift φ) ξ₀ :=
  ⟨h.initial_meas, h.initial_memLp,
    { b_memLp := h.origin.b_memLp.add hφ
      σ_memLp := h.origin.σ_memLp
      h_memLp := h.origin.h_memLp
      f_memLp := h.origin.f_memLp }⟩

variable [IsProbabilityMeasure P]

/-- Assumption 2.3 passes to the drift term with the same constant. -/
theorem assumption23_addTimeDrift (h : Assumption23 ℱ P T L C) :
    Assumption23 ℱ P T L (C.addTimeDrift φ) := by
  refine ⟨h.nonneg, ?_, h.terminal⟩
  filter_upwards [h.interior] with t ht p hp p' hp'
  simpa only [Coeffs.addTimeDrift, add_sub_add_right_eq_sub] using ht p hp p' hp'

/-- Assumption 2.5 passes to the drift term with the same coupling matrix and constants. -/
theorem assumption25_addTimeDrift {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ : ℝ}
    (h : Assumption25 ℱ P T G α β₁ β₂ C) : Assumption25 ℱ P T G α β₁ β₂ (C.addTimeDrift φ) := by
  refine ⟨h.terminal, ?_, h.constants⟩
  filter_upwards [h.interior] with t ht
  simpa only [Mono27At, pairing27_addTimeDrift] using ht

end Hypotheses

/-! ### The time modulus -/

/-- An indicator of a constant moves by at most the norm of the constant. -/
theorem norm_indicator_sub_le (S : Set ℝ) (e : EuclideanSpace ℝ (Fin n)) (t s : ℝ) :
    ‖S.indicator (fun _ => e) t - S.indicator (fun _ => e) s‖ ≤ ‖e‖ := by
  simp only [Set.indicator]
  split_ifs <;> simp

section Modulus

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {T : ℝ}

/-- A coefficient whose time increments are at most `c ≥ 0` is growth-weighted `0`-Hölder with
constant `c`. -/
theorem growthHolder_zero_of_norm_sub_le {W : Type*} [NormedAddCommGroup W] {c : ℝ} (hc : 0 ≤ c)
    {ψ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → W}
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ θ μ, ‖ψ t θ μ - ψ s θ μ‖ ≤ c) :
    GrowthHolder T 0 c ψ := fun t ht s hs θ μ => by
  rw [Real.rpow_zero, mul_one]
  exact (hψ t ht s hs θ μ).trans (le_mul_of_one_le_right hc (one_le_growthWeight θ μ))

/-- **The time modulus with a drift term**: for time-independent `C` and `|φ(t) − φ(s)| ≤ c` for
`s, t ∈ [0, T]`, `c ≥ 0`, the coefficient time modulus of `C.addTimeDrift φ` is at most `c`. -/
theorem timeModulus_addTimeDrift_le (hC : TimeIndependent T C) {c : ℝ} (hc : 0 ≤ c)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ‖φ t - φ s‖ ≤ c) (τ : ℝ) :
    timeModulus T (C.addTimeDrift φ) τ ≤ ENNReal.ofReal c := by
  have hb : GrowthHolder T 0 c (C.addTimeDrift φ).b :=
    growthHolder_zero_of_norm_sub_le hc fun t ht s hs θ μ => by
      simp only [Coeffs.addTimeDrift]
      rw [(hC t ht s hs θ μ).1, add_sub_add_left_eq_sub]
      exact hφ t ht s hs
  have hσ : GrowthHolder T 0 c (C.addTimeDrift φ).σ :=
    growthHolder_zero_of_norm_sub_le hc fun t ht s hs θ μ => by
      simp only [Coeffs.addTimeDrift, (hC t ht s hs θ μ).2.1, sub_self, norm_zero]
      exact hc
  have hh : GrowthHolder T 0 c (C.addTimeDrift φ).h :=
    growthHolder_zero_of_norm_sub_le hc fun t ht s hs θ μ => by
      simp only [Coeffs.addTimeDrift, (hC t ht s hs θ μ).2.2.1, sub_self, norm_zero]
      exact hc
  have hf : GrowthHolder T 0 c (C.addTimeDrift φ).f :=
    growthHolder_zero_of_norm_sub_le hc fun t ht s hs θ μ => by
      simp only [Coeffs.addTimeDrift, (hC t ht s hs θ μ).2.2.2, sub_self, norm_zero]
      exact hc
  have h := timeModulus_le_of_growthHolder (τ := τ) hc le_rfl hb hσ hh hf
  rwa [Real.rpow_zero, mul_one] at h

/-- **A jump in time fails Assumption 5.4**: for time-independent `C`, `0 < a ≤ T` and `e ≠ 0`,
the coefficients with the drift term `1_{[a, T]}(t) e` have `ω(τ) ≥ |e| / w(0, δ₀) > 0` for every
`τ > 0`, `w` the growth weight, so `ω(τ)` does not vanish as `τ → 0⁺`. -/
theorem not_coeffTimeRegular_addTimeDrift_indicator (hC : TimeIndependent T C) {a : ℝ}
    (ha : 0 < a) (haT : a ≤ T) {e : EuclideanSpace ℝ (Fin n)} (he : e ≠ 0) :
    ¬ CoeffTimeRegular T (C.addTimeDrift ((Set.Icc a T).indicator fun _ => e)) := by
  intro hreg
  have hw₀ := growthWeight_pos (0 : TupleH ν n m d) (P2.dirac 0)
  have hq : 0 < ‖e‖ / growthWeight (0 : TupleH ν n m d) (P2.dirac 0) :=
    div_pos (norm_pos_iff.mpr he) hw₀
  obtain ⟨δ, hδ, hsmall⟩ := hreg.exists_timeModulus_le (half_pos hq)
  have hτ0 : 0 < min (δ / 2) a := lt_min (half_pos hδ) ha
  have hτa : min (δ / 2) a ≤ a := min_le_right _ _
  have hle := hsmall _ hτ0 ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have ht : a ∈ Set.Icc (0 : ℝ) T := ⟨ha.le, haT⟩
  have hs : a - min (δ / 2) a ∈ Set.Icc (0 : ℝ) T :=
    ⟨sub_nonneg.mpr hτa, (sub_le_self _ hτ0.le).trans haT⟩
  have hts : |a - (a - min (δ / 2) a)| ≤ min (δ / 2) a := by
    rw [sub_sub_cancel, abs_of_pos hτ0]
  have hge := (le_coeffModulus (ψ := (C.addTimeDrift ((Set.Icc a T).indicator fun _ => e)).b)
    ht hs hts 0 (P2.dirac 0)).trans coeffModulus_le_timeModulus_b
  have hnot : a - min (δ / 2) a ∉ Set.Icc a T := fun h => by linarith [h.1]
  have hdiff : (C.addTimeDrift ((Set.Icc a T).indicator fun _ => e)).b a 0 (P2.dirac 0)
      - (C.addTimeDrift ((Set.Icc a T).indicator fun _ => e)).b (a - min (δ / 2) a) 0
        (P2.dirac 0) = e := by
    simp only [Coeffs.addTimeDrift, Set.indicator_of_notMem hnot, (hC a ht _ hs 0 (P2.dirac 0)).1,
      add_zero, add_sub_cancel_left]
    exact Set.indicator_of_mem (Set.left_mem_Icc.mpr haT) _
  rw [hdiff] at hge
  have h := hge.trans hle
  rw [ENNReal.ofReal_le_ofReal_iff (half_pos hq).le] at h
  linarith

end Modulus

end APosteriori
