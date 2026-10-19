/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.BenchmarkInfActivity
import LevyStochCalc.Poisson.Compensator

/-!
# The rate of the large marks of the infinite-activity Lévy measure

For `ν(de) = Λ e⁻² de` on `(0, 1]` (`nuInf`) and a cutoff `0 < η ≤ 1`, the marks `e > η` have
finite mass

`ν((η, ∞)) = ∫_η^1 Λ e⁻² de = Λ (η⁻¹ − 1)`,

so a Poisson random measure of intensity `dt ⊗ ν` on `[0, ∞) × ℝ` puts on `(s, t] × (η, ∞)`,
`0 ≤ s ≤ t`, a mean number `(t − s) Λ (η⁻¹ − 1)` of points.

## Main statements

* `intervalIntegral_div_sq` — `∫_η^1 Λ e⁻² de = Λ (η⁻¹ − 1)`.
* `nuInf_Ioi` — `ν((η, ∞)) = Λ (η⁻¹ − 1)`.
* `lintegral_count_Ioc_prod_Ioi_nuInf` — the mean count of `(s, t] × (η, ∞)`.
-/

open MeasureTheory

namespace Dissertation.Aposteriori

variable {Λ η : ℝ}

/-- **`∫_η^1 Λ e⁻² de = Λ (η⁻¹ − 1)`** for `0 < η ≤ 1`. -/
theorem intervalIntegral_div_sq (Λ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∫ e in η..1, Λ / e ^ 2 = Λ * (η⁻¹ - 1) := by
  have hpos : ∀ x ∈ Set.uIcc η 1, 0 < x := fun x hx => by
    rw [Set.uIcc_of_le hη1] at hx
    exact hη.trans_le hx.1
  have hderiv : ∀ x ∈ Set.uIcc η 1, HasDerivAt (fun e => -Λ * e⁻¹) (Λ / x ^ 2) x := by
    intro x hx
    have hx0 := (hpos x hx).ne'
    have h := (hasDerivAt_inv hx0).const_mul (-Λ)
    rw [show Λ / x ^ 2 = -Λ * -(x ^ 2)⁻¹ by ring]
    exact h
  have hcont : ContinuousOn (fun e : ℝ => Λ / e ^ 2) (Set.uIcc η 1) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun x hx => (pow_pos (hpos x hx) 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp only [inv_one, mul_one]
  ring

/-- **`ν((η, ∞)) = Λ (η⁻¹ − 1)`**: the marks above the cutoff `0 < η ≤ 1` have mass
`∫_η^1 Λ e⁻² de`. -/
theorem nuInf_Ioi (hΛ : 0 ≤ Λ) (hη : 0 < η) (hη1 : η ≤ 1) :
    nuInf Λ (Set.Ioi η) = ENNReal.ofReal (Λ * (η⁻¹ - 1)) := by
  have hset : Set.Ioi η ∩ Set.Ioc 0 1 = Set.Ioc η 1 := by
    ext e
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, -, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, hη.trans h1, h3⟩
  have hcont : ContinuousOn (fun e : ℝ => Λ / e ^ 2) (Set.Icc η 1) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun x hx => (pow_pos (hη.trans_le hx.1) 2).ne'
  have hint : IntegrableOn (fun e : ℝ => Λ / e ^ 2) (Set.Ioc η 1) :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [nuInf, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    hset, ← intervalIntegral_div_sq Λ hη hη1, intervalIntegral.integral_of_le hη1,
    ofReal_integral_eq_lintegral_ofReal hint]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun e he =>
    div_nonneg hΛ (sq_nonneg e)

/-- **The mean count of the marks above the cutoff**: a Poisson random measure of intensity
`dt ⊗ ν` puts on `(s, t] × (η, ∞)`, `0 ≤ s ≤ t`, a mean number `(t − s) Λ (η⁻¹ − 1)` of
points. -/
theorem lintegral_count_Ioc_prod_Ioi_nuInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (N : LevyStochCalc.Poisson.PoissonRandomMeasure P (nuInf Λ))
    (hΛ : 0 ≤ Λ) (hη : 0 < η) (hη1 : η ≤ 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫⁻ ω, N.N ω (Set.Ioc s t ×ˢ Set.Ioi η) ∂P
      = ENNReal.ofReal ((t - s) * (Λ * (η⁻¹ - 1))) := by
  have hν : nuInf Λ (Set.Ioi η) ≠ ⊤ := by
    rw [nuInf_Ioi hΛ hη hη1]
    exact ENNReal.ofReal_ne_top
  rw [LevyStochCalc.Poisson.Compensated.lintegral_count_eq_referenceIntensity N
      (measurableSet_Ioc.prod measurableSet_Ioi)
      (LevyStochCalc.Poisson.referenceIntensity_Ioc_prod_ne_top' hν s t),
    LevyStochCalc.Poisson.referenceIntensity, Measure.prod_prod,
    Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr (fun x hx => Set.mem_Ici.mpr (hs.trans hx.1.le)), Real.volume_Ioc,
    nuInf_Ioi hΛ hη hη1, ENNReal.ofReal_mul (sub_nonneg.mpr hst)]

end Dissertation.Aposteriori
