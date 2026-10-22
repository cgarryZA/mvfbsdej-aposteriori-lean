/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.System.PaperWeakSolution
import MVFBSDEJ.WellPosedness.System.ULiftMeasurable
import APosteriori.WellPosedness.System.Tuple
import APosteriori.Law.Triangle

/-!
# The channels of a solution as Hilbert-space-valued processes

The unknowns `(X, Y, Z, U)` of the system are stored as coordinate processes. The a-posteriori
paper measures them in the channels of the tuple space `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`:

* `stateVec X t ω = X_t(ω) ∈ ℝⁿ`, with the Euclidean norm (likewise for `Y`);
* `zMat Z ω s = Z_s(ω) ∈ ℝ^{m×d}`, with the Frobenius norm;
* `uFib ν U ω s = U_s(ω, ·) ∈ L²(ν; ℝᵐ)`, the class `uLift` of `e ↦ (U_{k,s}(ω, e))_k`, taken to
  be `0` when that vector is not square integrable.

For a tuple in `ℍ²_weak` the two integrand channels are jointly strongly measurable,
progressively measurable and of finite energy on the horizon, the energies being bounded by the
coordinate energies.

## Main definitions

* `stateVec` — the state `X_t(ω) ∈ ℝⁿ`.
* `zMat` — the Brownian integrand `Z_s(ω) ∈ ℝ^{m×d}`.
* `uFib` — the jump integrand `U_s(ω) ∈ L²(ν; ℝᵐ)`.

## Main statements

* `enorm_stateVec_sub_sq`, `enorm_zMat_sq`, `enorm_uFib_sq_le` — the channel norms by the
  coordinates.
* `stronglyMeasurable_zMat`, `progressivelyMeasurable_zMat`, `stronglyMeasurable_uFib`,
  `progressivelyMeasurable_uFib` — measurability of the integrand channels.
* `zMat_energy_lt_top`, `uFib_energy_lt_top` — the integrand channels of a tuple in `ℍ²_weak`
  have finite energy on the horizon.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System LevyStochCalc

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : Type*} [MeasurableSpace E] {n m d : ℕ}

/-- The state `X_t(ω) ∈ ℝⁿ` of the coordinate processes `X`. -/
noncomputable def stateVec (X : Fin n → ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => X i t ω

/-- The Brownian integrand `Z_s(ω) ∈ ℝ^{m×d}`, with the Frobenius norm. -/
noncomputable def zMat (Z : Fin m → ℝ → Ω → Fin d → ℝ) (ω : Ω) (s : ℝ) :
    EuclideanSpace ℝ (Fin m × Fin d) :=
  WithLp.toLp 2 fun p => Z p.1 s ω p.2

/-- The jump integrand `U_s(ω) ∈ L²(ν; ℝᵐ)`: the class of `e ↦ (U_{k,s}(ω, e))_k`, and `0` when
it is not square integrable. -/
noncomputable def uFib (ν : Measure E) (U : Fin m → ℝ → Ω → E → ℝ) (ω : Ω) (s : ℝ) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 ν :=
  uLift ν fun e k => U k s ω e

/-! ### Channel norms -/

omit [MeasurableSpace E] in
/-- The squared Euclidean norm of a state increment is the sum of the squared coordinate
increments. -/
theorem enorm_stateVec_sub_sq (X : Fin n → ℝ → Ω → ℝ) (t t' : ℝ) (ω : Ω) :
    ‖stateVec X t ω - stateVec X t' ω‖ₑ ^ 2 = ∑ i, ‖X i t ω - X i t' ω‖ₑ ^ 2 := by
  rw [stateVec, stateVec, ← WithLp.toLp_sub, enorm_toLp_sq]
  simp [enorm_eq_nnnorm]

omit [MeasurableSpace E] in
/-- The squared Euclidean norm of a state is the sum of its squared coordinates. -/
theorem enorm_stateVec_sq (X : Fin n → ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    ‖stateVec X t ω‖ₑ ^ 2 = ∑ i, ‖X i t ω‖ₑ ^ 2 := by
  rw [stateVec, enorm_toLp_sq]
  simp [enorm_eq_nnnorm]

omit [MeasurableSpace E] in
/-- The squared Frobenius norm of `Z_s(ω)` is the sum of its squared entries. -/
theorem enorm_zMat_sq (Z : Fin m → ℝ → Ω → Fin d → ℝ) (ω : Ω) (s : ℝ) :
    ‖zMat Z ω s‖ₑ ^ 2 = ∑ k, ∑ j, ‖Z k s ω j‖ₑ ^ 2 := by
  rw [zMat, enorm_toLp_sq, Fintype.sum_prod_type]
  simp [enorm_eq_nnnorm]

/-- The squared `L²(ν)` norm of `U_s(ω)` is at most `∑_k ∫_E U_{k,s}(ω, e)² ν(de)`. -/
theorem enorm_uFib_sq_le (ν : Measure E) (U : Fin m → ℝ → Ω → E → ℝ) (ω : Ω) (s : ℝ) :
    ‖uFib ν U ω s‖ₑ ^ 2 ≤ ∑ k, ∫⁻ e, ‖U k s ω e‖ₑ ^ 2 ∂ν := by
  refine (enorm_uLift_sq_le _).trans (le_of_eq ?_)
  simp [enorm_eq_nnnorm]

/-- The `L²(ν)` class of the zero vector is `0`. -/
theorem uLift_zero (ν : Measure E) :
    uLift ν (fun (_ : E) (_ : Fin m) => (0 : ℝ)) = 0 := by
  have h := enorm_uLift_sq_le (ν := ν) (fun (_ : E) (_ : Fin m) => (0 : ℝ))
  simp only [nnnorm_zero, ENNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, lintegral_zero, Finset.sum_const_zero, nonpos_iff_eq_zero, pow_eq_zero_iff,
    enorm_eq_zero] at h
  exact h

/-! ### Measurability -/

section Measurability

variable {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}

omit [MeasurableSpace E] in
/-- The Brownian channel of jointly measurable coordinates is jointly strongly measurable. -/
theorem stronglyMeasurable_zMat (hZ : ∀ k j, Measurable (Function.uncurry fun ω s => Z k s ω j)) :
    StronglyMeasurable (Function.uncurry (zMat Z)) :=
  ((WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun p : Fin m × Fin d => hZ p.1 p.2)).stronglyMeasurable

omit [MeasurableSpace E] in
/-- The Brownian channel of progressively measurable coordinates is progressively measurable. -/
theorem progressivelyMeasurable_zMat {ℱ : Filtration ℝ mΩ}
    (hZ : ∀ k j, Probability.ProgressivelyMeasurable ℱ fun ω s => Z k s ω j) :
    Probability.ProgressivelyMeasurable ℱ (zMat Z) := by
  intro t
  letI : MeasurableSpace Ω := ℱ t
  have heq : (fun p : Ω × ℝ => (Set.Iic t).indicator (zMat Z p.1) p.2)
      = fun p => (WithLp.toLp 2 fun q : Fin m × Fin d =>
          (Set.Iic t).indicator (fun s => Z q.1 s p.1 q.2) p.2 :
            EuclideanSpace ℝ (Fin m × Fin d)) := by
    funext p
    by_cases hp : p.2 ∈ Set.Iic t
    · simp only [Set.indicator_of_mem hp, zMat]
    · simp only [Set.indicator_of_notMem hp]
      rfl
  rw [heq]
  exact ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun q : Fin m × Fin d =>
    (hZ q.1 q.2 t).measurable)).stronglyMeasurable

variable [MeasurableSpace.CountablyGenerated E] {ν : Measure E} [SigmaFinite ν]

/-- The jump channel of jointly measurable coordinates is jointly strongly measurable. -/
theorem stronglyMeasurable_uFib (hU : ∀ k, Measurable fun p : Ω × ℝ × E => U k p.2.1 p.1 p.2.2) :
    StronglyMeasurable (Function.uncurry (uFib ν U)) :=
  stronglyMeasurable_uLift (u := fun p : Ω × ℝ => fun e k => U k p.2 p.1 e)
    (measurable_pi_iff.mpr fun k => (hU k).comp MeasurableEquiv.prodAssoc.measurable)

/-- The jump channel of marked progressively measurable coordinates is progressively
measurable. -/
theorem progressivelyMeasurable_uFib {ℱ : Filtration ℝ mΩ}
    (hU : ∀ k, Probability.MarkedProgressivelyMeasurable ℱ fun ω s e => U k s ω e) :
    Probability.ProgressivelyMeasurable ℱ (uFib ν U) := by
  intro t
  letI : MeasurableSpace Ω := ℱ t
  have heq : (fun p : Ω × ℝ => (Set.Iic t).indicator (uFib ν U p.1) p.2)
      = fun p => uLift ν fun e k => (Set.Iic t).indicator (fun s => U k s p.1 e) p.2 := by
    funext p
    by_cases hp : p.2 ∈ Set.Iic t
    · simp only [Set.indicator_of_mem hp, uFib]
    · simp only [Set.indicator_of_notMem hp]
      exact (uLift_zero ν).symm
  rw [heq]
  refine stronglyMeasurable_uLift
    (u := fun p : Ω × ℝ => fun e k => (Set.Iic t).indicator (fun s => U k s p.1 e) p.2)
    (measurable_pi_iff.mpr fun k => ?_)
  exact (hU k t).measurable.comp MeasurableEquiv.prodAssoc.measurable

end Measurability

/-! ### Energies -/

section Energy

variable {P : Measure Ω} [SFinite P] {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}

omit [MeasurableSpace E] [SFinite P] in
/-- The energy of the Brownian channel on a set of times is the sum of the energies of the
entries. -/
theorem lintegral_zMat_sq (hZ : ∀ k j, Measurable (Function.uncurry fun ω s => Z k s ω j))
    (S : Set ℝ) :
    ∫⁻ ω, ∫⁻ s in S, ‖zMat Z ω s‖ₑ ^ 2 ∂volume ∂P
      = ∑ k, ∑ j, ∫⁻ ω, ∫⁻ s in S, ‖Z k s ω j‖ₑ ^ 2 ∂volume ∂P := by
  have hm : ∀ k j, Measurable fun p : Ω × ℝ => ‖Z k p.2 p.1 j‖ₑ ^ 2 := fun k j =>
    (hZ k j).enorm.pow_const 2
  have hms : ∀ k j ω, Measurable fun s => ‖Z k s ω j‖ₑ ^ 2 := fun k j ω =>
    (hm k j).comp measurable_prodMk_left
  simp_rw [enorm_zMat_sq]
  have hin : ∀ ω, ∫⁻ s in S, ∑ k, ∑ j, ‖Z k s ω j‖ₑ ^ 2
      = ∑ k, ∑ j, ∫⁻ s in S, ‖Z k s ω j‖ₑ ^ 2 := fun ω => by
    rw [lintegral_finsetSum' _ fun k _ => (Finset.aemeasurable_fun_sum _ fun j _ =>
      (hms k j ω).aemeasurable)]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact lintegral_finsetSum' _ fun j _ => (hms k j ω).aemeasurable
  simp_rw [hin]
  have hmo : ∀ k j, Measurable fun ω => ∫⁻ s in S, ‖Z k s ω j‖ₑ ^ 2 := fun k j =>
    (hm k j).lintegral_prod_right'
  rw [lintegral_finsetSum' _ fun k _ => (Finset.aemeasurable_fun_sum _ fun j _ =>
    (hmo k j).aemeasurable)]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact lintegral_finsetSum' _ fun j _ => (hmo k j).aemeasurable

omit [SFinite P] in
/-- The energy of the jump channel on a set of times is at most the sum of the marked energies
of the coordinates. -/
theorem lintegral_uFib_sq_le {ν : Measure E} [SFinite ν]
    (hU : ∀ k, Measurable fun p : Ω × ℝ × E => U k p.2.1 p.1 p.2.2) (S : Set ℝ) :
    ∫⁻ ω, ∫⁻ s in S, ‖uFib ν U ω s‖ₑ ^ 2 ∂volume ∂P
      ≤ ∑ k, ∫⁻ ω, ∫⁻ s in S, ∫⁻ e, ‖U k s ω e‖ₑ ^ 2 ∂ν ∂volume ∂P := by
  have hm : ∀ k, Measurable fun p : Ω × ℝ × E => ‖U k p.2.1 p.1 p.2.2‖ₑ ^ 2 := fun k =>
    (hU k).enorm.pow_const 2
  calc ∫⁻ ω, ∫⁻ s in S, ‖uFib ν U ω s‖ₑ ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, ∫⁻ s in S, ∑ k, ∫⁻ e, ‖U k s ω e‖ₑ ^ 2 ∂ν ∂volume ∂P :=
        lintegral_mono fun ω => lintegral_mono fun s => enorm_uFib_sq_le ν U ω s
    _ = ∑ k, ∫⁻ ω, ∫⁻ s in S, ∫⁻ e, ‖U k s ω e‖ₑ ^ 2 ∂ν ∂volume ∂P := by
        have hs : ∀ k, Measurable fun p : Ω × ℝ => ∫⁻ e, ‖U k p.2 p.1 e‖ₑ ^ 2 ∂ν := fun k =>
          ((hm k).comp MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
        have hss : ∀ k ω, Measurable fun s => ∫⁻ e, ‖U k s ω e‖ₑ ^ 2 ∂ν := fun k ω =>
          (hs k).comp measurable_prodMk_left
        have hin : ∀ ω, ∫⁻ s in S, ∑ k, ∫⁻ e, ‖U k s ω e‖ₑ ^ 2 ∂ν
            = ∑ k, ∫⁻ s in S, ∫⁻ e, ‖U k s ω e‖ₑ ^ 2 ∂ν := fun ω =>
          lintegral_finsetSum' _ fun k _ => (hss k ω).aemeasurable
        simp_rw [hin]
        exact lintegral_finsetSum' _ fun k _ => (hs k).lintegral_prod_right'.aemeasurable

end Energy

/-! ### The integrand channels of a tuple in `ℍ²_weak` -/

variable [MeasurableSpace.CountablyGenerated E] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {T : ℝ} {X : Fin n → ℝ → Ω → ℝ}
  {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}

omit [MeasurableSpace.CountablyGenerated E] [SigmaFinite ν] in
theorem measurable_Z_of_tuple (h : PaperWeakTuple ℱ P ν T X Y Z U) (k : Fin m) (j : Fin d) :
    Measurable (Function.uncurry fun ω s => Z k s ω j) :=
  Brownian.Ito.measurable_uncurry_of_predictable (h.Z_pred k j)

omit [MeasurableSpace.CountablyGenerated E] [SigmaFinite ν] in
theorem measurable_U_of_tuple (h : PaperWeakTuple ℱ P ν T X Y Z U) (k : Fin m) :
    Measurable fun p : Ω × ℝ × E => U k p.2.1 p.1 p.2.2 :=
  (h.U_pred k).mono (Probability.markedPredictableSigma_le ℱ ν) le_rfl

omit [MeasurableSpace.CountablyGenerated E] [SigmaFinite ν] in
/-- The Brownian channel of a tuple in `ℍ²_weak` is jointly strongly measurable. -/
theorem stronglyMeasurable_zMat_of_tuple (h : PaperWeakTuple ℱ P ν T X Y Z U) :
    StronglyMeasurable (Function.uncurry (zMat Z)) :=
  stronglyMeasurable_zMat (measurable_Z_of_tuple h)

omit [MeasurableSpace.CountablyGenerated E] [SigmaFinite ν] in
/-- The Brownian channel of a tuple in `ℍ²_weak` is progressively measurable. -/
theorem progressivelyMeasurable_zMat_of_tuple (h : PaperWeakTuple ℱ P ν T X Y Z U) :
    Probability.ProgressivelyMeasurable ℱ (zMat Z) :=
  progressivelyMeasurable_zMat fun k j =>
    progressivelyMeasurable_of_predictable_of_vanish (h.Z_pred k) (h.Z_vanish k) j

/-- The jump channel of a tuple in `ℍ²_weak` is jointly strongly measurable. -/
theorem stronglyMeasurable_uFib_of_tuple (h : PaperWeakTuple ℱ P ν T X Y Z U) :
    StronglyMeasurable (Function.uncurry (uFib ν U)) :=
  stronglyMeasurable_uFib (measurable_U_of_tuple h)

/-- The jump channel of a tuple in `ℍ²_weak` is progressively measurable. -/
theorem progressivelyMeasurable_uFib_of_tuple (h : PaperWeakTuple ℱ P ν T X Y Z U) :
    Probability.ProgressivelyMeasurable ℱ (uFib ν U) :=
  progressivelyMeasurable_uFib fun k => (h.U_pred k).markedProgressivelyMeasurable

omit [MeasurableSpace.CountablyGenerated E] [SigmaFinite ν] in
/-- The Brownian channel of a tuple in `ℍ²_weak` has finite energy on the horizon,
`𝔼 ∫_0^T |Z_s|²_F ds < ∞`. -/
theorem zMat_energy_lt_top (h : PaperWeakTuple ℱ P ν T X Y Z U) :
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖zMat Z ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ := by
  rw [lintegral_zMat_sq (measurable_Z_of_tuple h)]
  refine ENNReal.sum_lt_top.mpr fun k _ => ENNReal.sum_lt_top.mpr fun j _ => ?_
  have := h.Z_sq k j
  simp only [Brownian.Ito.energy, ← enorm_eq_nnnorm] at this
  exact this.lt_top

omit [MeasurableSpace.CountablyGenerated E] in
/-- The jump channel of a tuple in `ℍ²_weak` has finite energy on the horizon,
`𝔼 ∫_0^T ‖U_s‖²_{L²(ν)} ds < ∞`. -/
theorem uFib_energy_lt_top (h : PaperWeakTuple ℱ P ν T X Y Z U) :
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖uFib ν U ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ := by
  refine (lintegral_uFib_sq_le (measurable_U_of_tuple h) _).trans_lt
    (ENNReal.sum_lt_top.mpr fun k _ => ?_)
  have := h.U_sq k
  simp only [Poisson.Compensated.markedEnergy, ← enorm_eq_nnnorm] at this
  exact this.lt_top

end APosteriori
