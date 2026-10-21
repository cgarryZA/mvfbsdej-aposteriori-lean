/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.CompensatedPullOut
import LevyStochCalc.Poisson.PathwiseIdentity
import LevyStochCalc.Poisson.CompensatedDensityMarkApprox
import LevyStochCalc.Probability.MarkedPredictable

/-!
# The compensated integral of a mark field frozen over a cell

Let `N` be a Poisson random measure of intensity `ν` for a filtration `ℱ` and `(s, t]` a cell with
`0 ≤ s < t`. A *cell mark* for `ℱ_s` is a mark field `u : Ω → E → ℝ`, measurable for
`ℱ_s ⊗ 𝓔`, with `𝔼 ∫_E u² dν < ∞`. The integrand `(r, e) ↦ 1_{(s,t]}(r) u(e)` is then
admissible for the compensated integral: it is jointly measurable, marked progressively
measurable, and of energy at most `T 𝔼 ∫_E u² dν` on the horizon `[0, T]`. Its compensated
integral vanishes at `s`, is additive in `u`, and obeys the bound on differences

`𝔼 |∫_0^r ∫ 1_{(s,t]} u dÑ − ∫_0^r ∫ 1_{(s,t]} u' dÑ|² ≤ r 𝔼 ∫_E (u − u')² dν`.

For the elementary cell mark `c(ω) 1_B(e)`, with `c` bounded and `ℱ_s`-measurable and
`ν(B) < ∞`, the integrand is the indicator of the predictable rectangle `(s, t] × B` with the
coefficient `c` known at `s`. Such an integrand is carried by a window of finite intensity, so
its compensated integral is the difference of its pathwise integrals against `N` and against the
reference intensity: `∫_0^t ∫ 1_{(s,t]} c 1_B dÑ = c Ñ((s, t] × B)`.

## Main definitions

* `frozenMark` — the integrand `(r, e) ↦ 1_{(s,t]}(r) u(e)`.
* `IsCellMark` — measurability for `ℱ_s ⊗ 𝓔` and finite energy of a mark field.
* `cellComp` — the compensated integral `r ↦ ∫_0^r ∫ 1_{(s,t]} u dÑ` of a cell mark.

## Main statements

* `measurable_frozenMark`, `markedProgressivelyMeasurable_frozenMark`, `frozenMark_sq_int` —
  the frozen integrand is admissible.
* `stochasticIntegral_frozenMark_eq_cellComp` — `cellComp` is the compensated integral of the
  frozen integrand, whatever the admissibility proofs.
* `cellComp_start` — the compensated integral vanishes at `s`.
* `cellComp_add`, `cellComp_finsetSum` — additivity in the cell mark.
* `lintegral_sq_cellComp_sub_le` — the bound on differences.
* `cellComp_elem` — `∫_0^t ∫ 1_{(s,t]} c 1_B dÑ = c Ñ((s, t] × B)`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace APosteriori
open APosteriori

open LevyStochCalc LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated

universe u v

section Defs

variable {Ω : Type u} {E : Type v}

/-- The integrand `(r, e) ↦ 1_{(s,t]}(r) u(ω, e)` of a mark field `u` frozen over the cell
`(s, t]`. -/
noncomputable def frozenMark (s t : ℝ) (u : Ω → E → ℝ) (ω : Ω) (r : ℝ) (e : E) : ℝ :=
  (Set.Ioc s t).indicator (fun _ => u ω e) r

theorem frozenMark_eq_indicator_mul (s t : ℝ) (u : Ω → E → ℝ) (ω : Ω) (r : ℝ) (e : E) :
    frozenMark s t u ω r e = (Set.Ioc s t).indicator (fun _ => (1 : ℝ)) r * u ω e := by
  simp only [frozenMark, Set.indicator_apply]
  split_ifs <;> simp

theorem frozenMark_of_le {s t : ℝ} (u : Ω → E → ℝ) (ω : Ω) {r : ℝ} (hr : r ≤ s) (e : E) :
    frozenMark s t u ω r e = 0 :=
  Set.indicator_of_notMem (fun h => absurd hr (not_le.mpr h.1)) _

theorem nnnorm_frozenMark_le (s t : ℝ) (u : Ω → E → ℝ) (ω : Ω) (r : ℝ) (e : E) :
    ‖frozenMark s t u ω r e‖₊ ≤ ‖u ω e‖₊ := by
  simp only [frozenMark, Set.indicator_apply]
  split_ifs <;> simp

theorem frozenMark_sub (s t : ℝ) (u u' : Ω → E → ℝ) (ω : Ω) (r : ℝ) (e : E) :
    frozenMark s t u ω r e - frozenMark s t u' ω r e
      = frozenMark s t (fun ω e => u ω e - u' ω e) ω r e := by
  simp only [frozenMark, Set.indicator_apply]
  split_ifs <;> simp

theorem frozenMark_add (s t : ℝ) (u u' : Ω → E → ℝ) :
    frozenMark s t (fun ω e => u ω e + u' ω e)
      = fun ω r e => frozenMark s t u ω r e + frozenMark s t u' ω r e := by
  funext ω r e
  simp only [frozenMark, Set.indicator_apply]
  split_ifs <;> simp

theorem frozenMark_zero (s t : ℝ) :
    frozenMark s t (fun (_ : Ω) (_ : E) => (0 : ℝ)) = fun _ _ _ => 0 := by
  funext ω r e
  simp [frozenMark]

/-- The elementary frozen integrand is the indicator of the rectangle `(s, t] × B` with the
coefficient `c`. -/
theorem frozenMark_elem (s t : ℝ) (c : Ω → ℝ) (B : Set E) :
    frozenMark s t (fun ω e => c ω * B.indicator (fun _ => (1 : ℝ)) e)
      = fun ω r e => (Set.Ioc s t ×ˢ B).indicator (fun _ => c ω) (r, e) := by
  funext ω r e
  by_cases hr : r ∈ Set.Ioc s t <;> by_cases he : e ∈ B
  · rw [frozenMark, Set.indicator_of_mem hr, Set.indicator_of_mem he,
      Set.indicator_of_mem (Set.mk_mem_prod hr he), mul_one]
  · rw [frozenMark, Set.indicator_of_mem hr, Set.indicator_of_notMem he,
      Set.indicator_of_notMem (fun h => he h.2), mul_zero]
  · rw [frozenMark, Set.indicator_of_notMem hr, Set.indicator_of_notMem (fun h => hr h.1)]
  · rw [frozenMark, Set.indicator_of_notMem hr, Set.indicator_of_notMem (fun h => hr h.1)]

end Defs

variable {Ω : Type u} {m m' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} {ν : Measure E}

/-! ### Cell marks -/

variable (m P ν) in
/-- A cell mark for the σ-algebra `m`: a mark field measurable for `m ⊗ 𝓔` with
`𝔼 ∫_E u² dν < ∞`. -/
def IsCellMark (u : Ω → E → ℝ) : Prop :=
  Measurable[m.prod mE] (Function.uncurry u) ∧
    ∫⁻ ω, ∫⁻ e, (‖u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P < ⊤

namespace IsCellMark
open APosteriori

variable {u u' : Ω → E → ℝ}

omit mΩ in
theorem prod_mono (h : m ≤ m') : m.prod mE ≤ m'.prod mE :=
  sup_le_sup_right (MeasurableSpace.comap_mono h) _

/-- A cell mark is jointly measurable for the ambient σ-algebra. -/
theorem measurable (hu : IsCellMark m P ν u) (hm : m ≤ mΩ) :
    Measurable (Function.uncurry u) :=
  hu.1.mono (prod_mono hm) le_rfl

theorem zero : IsCellMark m P ν fun (_ : Ω) (_ : E) => (0 : ℝ) :=
  ⟨measurable_const, by simp⟩

/-- The squared norm of a cell mark is jointly measurable for the ambient σ-algebra. -/
theorem measurable_nnnorm_sq (hu : IsCellMark m P ν u) (hm : m ≤ mΩ) :
    Measurable fun p : Ω × E => (‖u p.1 p.2‖₊ : ℝ≥0∞) ^ 2 :=
  (hu.measurable hm).nnnorm.coe_nnreal_ennreal.pow_const 2

variable [SFinite ν]

theorem add (hm : m ≤ mΩ) (hu : IsCellMark m P ν u) (hu' : IsCellMark m P ν u') :
    IsCellMark m P ν fun ω e => u ω e + u' ω e := by
  refine ⟨hu.1.add hu'.1, ?_⟩
  have h1 := hu.measurable_nnnorm_sq hm
  have h2 := hu'.measurable_nnnorm_sq hm
  calc ∫⁻ ω, ∫⁻ e, (‖u ω e + u' ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P
      ≤ ∫⁻ ω, ∫⁻ e, 2 * ((‖u ω e‖₊ : ℝ≥0∞) ^ 2 + (‖u' ω e‖₊ : ℝ≥0∞) ^ 2) ∂ν ∂P :=
        lintegral_mono fun ω => lintegral_mono fun e => sq_nnnorm_add_le_two_mul _ _
    _ = 2 * ((∫⁻ ω, ∫⁻ e, (‖u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P)
          + ∫⁻ ω, ∫⁻ e, (‖u' ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P) := by
        have hin : ∀ ω, ∫⁻ e, 2 * ((‖u ω e‖₊ : ℝ≥0∞) ^ 2 + (‖u' ω e‖₊ : ℝ≥0∞) ^ 2) ∂ν
            = 2 * ((∫⁻ e, (‖u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν) + ∫⁻ e, (‖u' ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν) := by
          intro ω
          have hf : Measurable fun e => (‖u ω e‖₊ : ℝ≥0∞) ^ 2 := h1.comp measurable_prodMk_left
          rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left hf]
        simp_rw [hin]
        have hg : Measurable fun ω => ∫⁻ e, (‖u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν :=
          h1.lintegral_prod_right'
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left hg]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.mpr ⟨hu.2, hu'.2⟩)

theorem finsetSum {ι : Type*} (hm : m ≤ mΩ) {S : Finset ι} {u : ι → Ω → E → ℝ}
    (hu : ∀ i ∈ S, IsCellMark m P ν (u i)) :
    IsCellMark m P ν fun ω e => ∑ i ∈ S, u i ω e := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero : IsCellMark m P ν fun (_ : Ω) (_ : E) => (0 : ℝ))
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact add hm (hu a (Finset.mem_insert_self a S))
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

omit [SFinite ν] in
/-- **An elementary cell mark.** For a bounded `m`-measurable `c` and a measurable `B` with
`ν(B) < ∞`, `c(ω) 1_B(e)` is a cell mark. -/
theorem elem [IsFiniteMeasure P] {c : Ω → ℝ} (hc : StronglyMeasurable[m] c) {M : ℝ}
    (hcM : ∀ ω, |c ω| ≤ M) {B : Set E} (hB : MeasurableSet B) (hBν : ν B ≠ ⊤) :
    IsCellMark m P ν fun ω e => c ω * B.indicator (fun _ => (1 : ℝ)) e := by
  refine ⟨?_, ?_⟩
  · letI : MeasurableSpace Ω := m
    exact (hc.measurable.comp measurable_fst).mul
      ((measurable_const.indicator hB).comp measurable_snd)
  · have hpt : ∀ ω e, (‖c ω * B.indicator (fun _ => (1 : ℝ)) e‖₊ : ℝ≥0∞) ^ 2
        ≤ ENNReal.ofReal (M ^ 2) * B.indicator (fun _ => (1 : ℝ≥0∞)) e := by
      intro ω e
      by_cases he : e ∈ B
      · rw [Set.indicator_of_mem he, Set.indicator_of_mem he, mul_one, mul_one,
          coe_nnnorm_sq_eq_ofReal_sq]
        exact ENNReal.ofReal_le_ofReal (by
          nlinarith [abs_nonneg (c ω), hcM ω, sq_abs (c ω)])
      · simp [Set.indicator_of_notMem he]
    calc ∫⁻ ω, ∫⁻ e, (‖c ω * B.indicator (fun _ => (1 : ℝ)) e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P
        ≤ ∫⁻ _, ∫⁻ e, ENNReal.ofReal (M ^ 2) * B.indicator (fun _ => (1 : ℝ≥0∞)) e ∂ν ∂P :=
          lintegral_mono fun ω => lintegral_mono fun e => hpt ω e
      _ = ENNReal.ofReal (M ^ 2) * ν B * P Set.univ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_const hB,
            one_mul, lintegral_const]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBν.lt_top)
          (measure_lt_top P _)

end IsCellMark

/-! ### Admissibility of the frozen integrand -/

section Admissible

variable (s t : ℝ) {u : Ω → E → ℝ}

omit mE in
/-- The frozen mark profile is jointly measurable. -/
theorem measurable_frozenMark [MeasurableSpace E] (hu : Measurable (Function.uncurry u)) :
    Measurable fun p : Ω × ℝ × E => frozenMark s t u p.1 p.2.1 p.2.2 := by
  simp_rw [frozenMark_eq_indicator_mul]
  exact ((measurable_const.indicator measurableSet_Ioc).comp
    (measurable_fst.comp measurable_snd)).mul
    (hu.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- **The frozen integrand of a cell mark for `ℱ_s` is marked progressively measurable.** -/
theorem markedProgressivelyMeasurable_frozenMark {ℱ : MeasureTheory.Filtration ℝ mΩ}
    (hu : IsCellMark (ℱ s) P ν u) :
    Probability.MarkedProgressivelyMeasurable ℱ (frozenMark s t u) := by
  intro T
  have e : (fun p : Ω × ℝ × E =>
      (Set.Iic T).indicator (fun r => frozenMark s t u p.1 r p.2.2) p.2.1)
      = fun p => (Set.Iic T ∩ Set.Ioc s t).indicator (fun _ => (1 : ℝ)) p.2.1 * u p.1 p.2.2 := by
    funext p
    simp only [frozenMark, Set.indicator_apply, Set.mem_inter_iff]
    split_ifs <;> simp_all
  rw [e]
  rcases le_or_gt T s with hTs | hsT
  · have hz : (fun p : Ω × ℝ × E =>
        (Set.Iic T ∩ Set.Ioc s t).indicator (fun _ => (1 : ℝ)) p.2.1 * u p.1 p.2.2)
        = fun _ => 0 := by
      funext p
      have : p.2.1 ∉ Set.Iic T ∩ Set.Ioc s t := fun h =>
        absurd (h.1.trans hTs) (not_le.mpr h.2.1)
      simp [this]
    rw [hz]
    exact stronglyMeasurable_const
  · letI : MeasurableSpace Ω := ℱ T
    have hu' : Measurable (Function.uncurry u) :=
      hu.1.mono (IsCellMark.prod_mono (ℱ.mono hsT.le)) le_rfl
    exact (((measurable_const.indicator (measurableSet_Iic.inter measurableSet_Ioc)).comp
      (measurable_fst.comp measurable_snd)).mul
      (hu'.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).stronglyMeasurable

omit mΩ in
/-- The energy of the frozen integrand on `[0, T]` is at most `T 𝔼 ∫_E u² dν`. -/
theorem lintegral_frozenMark_sq_le [MeasurableSpace Ω] {P : Measure Ω} (u : Ω → E → ℝ)
    (T : ℝ) :
    ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e, (‖frozenMark s t u ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P
      ≤ (∫⁻ ω, ∫⁻ e, (‖u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P) * ENNReal.ofReal T := by
  calc ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e, (‖frozenMark s t u ω r e‖₊ : ℝ≥0∞) ^ 2
        ∂ν ∂volume ∂P
      ≤ ∫⁻ ω, ∫⁻ _ in Set.Icc (0 : ℝ) T, ∫⁻ e, (‖u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P :=
        lintegral_mono fun ω => lintegral_mono fun r => lintegral_mono fun e => by
          gcongr
          exact_mod_cast nnnorm_frozenMark_le s t u ω r e
    _ = (∫⁻ ω, ∫⁻ e, (‖u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P) * ENNReal.ofReal T := by
        simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

/-- The frozen integrand of a cell mark has finite energy on every horizon. -/
theorem frozenMark_sq_int (hu : IsCellMark m P ν u) :
    ∀ T, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖frozenMark s t u ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤ := fun T _ =>
  (lintegral_frozenMark_sq_le s t u T).trans_lt (ENNReal.mul_lt_top hu.2 ENNReal.ofReal_lt_top)

end Admissible

/-! ### The compensated integral of a frozen cell mark -/

section Integral

variable [IsProbabilityMeasure P] [SigmaFinite ν] (N : PoissonRandomMeasure P ν)
  (ℱ : MeasureTheory.Filtration ℝ mΩ) (hℱ : IsPoissonFiltration N ℱ) {s t : ℝ}

/-- The compensated integral depends on the integrand only through its values. -/
theorem stochasticIntegral_congr_fun'
    {φ ψ : Ω → ℝ → E → ℝ} (h : φ = ψ)
    (hφm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hφp : Probability.MarkedProgressivelyMeasurable ℱ φ)
    (hφq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (hψm : Measurable fun p : Ω × ℝ × E => ψ p.1 p.2.1 p.2.2)
    (hψp : Probability.MarkedProgressivelyMeasurable ℱ ψ)
    (hψq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖ψ ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) (T : ℝ) :
    stochasticIntegral N ℱ hℱ φ hφm hφp hφq T = stochasticIntegral N ℱ hℱ ψ hψm hψp hψq T := by
  subst h
  rfl

variable (s t) in
/-- The compensated integral `∫_0^T ∫ 1_{(s,t]} u dÑ` of a cell mark `u` for `ℱ_s`. -/
noncomputable def cellComp (u : Ω → E → ℝ) (hu : IsCellMark (ℱ s) P ν u) (T : ℝ) : Ω → ℝ :=
  stochasticIntegral N ℱ hℱ (frozenMark s t u) (measurable_frozenMark s t (hu.measurable (ℱ.le s)))
    (markedProgressivelyMeasurable_frozenMark s t hu) (frozenMark_sq_int s t hu) T

variable {u u' : Ω → E → ℝ}

/-- `cellComp` is the compensated integral of the frozen integrand, whatever the admissibility
proofs. -/
theorem stochasticIntegral_frozenMark_eq_cellComp (hu : IsCellMark (ℱ s) P ν u)
    (hm : Measurable fun p : Ω × ℝ × E => frozenMark s t u p.1 p.2.1 p.2.2)
    (hp : Probability.MarkedProgressivelyMeasurable ℱ (frozenMark s t u))
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖frozenMark s t u ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) (T : ℝ) :
    stochasticIntegral N ℱ hℱ (frozenMark s t u) hm hp hq T = cellComp N ℱ hℱ s t u hu T :=
  rfl

/-- The compensated integral of a frozen cell mark vanishes at the start of the cell. -/
theorem cellComp_start (hs : 0 ≤ s) (hu : IsCellMark (ℱ s) P ν u) :
    cellComp N ℱ hℱ s t u hu s =ᵐ[P] 0 :=
  stochasticIntegral_ae_zero_of_vanishing N hℱ _ _ _ _ hs
    fun ω _ e hr => frozenMark_of_le u ω hr e

/-- **Additivity of the compensated integral in the cell mark.** -/
theorem cellComp_add (hu : IsCellMark (ℱ s) P ν u) (hu' : IsCellMark (ℱ s) P ν u') {T : ℝ}
    (hT : 0 < T) :
    cellComp N ℱ hℱ s t (fun ω e => u ω e + u' ω e) (hu.add (ℱ.le s) hu') T
      =ᵐ[P] fun ω => cellComp N ℱ hℱ s t u hu T ω + cellComp N ℱ hℱ s t u' hu' T ω := by
  have hm := measurable_frozenMark s t (hu.measurable (ℱ.le s))
  have hm' := measurable_frozenMark s t (hu'.measurable (ℱ.le s))
  have hp := markedProgressivelyMeasurable_frozenMark s t (ℱ := ℱ) hu
  have hp' := markedProgressivelyMeasurable_frozenMark s t (ℱ := ℱ) hu'
  have hq := frozenMark_sq_int s t hu
  have hq' := frozenMark_sq_int s t hu'
  rw [cellComp, stochasticIntegral_congr_fun' N ℱ hℱ (frozenMark_add s t u u') _ _ _
    (hm.add hm') (markedProgressivelyMeasurable_add hp hp')
    (fun T hT => (markedEnergy_add_ne_top (P := P) (ν := ν) hm hm' (hq T hT).ne
      (hq' T hT).ne).lt_top)]
  exact stochasticIntegral_add N ℱ hℱ hm hm' hp hp' hq hq' _ _ _ hT

/-- `cellComp` depends on the cell mark only through its values. -/
theorem cellComp_congr (h : u = u') (hu : IsCellMark (ℱ s) P ν u) (hu' : IsCellMark (ℱ s) P ν u')
    (T : ℝ) : cellComp N ℱ hℱ s t u hu T = cellComp N ℱ hℱ s t u' hu' T := by
  subst h
  rfl

/-- The compensated integral of the zero cell mark vanishes. -/
theorem cellComp_zero {T : ℝ} (hT : 0 < T) :
    cellComp N ℱ hℱ s t (fun _ _ => 0) IsCellMark.zero T =ᵐ[P] 0 := by
  rw [cellComp, stochasticIntegral_congr_fun' N ℱ hℱ (frozenMark_zero s t) _ _ _ measurable_const
    (markedProgressivelyMeasurable_zero ℱ) (fun T _ => by simp)]
  exact MarkedHorizonIntegrand.integral_zero N hℱ (ℱ := ℱ) hT

/-- **Additivity over a finite sum of cell marks.** -/
theorem cellComp_finsetSum {ι : Type*} (S : Finset ι) {u : ι → Ω → E → ℝ}
    (hu : ∀ i, IsCellMark (ℱ s) P ν (u i)) {T : ℝ} (hT : 0 < T) :
    cellComp N ℱ hℱ s t (fun ω e => ∑ i ∈ S, u i ω e)
        (IsCellMark.finsetSum (ℱ.le s) fun i _ => hu i) T
      =ᵐ[P] fun ω => ∑ i ∈ S, cellComp N ℱ hℱ s t (u i) (hu i) T ω := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (fun ω e => ∑ i ∈ (∅ : Finset ι), u i ω e) = fun _ _ => (0 : ℝ) := by
      funext ω e
      simp
    rw [cellComp_congr N ℱ hℱ h0 _ IsCellMark.zero]
    filter_upwards [cellComp_zero N ℱ hℱ (s := s) (t := t) hT] with ω hω
    rw [hω, Finset.sum_empty, Pi.zero_apply]
  | insert a S ha ih =>
    have h1 : (fun ω e => ∑ i ∈ insert a S, u i ω e)
        = fun ω e => u a ω e + ∑ i ∈ S, u i ω e := by
      funext ω e
      rw [Finset.sum_insert ha]
    rw [cellComp_congr N ℱ hℱ h1 _
      ((hu a).add (ℱ.le s) (IsCellMark.finsetSum (ℱ.le s) fun i _ => hu i))]
    filter_upwards [cellComp_add N ℱ hℱ (hu a) (IsCellMark.finsetSum (ℱ.le s) fun i _ => hu i)
      hT, ih] with ω h1 h2
    rw [h1, h2, Finset.sum_insert ha]

/-- **The isometry of differences for frozen cell marks.**
`𝔼 |∫_0^T ∫ 1_{(s,t]} u dÑ − ∫_0^T ∫ 1_{(s,t]} u' dÑ|² ≤ T 𝔼 ∫_E (u − u')² dν`. -/
theorem lintegral_sq_cellComp_sub_le (hu : IsCellMark (ℱ s) P ν u)
    (hu' : IsCellMark (ℱ s) P ν u') {T : ℝ} (hT : 0 < T) :
    ∫⁻ ω, (‖cellComp N ℱ hℱ s t u hu T ω - cellComp N ℱ hℱ s t u' hu' T ω‖₊ : ℝ≥0∞) ^ 2 ∂P
      ≤ (∫⁻ ω, ∫⁻ e, (‖u ω e - u' ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P) * ENNReal.ofReal T := by
  rw [cellComp, cellComp, itoIsometry_diff_compensated]
  · simp_rw [frozenMark_sub]
    exact lintegral_frozenMark_sq_le s t _ T
  · exact hT

/-- **The compensated integral of an elementary frozen cell mark.** For a bounded
`ℱ_s`-measurable `c` and a measurable `B` with `ν(B) < ∞`,
`∫_0^t ∫ 1_{(s,t]} c 1_B dÑ = c Ñ((s, t] × B)` almost surely. -/
theorem cellComp_elem (hs : 0 ≤ s) (hst : s < t) {c : Ω → ℝ} (hc : StronglyMeasurable[ℱ s] c)
    {M : ℝ} (hcM : ∀ ω, |c ω| ≤ M) {B : Set E} (hB : MeasurableSet B) (hBν : ν B ≠ ⊤) :
    cellComp N ℱ hℱ s t (fun ω e => c ω * B.indicator (fun _ => (1 : ℝ)) e)
        (IsCellMark.elem hc hcM hB hBν) t
      =ᵐ[P] fun ω => c ω * N.compensated (Set.Ioc s t ×ˢ B) ω := by
  have hu := IsCellMark.elem (P := P) (ν := ν) hc hcM hB hBν
  have hel : ∀ ω r e, frozenMark s t (fun ω e => c ω * B.indicator (fun _ => (1 : ℝ)) e) ω r e
      = (Set.Ioc s t ×ˢ B).indicator (fun _ => c ω) (r, e) := fun ω r e =>
    congrFun (congrFun (congrFun (frozenMark_elem s t c B) ω) r) e
  have hpred : Probability.MarkedPredictable ℱ ν
      (frozenMark s t fun ω e => c ω * B.indicator (fun _ => (1 : ℝ)) e) := by
    rw [frozenMark_elem]
    exact Probability.markedPredictable_rectIndicator (ℱ := ℱ) hs hB hBν hc.measurable
  have hsupp : ∀ ω r e, e ∉ B →
      frozenMark s t (fun ω e => c ω * B.indicator (fun _ => (1 : ℝ)) e) ω r e = 0 := by
    intro ω r e he
    rw [hel]
    exact Set.indicator_of_notMem (fun h => he h.2) _
  have ht : 0 < t := hs.trans_lt hst
  have hpw := stochasticIntegral_ae_eq_pathwise N ℱ hℱ _
    (measurable_frozenMark s t (hu.measurable (ℱ.le s)))
    (markedProgressivelyMeasurable_frozenMark s t hu) (frozenMark_sq_int s t hu) hB hpred hBν
    hsupp ht
  have hcalc : ∀ (μ : Measure (ℝ × E)) (ω : Ω), ∫ q in Set.Ioc 0 t ×ˢ B,
      frozenMark s t (fun ω e => c ω * B.indicator (fun _ => (1 : ℝ)) e) ω q.1 q.2 ∂μ
      = μ.real (Set.Ioc s t ×ˢ B) * c ω := by
    intro μ ω
    have e1 : (fun q : ℝ × E =>
        frozenMark s t (fun ω e => c ω * B.indicator (fun _ => (1 : ℝ)) e) ω q.1 q.2)
        = (Set.Ioc s t ×ˢ B).indicator (fun _ => c ω) := by
      funext q
      exact hel ω q.1 q.2
    rw [e1, setIntegral_indicator (measurableSet_Ioc.prod hB),
      Set.inter_eq_right.mpr (Set.prod_mono (Set.Ioc_subset_Ioc_left hs) le_rfl),
      setIntegral_const, smul_eq_mul]
  filter_upwards [hpw] with ω hω
  rw [cellComp, hω, hcalc, hcalc, PoissonRandomMeasure.compensated, measureReal_def,
    measureReal_def]
  ring

end Integral

end APosteriori
