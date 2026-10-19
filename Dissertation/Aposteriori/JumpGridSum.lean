/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.JumpCell
import Dissertation.Aposteriori.LegIncrements

/-!
# The compensated integral of a mark field constant on the cells of a grid

The compensated integral is additive over finite sums of admissible integrands. The integral of
a mark field frozen over a cell `(s, t]` is constant after `t`: its increment across `[t, r]` has
second moment at most the energy of the integrand on `[t, r]`, which vanishes. So for grid nodes
`0 ≤ t₀ < t₁ < ⋯` and cell marks `uᵢ` for `ℱ_{tᵢ}`, the compensated integral up to the node
`tₙ` of the integrand `∑_{i < n} 1_{(tᵢ,tᵢ₊₁]}(r) uᵢ(e)`, constant in time on each cell, is the sum
of the cell increments `∫_{tᵢ}^{tᵢ₊₁} ∫ uᵢ dÑ`.

## Main definitions

* `gridMark` — the integrand `∑_{i < n} 1_{(tᵢ,tᵢ₊₁]}(r) uᵢ(e)`.

## Main statements

* `exists_stochasticIntegral_finsetSum` — additivity over a finite sum of integrands.
* `cellComp_of_le` — the integral of a frozen cell mark is constant after the cell.
* `stochasticIntegral_gridMark_node` — the integral up to a node is the sum of the cell
  increments.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Dissertation.Aposteriori

open LevyStochCalc LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [mE : MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  (N : PoissonRandomMeasure P ν) (ℱ : MeasureTheory.Filtration ℝ mΩ)
  (hℱ : IsPoissonFiltration N ℱ)

/-- **Additivity of the compensated integral over a finite sum of integrands.** -/
theorem exists_stochasticIntegral_finsetSum {ι : Type*} (φ : ι → Ω → ℝ → E → ℝ)
    (hm : ∀ i, Measurable fun p : Ω × ℝ × E => φ i p.1 p.2.1 p.2.2)
    (hp : ∀ i, Probability.MarkedProgressivelyMeasurable ℱ (φ i))
    (hq : ∀ i, ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ i ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (J : Finset ι) {T : ℝ} (hT : 0 < T) :
    ∃ (hms : Measurable fun p : Ω × ℝ × E => ∑ i ∈ J, φ i p.1 p.2.1 p.2.2)
      (hps : Probability.MarkedProgressivelyMeasurable ℱ fun ω r e => ∑ i ∈ J, φ i ω r e)
      (hqs : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
        (‖∑ i ∈ J, φ i ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤),
      stochasticIntegral N ℱ hℱ (fun ω r e => ∑ i ∈ J, φ i ω r e) hms hps hqs T
        =ᵐ[P] fun ω => ∑ i ∈ J, stochasticIntegral N ℱ hℱ (φ i) (hm i) (hp i) (hq i) T ω := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have h0 : (fun (ω : Ω) (r : ℝ) (e : E) => ∑ i ∈ (∅ : Finset ι), φ i ω r e)
        = fun _ _ _ => 0 := by
      funext ω r e
      simp
    refine ⟨by simp, by simpa using markedProgressivelyMeasurable_zero ℱ, fun T _ => by simp, ?_⟩
    rw [stochasticIntegral_congr_fun' N ℱ hℱ h0 _ _ _ measurable_const
      (markedProgressivelyMeasurable_zero ℱ) (fun T _ => by simp)]
    filter_upwards [MarkedHorizonIntegrand.integral_zero N hℱ (ℱ := ℱ) hT] with ω hω
    rw [Finset.sum_empty]
    exact hω
  | insert a J ha ih =>
    obtain ⟨hms, hps, hqs, h⟩ := ih
    have hfun : (fun ω r e => ∑ i ∈ insert a J, φ i ω r e)
        = fun ω r e => φ a ω r e + ∑ i ∈ J, φ i ω r e := by
      funext ω r e
      rw [Finset.sum_insert ha]
    have hma : Measurable fun p : Ω × ℝ × E => φ a p.1 p.2.1 p.2.2 + ∑ i ∈ J, φ i p.1 p.2.1 p.2.2 :=
      (hm a).add hms
    have hpa := markedProgressivelyMeasurable_add (hp a) hps
    have hqa : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
        (‖φ a ω r e + ∑ i ∈ J, φ i ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤ := fun T hT' =>
      (markedEnergy_add_ne_top (P := P) (ν := ν) (hm a) hms (hq a T hT').ne
        (hqs T hT').ne).lt_top
    refine ⟨by simp_rw [Finset.sum_insert ha]; exact hma,
      by simp_rw [Finset.sum_insert ha]; exact hpa, ?_, ?_⟩
    · intro T hT'
      simp_rw [Finset.sum_insert ha]
      exact hqa T hT'
    · rw [stochasticIntegral_congr_fun' N ℱ hℱ hfun _ _ _ hma hpa hqa]
      filter_upwards [stochasticIntegral_add N ℱ hℱ (hm a) hms (hp a) hps (hq a) hqs hma hpa hqa
        hT, h] with ω h1 h2
      rw [h1, h2, Finset.sum_insert ha]

variable {s t : ℝ} {u : Ω → E → ℝ}

/-- **The integral of a frozen cell mark is constant after the cell.** For `r ≥ t`,
`∫_0^r ∫ 1_{(s,t]} u dÑ = ∫_0^t ∫ 1_{(s,t]} u dÑ` almost surely. -/
theorem cellComp_of_le (hs : 0 ≤ s) (hst : s < t) (hu : IsCellMark (ℱ s) P ν u) {r : ℝ}
    (htr : t ≤ r) : cellComp N ℱ hℱ s t u hu r =ᵐ[P] cellComp N ℱ hℱ s t u hu t := by
  have ht : 0 ≤ t := hs.trans hst.le
  have hle := lintegral_compensated_sub_sq_le N ℱ hℱ (frozenMark s t u)
    (measurable_frozenMark s t (hu.measurable (ℱ.le s)))
    (markedProgressivelyMeasurable_frozenMark s t hu) (frozenMark_sq_int s t hu) ht htr
  have hin : ∀ ω, ∫⁻ x in Set.Icc t r, ∫⁻ e, ‖frozenMark s t u ω x e‖ₑ ^ 2 ∂ν = 0 := by
    intro ω
    rw [← setLIntegral_congr Ioc_ae_eq_Icc, setLIntegral_congr_fun measurableSet_Ioc
      (g := fun _ => (0 : ℝ≥0∞)) (fun x hx => by
        have h0 : ∀ e, frozenMark s t u ω x e = 0 := fun e =>
          Set.indicator_of_notMem (fun h : x ∈ Set.Ioc s t => absurd h.2 (not_le.mpr hx.1)) _
        simp [h0])]
    simp
  simp_rw [hin, lintegral_zero, nonpos_iff_eq_zero] at hle
  have hL1 := stochasticIntegral_memLp N ℱ hℱ (frozenMark s t u)
    (measurable_frozenMark s t (hu.measurable (ℱ.le s)))
    (markedProgressivelyMeasurable_frozenMark s t hu) (frozenMark_sq_int s t hu)
  have hae : AEMeasurable (fun ω => ‖cellComp N ℱ hℱ s t u hu r ω
      - cellComp N ℱ hℱ s t u hu t ω‖ₑ ^ 2) P :=
    (((hL1 r).sub (hL1 t)).aestronglyMeasurable.enorm).pow_const 2
  filter_upwards [(lintegral_eq_zero_iff' hae).mp hle] with ω hω
  have h2 : ‖cellComp N ℱ hℱ s t u hu r ω - cellComp N ℱ hℱ s t u hu t ω‖ₑ = 0 :=
    (pow_eq_zero_iff (n := 2) (by norm_num)).mp hω
  rw [enorm_eq_zero, sub_eq_zero] at h2
  exact h2

/-- The integrand `(r, e) ↦ ∑_{i < n} 1_{(tᵢ,tᵢ₊₁]}(r) uᵢ(ω, e)`, constant in time on each cell of
the grid `(tᵢ)`. -/
noncomputable def gridMark (tt : ℕ → ℝ) (u : ℕ → Ω → E → ℝ) (n : ℕ) (ω : Ω) (r : ℝ) (e : E) :
    ℝ :=
  ∑ i ∈ Finset.range n, frozenMark (tt i) (tt (i + 1)) (u i) ω r e

/-- **Additivity over the cells of a grid.** For grid nodes `0 ≤ t₀ < t₁ < ⋯`, cell marks `uᵢ`
for `ℱ_{tᵢ}` and `n ≥ 1`, the compensated integral up to `tₙ` of the integrand
`∑_{i < n} 1_{(tᵢ,tᵢ₊₁]} uᵢ` is the sum over the cells of `∫_0^{tᵢ₊₁} ∫ 1_{(tᵢ,tᵢ₊₁]} uᵢ dÑ`,
the increment across the `i`-th cell. -/
theorem stochasticIntegral_gridMark_node {tt : ℕ → ℝ} (htt : StrictMono tt) (htt0 : 0 ≤ tt 0)
    {u : ℕ → Ω → E → ℝ} (hu : ∀ i, IsCellMark (ℱ (tt i)) P ν (u i)) {n : ℕ} (hn : 0 < n)
    (hm : Measurable fun p : Ω × ℝ × E => gridMark tt u n p.1 p.2.1 p.2.2)
    (hp : Probability.MarkedProgressivelyMeasurable ℱ (gridMark tt u n))
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖gridMark tt u n ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) :
    stochasticIntegral N ℱ hℱ (gridMark tt u n) hm hp hq (tt n)
      =ᵐ[P] fun ω => ∑ i ∈ Finset.range n,
        cellComp N ℱ hℱ (tt i) (tt (i + 1)) (u i) (hu i) (tt (i + 1)) ω := by
  have htti : ∀ i, 0 ≤ tt i := fun i => htt0.trans (htt.monotone (Nat.zero_le i))
  have hpos : 0 < tt n := htt0.trans_lt (htt hn)
  obtain ⟨hms, hps, hqs, h⟩ := exists_stochasticIntegral_finsetSum N ℱ hℱ
    (fun i => frozenMark (tt i) (tt (i + 1)) (u i))
    (fun i => measurable_frozenMark _ _ ((hu i).measurable (ℱ.le (tt i))))
    (fun i => markedProgressivelyMeasurable_frozenMark _ _ (hu i))
    (fun i => frozenMark_sq_int _ _ (hu i)) (Finset.range n) hpos
  have hcell : ∀ i, i < n → cellComp N ℱ hℱ (tt i) (tt (i + 1)) (u i) (hu i) (tt n)
      =ᵐ[P] cellComp N ℱ hℱ (tt i) (tt (i + 1)) (u i) (hu i) (tt (i + 1)) := fun i hi =>
    cellComp_of_le N ℱ hℱ (htti i) (htt (Nat.lt_succ_self i)) (hu i)
      (htt.monotone (Nat.succ_le_of_lt hi))
  have hcell' : ∀ᵐ ω ∂P, ∀ i, i < n → cellComp N ℱ hℱ (tt i) (tt (i + 1)) (u i) (hu i) (tt n) ω
      = cellComp N ℱ hℱ (tt i) (tt (i + 1)) (u i) (hu i) (tt (i + 1)) ω := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i < n
    · filter_upwards [hcell i hi] with ω hω _
      exact hω
    · exact ae_of_all _ fun ω h => absurd h hi
  filter_upwards [h, hcell'] with ω h1 h2
  change stochasticIntegral N ℱ hℱ (fun ω r e => ∑ i ∈ Finset.range n,
    frozenMark (tt i) (tt (i + 1)) (u i) ω r e) hms hps hqs (tt n) ω = _
  rw [h1]
  exact Finset.sum_congr rfl fun i hi => h2 i (Finset.mem_range.mp hi)

end Dissertation.Aposteriori
