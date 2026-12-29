/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.WellPosedness.Stability.LinearCongr
import LevyStochCalc.BSDEJ.FrozenCell
import LevyStochCalc.BSDEJ.IntegralLocality
import MVFBSDEJ.WellPosedness.Stability.ForwardSupAt

/-!
# Increments of linear forward equations with constant noise coefficients

If the diffusion vector `c` and the jump coefficient `a` of a linear forward equation are constant,
its solution moves over a window `(p, q]` by the integral of the drift, the increments of the
Brownian motions weighted by `c`, and the compensated integral of `1_{(p, q]} a`.

## Main statements

* `LinearFSDEJ.ae_eq_add_window` — the increment over a window.
* `LinearFSDEJ.exists_window_representation` — the terminal value at `q` minus the integral of the
  drift over `[p, q]`, as a datum known at `p` plus a joint stochastic integral on `[0, q]`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MVFBSDEJ.WellPosedness.Stability

open LevyStochCalc.BSDEJ.Solves LevyStochCalc MVFBSDEJ.WellPosedness.BrownianPoisson
open LevyStochCalc.Probability MVFBSDEJ.WellPosedness.Existence
open LevyStochCalc.Poisson.Compensated

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {T p q : ℝ} {ξ₀ : Ω → ℝ} {b : Ω → ℝ → ℝ} {X : ℝ → Ω → ℝ} {σ : ℝ → Ω → (Fin d → ℝ)}
  {γ : ℝ → Ω → E → ℝ} {c : Fin d → ℝ} {a : E → ℝ}

/-- The compensated integral of the mark function `a` up to `q` is its value at `p` plus the
integral of `1_{(p, q]} a`. -/
theorem stochasticIntegral_const_eq_add_window (N : Poisson.PoissonRandomMeasure P ν)
    (hℱ : Poisson.IsPoissonFiltration N ℱ) (ham : Measurable a) (ha : MemLp a 2 ν) (hp : 0 ≤ p)
    (hpq : p < q) (hq : q ≤ T) {φ : Ω → ℝ → E → ℝ}
    (hφ : ∀ ω s e, s ∈ Set.Icc 0 T → φ ω s e = a e)
    (hm : Measurable fun x : Ω × ℝ × E => φ x.1 x.2.1 x.2.2)
    (hpr : MarkedProgressivelyMeasurable ℱ φ)
    (hsq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (J : MarkedHorizonIntegrand P ν ℱ q)
    (hJ : ∀ ω s e, J.toFun ω s e = (Set.Ioc p q).indicator (fun _ => a e) s) :
    stochasticIntegral N ℱ hℱ φ hm hpr hsq q
      =ᵐ[P] fun ω => stochasticIntegral N ℱ hℱ φ hm hpr hsq p ω + J.integral N hℱ ω := by
  have hq0 : 0 < q := hp.trans_lt hpq
  rcases hp.eq_or_lt with rfl | hp0
  · filter_upwards [stochasticIntegral_ae_zero_of_nonpos N hℱ hm hpr hsq le_rfl,
      stochasticIntegral_congr_ae N hℱ φ J.toFun hm J.measurable_uncurry hpr J.progressive hsq
        J.sq_int_global hq0 (by
          filter_upwards [ae_mem_Ioc_markedEnergyMeasure (P := P) (ν := ν) hq0.le] with x hx
          rw [hJ, Set.indicator_of_mem hx, hφ _ _ _ ⟨hx.1.le, hx.2.trans hq⟩])] with ω h1 h2
    rw [h1, h2, Pi.zero_apply, zero_add]
    rfl
  obtain ⟨J', hJ'⟩ := BSDEJ.HilbertCell.exists_windowKernel (T := q) (n := 1) (p := 0) (q := p) P ℱ
    le_rfl hpq.le (a := fun e => WithLp.toLp 2 fun _ => a e)
    ((MeasurableEquiv.toLp 2 _).measurable.comp (measurable_pi_lambda _ fun _ => ham))
    (MemLp.of_eval_piLp fun _ => ha)
  have h0 : ∀ ω s e, (J' 0).toFun ω s e = (Set.Ioc 0 p).indicator (fun _ => a e) s := hJ' 0
  filter_upwards [(J' 0).integral_add N hℱ hq0 J,
    stochasticIntegral_congr_ae N hℱ φ ((J' 0).add J).toFun hm ((J' 0).add J).measurable_uncurry hpr
      ((J' 0).add J).progressive hsq ((J' 0).add J).sq_int_global hq0 (by
        filter_upwards [ae_mem_Ioc_markedEnergyMeasure (P := P) (ν := ν) hq0.le] with x hx
        change _ = (J' 0).toFun x.1 x.2.1 x.2.2 + J.toFun x.1 x.2.1 x.2.2
        rw [hφ _ _ _ ⟨hx.1.le, hx.2.trans hq⟩, h0, hJ]
        by_cases h : x.2.1 ≤ p
        · rw [Set.indicator_of_mem (show x.2.1 ∈ Set.Ioc 0 p from ⟨hx.1, h⟩),
            Set.indicator_of_notMem fun h' => not_lt.2 h h'.1, add_zero]
        · rw [Set.indicator_of_notMem fun h' => h h'.2,
            Set.indicator_of_mem (show x.2.1 ∈ Set.Ioc p q from ⟨not_le.1 h, hx.2⟩), zero_add]),
    stochasticIntegral_ae_eq_of_vanishing_gt N hℱ (J' 0).measurable_uncurry (J' 0).progressive
      (J' 0).sq_int_global hp0 hpq.le fun ω s e hs => by
        rw [h0, Set.indicator_of_notMem fun h => absurd h.2 (not_le.2 hs)],
    stochasticIntegral_congr_ae N hℱ φ (J' 0).toFun hm (J' 0).measurable_uncurry hpr
      (J' 0).progressive hsq (J' 0).sq_int_global hp0 (by
        filter_upwards [ae_mem_Ioc_markedEnergyMeasure (P := P) (ν := ν) hp0.le] with x hx
        rw [h0, Set.indicator_of_mem hx, hφ _ _ _ ⟨hx.1.le, hx.2.trans (hpq.le.trans hq)⟩])]
    with ω h1 h2 h3 h4
  rw [h2, h4, ← h3]
  exact h1

/-- The Itô integral of the constant `c` up to `t` is `c (W_t - W_0)`. -/
theorem stochasticIntegralBrownian_const (W : Brownian.BrownianMotion P)
    (hℱ : Brownian.IsBrownianFiltration W ℱ) {c t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    {H : Ω → ℝ → ℝ} (hH : ∀ ω s, s ∈ Set.Icc 0 T → H ω s = c)
    (hm : Measurable (Function.uncurry H)) (hpr : ProgressivelyMeasurable ℱ H)
    (hsq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) :
    Brownian.Ito.stochasticIntegralBrownian W ℱ hℱ H hm hpr hsq t
      =ᵐ[P] fun ω => c * (W.W t ω - W.W 0 ω) := by
  rcases ht.eq_or_lt with rfl | ht0
  · filter_upwards [Brownian.Ito.stochasticIntegralBrownian_ae_zero_of_nonpos W ℱ hℱ H hm hpr hsq
      le_rfl] with ω h1
    rw [h1, sub_self, mul_zero, Pi.zero_apply]
  set G : Brownian.Ito.HorizonIntegrand P ℱ t :=
    (Brownian.Ito.HorizonIntegrand.window P ℱ le_rfl le_rfl).smul c
  have hG : ∀ ω s, G.toFun ω s = c * (Set.Ioc 0 t).indicator (fun _ => 1) s := fun _ _ => rfl
  filter_upwards [Brownian.Ito.HorizonIntegrand.integral_smul W hℱ ht0 c
      (Brownian.Ito.HorizonIntegrand.window P ℱ le_rfl le_rfl),
    Brownian.Ito.HorizonIntegrand.integral_window (T := t) W hℱ le_rfl ht0 le_rfl,
    Brownian.Ito.stochasticIntegralBrownian_congr_ae W ℱ hℱ hm hpr hsq G.measurable_uncurry
      G.progressive G.sq_int_global ht0 (Eventually.of_forall fun ω => by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (Measure.ae_ne volume 0)] with s hs h0
        rw [hG, Set.indicator_of_mem (show s ∈ Set.Ioc 0 t from
          ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), hs.2⟩), mul_one, hH ω s ⟨hs.1, hs.2.trans htT⟩])]
    with ω h1 h2 h3
  rw [h3, ← h2]
  exact h1

namespace LinearFSDEJ

/-- The integral of the drift over `[0, q]` splits at `p`. -/
theorem ae_setIntegral_drift_eq_add (h : LinearFSDEJ D ℱ hℱW hℱN T ξ₀ b X σ γ) (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ T) :
    ∀ᵐ ω ∂P, ∫ s in Set.Icc (0 : ℝ) q, b ω s
      = (∫ s in Set.Icc (0 : ℝ) p, b ω s) + ∫ s in Set.Icc p q, b ω s := by
  filter_upwards [BSDEJ.Solves.ae_mem_integrablePaths h.b_meas h.b_sq] with ω h6
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← Set.Ioc_union_Ioc_eq_Ioc hp hpq]
  refine setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc ?_ ?_
  · exact h6.mono_set fun s hs => ⟨hs.1.le, hs.2.trans (hpq.trans hq)⟩
  · exact h6.mono_set fun s hs => ⟨hp.trans hs.1.le, hs.2.trans hq⟩

/-- **The value at `q` corrected by the integral of the drift over `[p, q]`** is a datum known at
`p` plus a joint stochastic integral of the noise coefficients on `[0, q]`. -/
theorem exists_window_representation (h : LinearFSDEJ D ℱ hℱW hℱN T ξ₀ b X σ γ) (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ T) :
    ∃ (G : ∀ _ : Fin d, Brownian.Ito.HorizonIntegrand P ℱ q) (K : MarkedHorizonIntegrand P ν ℱ q)
      (Y₀ : Ω → ℝ),
      (∀ j ω, ∀ s ∈ Set.Icc 0 q, (G j).toFun ω s = σ s ω j)
      ∧ (∀ ω, ∀ s ∈ Set.Icc 0 q, ∀ e, K.toFun ω s e = γ s ω e)
      ∧ AEStronglyMeasurable[ℱ p] Y₀ P ∧ MemLp Y₀ 2 P
      ∧ (fun ω => X q ω - ∫ s in Set.Icc p q, b ω s) =ᵐ[P] fun ω =>
          Y₀ ω + Driver.LevyDriver.jointIntegral hℱW hℱN G K ω := by
  have hq0 := hp.trans hpq
  obtain ⟨G, K, hG, hK, hrep⟩ := (h.truncate hq).exists_jointIntegral hq0
  refine ⟨G, K, fun ω => X 0 ω + ∫ s in Set.Icc (0 : ℝ) p, b ω s,
    fun j ω s hs => by rw [hG]; exact Set.indicator_of_mem hs _,
    fun ω s hs e => by rw [hK]; exact Set.indicator_of_mem hs _, ?_, ?_, ?_⟩
  · refine StronglyMeasurable.aestronglyMeasurable (StronglyMeasurable.add ?_ ?_)
    · exact ((h.X_adapted 0).mono (ℱ.mono hp) le_rfl).stronglyMeasurable
    · exact h.b_prog.stronglyMeasurable_setIntegral measurableSet_Icc Set.Icc_subset_Iic_self _
  · refine (h.memLp ⟨le_rfl, hq0.trans hq⟩).add ?_
    exact Ito.SecondMoment.memLp_two_setIntegral h.b_meas hp ((lintegral_mono fun ω =>
      lintegral_mono_set (Set.Icc_subset_Icc_right (hpq.trans hq))).trans_lt h.b_sq.lt_top)
  · filter_upwards [hrep, h.initial_ae_eq (hq0.trans hq), h.ae_setIntegral_drift_eq_add hp hpq hq]
      with ω h1 h2 h3
    have h4 : ∫ s in Set.Icc (0 : ℝ) q, (Set.Icc (0 : ℝ) q).indicator (fun _ => b ω s) s
        = ∫ s in Set.Icc (0 : ℝ) q, b ω s :=
      setIntegral_congr_fun measurableSet_Icc fun s hs => Set.indicator_of_mem hs _
    rw [h1, h2, h4, h3]
    ring

/-- **The increment over a window of a solution with constant noise coefficients.** -/
theorem ae_eq_add_window (h : LinearFSDEJ D ℱ hℱW hℱN T ξ₀ b X σ γ)
    (hσ : ∀ s ∈ Set.Icc 0 T, ∀ ω j, σ s ω j = c j) (hγ : ∀ s ∈ Set.Icc 0 T, ∀ ω e, γ s ω e = a e)
    (ham : Measurable a) (ha : MemLp a 2 ν) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ T)
    (J : MarkedHorizonIntegrand P ν ℱ q)
    (hJ : ∀ ω s e, J.toFun ω s e = (Set.Ioc p q).indicator (fun _ => a e) s) :
    ∀ᵐ ω ∂P, X q ω = X p ω + (∫ s in Set.Icc p q, b ω s)
      + ∑ j, ((D.W.W j).W q ω - (D.W.W j).W p ω) * c j + J.integral D.N hℱN ω := by
  have hq0 : 0 ≤ q := hp.trans hpq.le
  have hW := fun (t : ℝ) (ht : t ∈ Set.Icc 0 T) => ae_all_iff.2 fun j =>
    stochasticIntegralBrownian_const (D.W.W j) (hℱW j) (c := c j) ht.1 ht.2
      (H := fun ω s => σ s ω j) (fun ω s hs => hσ s hs ω j) (h.σ_meas j) (h.σ_prog j)
      (sq_int_global_of_vanishing h.σ_vanish h.σ_sq j)
  filter_upwards [h.eqn q ⟨hq0, hq⟩, h.eqn p ⟨hp, hpq.le.trans hq⟩, hW q ⟨hq0, hq⟩,
    hW p ⟨hp, hpq.le.trans hq⟩, stochasticIntegral_const_eq_add_window D.N hℱN ham ha hp hpq hq
      (φ := fun ω s e => γ s ω e) (fun ω s e hs => hγ s hs ω e) h.γ_meas h.γ_prog
      (marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq) J hJ,
    h.ae_setIntegral_drift_eq_add hp hpq.le hq] with ω h1 h2 h3 h4 h5 e1
  have e2 : ∀ t, (∀ j, Brownian.Ito.stochasticIntegralBrownian (D.W.W j) ℱ (hℱW j)
        (fun ω s => σ s ω j) (h.σ_meas j) (h.σ_prog j)
        (sq_int_global_of_vanishing h.σ_vanish h.σ_sq j) t ω
          = c j * ((D.W.W j).W t ω - (D.W.W j).W 0 ω)) →
      Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW σ h.σ_meas h.σ_prog
        (sq_int_global_of_vanishing h.σ_vanish h.σ_sq) t ω
          = ∑ j, c j * ((D.W.W j).W t ω - (D.W.W j).W 0 ω) := fun t ht =>
    Finset.sum_congr rfl fun j _ => ht j
  rw [h1, h2, e2 q h3, e2 p h4, h5, e1]
  have e3 : ∑ j, ((D.W.W j).W q ω - (D.W.W j).W p ω) * c j
      = ∑ j, c j * ((D.W.W j).W q ω - (D.W.W j).W 0 ω)
        - ∑ j, c j * ((D.W.W j).W p ω - (D.W.W j).W 0 ω) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e3]
  ring

end LinearFSDEJ

end MVFBSDEJ.WellPosedness.Stability
