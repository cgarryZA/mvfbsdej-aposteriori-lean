/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Driver.Shift.Integral
import LevyStochCalc.Brownian.ItoFiltrationChange
import MVFBSDEJ.WellPosedness.BrownianPoisson.Example
import MVFBSDEJ.WellPosedness.Existence.ZeroEnergy
import MVFBSDEJ.WellPosedness.Stability.ForwardEq

/-!
# Restarting and delaying the linear equations with jumps

Let `X` solve the linear forward equation with jumps on `[0, T]` for a driver `D` over a
filtration `ℱ`, and let `0 ≤ s`.

* Over a larger filtration for which the driver is still a Lévy driver, `X` solves the same
  equation.
* For `s ≤ T`, `r ↦ X_{s + r}` solves on `[0, T - s]` the equation of the integrands moved by `s`,
  from `X_s`, for the driver restarted at `s` over the filtration restarted at `s`.
* Conversely, a solution on `[0, T]` for the driver restarted at `s` gives one on `[0, s + T]` for
  `D`: hold the initial value on `[0, s]`, with zero integrands there.

The linear backward equation has the same three properties, through
`LinearBSDEJ.linearFSDEJ` and `LinearFSDEJ.linearBSDEJ`.

## Main statements

* `LinearFSDEJ.mono_filtration`, `LinearFSDEJ.restart`, `LinearFSDEJ.hold`.
* `LinearBSDEJ.mono_filtration`, `LinearBSDEJ.restart`, `LinearBSDEJ.hold`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MVFBSDEJ.WellPosedness.Stability

open LevyStochCalc.BSDEJ.Solves LevyStochCalc MVFBSDEJ.WellPosedness.BrownianPoisson
open LevyStochCalc.Probability MVFBSDEJ.WellPosedness.Existence

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {ℱ 𝒢 : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {T s : ℝ} {ξ₀ ξ : Ω → ℝ} {b φ : Ω → ℝ → ℝ} {X : ℝ → Ω → ℝ} {σ : ℝ → Ω → (Fin d → ℝ)}
  {γ : ℝ → Ω → E → ℝ}

/-- The Itô integral against a multidimensional Brownian motion is unchanged when the filtration
is enlarged to one for which each coordinate is still a Brownian motion. -/
theorem multidimStochasticIntegral_congr_filtration
    (W : Brownian.Multidim.MultidimBrownianMotion P d)
    (hℱ : ∀ j : Fin d, Brownian.IsBrownianFiltration (W.W j) ℱ)
    (h𝒢 : ∀ j : Fin d, Brownian.IsBrownianFiltration (W.W j) 𝒢) (hle : ∀ t, ℱ t ≤ 𝒢 t)
    (hm : ∀ j : Fin d, Measurable (Function.uncurry fun ω r => σ r ω j))
    (hp : ∀ j : Fin d, ProgressivelyMeasurable ℱ fun ω r => σ r ω j)
    (hp' : ∀ j : Fin d, ProgressivelyMeasurable 𝒢 fun ω r => σ r ω j)
    (hq : ∀ (j : Fin d) (T' : ℝ), 0 < T' →
      ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T', (‖σ r ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) (t : ℝ) :
    W.stochasticIntegral ℱ hℱ σ hm hp hq t =ᵐ[P] W.stochasticIntegral 𝒢 h𝒢 σ hm hp' hq t := by
  filter_upwards [ae_all_iff.2 fun j => Brownian.Ito.stochasticIntegralBrownian_congr_filtration
    (W.W j) ℱ 𝒢 (hℱ j) (h𝒢 j) hle (fun ω r => σ r ω j) (hm j) (hp j) (hp' j) (hq j) t] with ω hω
  exact Finset.sum_congr rfl fun j _ => hω j

namespace LinearFSDEJ

/-- **A solution of the linear forward equation solves it over a larger filtration** for which
the driver is still a Lévy driver. -/
theorem mono_filtration (h : LinearFSDEJ D ℱ hℱW hℱN T ξ₀ b X σ γ) (hle : ∀ t, ℱ t ≤ 𝒢 t)
    (h𝒢W : ∀ j : Fin d, Brownian.IsBrownianFiltration (D.W.W j) 𝒢)
    (h𝒢N : Poisson.IsPoissonFiltration D.N 𝒢) :
    LinearFSDEJ D 𝒢 h𝒢W h𝒢N T ξ₀ b X σ γ where
  σ_meas := h.σ_meas
  σ_prog j := (h.σ_prog j).mono hle
  σ_vanish := h.σ_vanish
  σ_sq := h.σ_sq
  γ_meas := h.γ_meas
  γ_prog := h.γ_prog.mono hle
  γ_vanish := h.γ_vanish
  γ_sq := h.γ_sq
  b_meas := h.b_meas
  b_prog := h.b_prog.mono hle
  b_vanish := h.b_vanish
  b_sq := h.b_sq
  ξ₀_sq := h.ξ₀_sq
  X_adapted t := (h.X_adapted t).mono (hle t) le_rfl
  X_rightCont := h.X_rightCont
  eqn t ht := by
    filter_upwards [h.eqn t ht, multidimStochasticIntegral_congr_filtration D.W hℱW h𝒢W hle
        h.σ_meas h.σ_prog (fun j => (h.σ_prog j).mono hle)
        (sq_int_global_of_vanishing h.σ_vanish h.σ_sq) t,
      Poisson.Compensated.stochasticIntegral_congr_filtration D.N ℱ 𝒢 hℱN h𝒢N hle
        (fun ω r e => γ r ω e) h.γ_meas h.γ_prog (h.γ_prog.mono hle)
        (marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq) t] with ω h1 h2 h3
    rw [h1, h2, h3]

/-- A solution of the linear forward equation is square integrable at each time of the
horizon. -/
theorem memLp (h : LinearFSDEJ D ℱ hℱW hℱN T ξ₀ b X σ γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    MemLp (X t) 2 P := by
  have hbt : Brownian.Ito.energy P t b < ⊤ :=
    (lintegral_mono fun ω => lintegral_mono_set (Set.Icc_subset_Icc_right ht.2)).trans_lt
      h.b_sq.lt_top
  have hA : MemLp (fun ω => ∫ r in Set.Icc (0 : ℝ) t, b ω r) 2 P :=
    Ito.SecondMoment.memLp_two_setIntegral h.b_meas ht.1 hbt
  have hB : MemLp (Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW σ
      h.σ_meas h.σ_prog (sq_int_global_of_vanishing h.σ_vanish h.σ_sq) t) 2 P :=
    memLp_finsetSum Finset.univ fun i _ =>
      Brownian.Ito.stochasticIntegralBrownian_memLp (D.W.W i) ℱ (hℱW i) (fun ω r => σ r ω i)
        (h.σ_meas i) (h.σ_prog i) (sq_int_global_of_vanishing h.σ_vanish h.σ_sq i) t
  have hN : MemLp (Poisson.Compensated.stochasticIntegral D.N ℱ hℱN
      (fun ω' r e => γ r ω' e) h.γ_meas h.γ_prog
      (marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq) t) 2 P :=
    Poisson.Compensated.stochasticIntegral_memLp D.N ℱ hℱN _ h.γ_meas h.γ_prog
      (marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq) t
  refine (((h.ξ₀_sq.add hA).add hB).add hN).ae_eq ?_
  filter_upwards [h.eqn t ht] with ω hω
  exact hω.symm

/-- **Restarting the linear forward equation at `s`.** If `X` solves the linear forward equation
on `[0, T]` and `0 ≤ s ≤ T`, then `r ↦ X_{s + r⁺}` solves it on `[0, T - s]` from `X_s`, with the
integrands moved by `s` and cut to the nonnegative times, for the driver restarted at `s` over the
filtration restarted at `s`. -/
theorem restart (h : LinearFSDEJ D ℱ hℱW hℱN T ξ₀ b X σ γ) (hs : 0 ≤ s) (hsT : s ≤ T)
    (h𝒢 : shiftFiltration ℱ s = 𝒢)
    (h𝒢W : ∀ j : Fin d, Brownian.IsBrownianFiltration ((D.shift s hs).W.W j) 𝒢)
    (h𝒢N : Poisson.IsPoissonFiltration (D.shift s hs).N 𝒢) :
    LinearFSDEJ (D.shift s hs) 𝒢 h𝒢W h𝒢N (T - s) (X s)
      (fun ω r => (Set.Ici (0 : ℝ)).indicator (fun r => b ω (s + r)) r)
      (fun r => X (s + max r 0))
      (fun r ω j => (Set.Ici (0 : ℝ)).indicator (fun r => σ (s + r) ω j) r)
      (fun r ω e => (Set.Ici (0 : ℝ)).indicator (fun r => γ (s + r) ω e) r) := by
  subst h𝒢
  have hTs : 0 < T - s + 1 := by linarith
  have hbq : ∀ T' : ℝ, 0 < T' →
      ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T', (‖b ω r‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := fun T' _ =>
    (Brownian.Ito.energy_le_of_vanishing (H := b) h.b_vanish T').trans_lt h.b_sq.lt_top
  have hσq := sq_int_global_of_vanishing h.σ_vanish h.σ_sq
  have hγq := marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq
  have hout : ∀ {r : ℝ}, r ∉ Set.Icc (0 : ℝ) (T - s) → r ∈ Set.Ici (0 : ℝ) →
      s + r ∉ Set.Icc (0 : ℝ) T := fun hr h0 h' => hr ⟨h0, by linarith [h'.2]⟩
  have hvσ : ∀ ω r, r ∉ Set.Icc (0 : ℝ) (T - s) →
      (fun j => (Set.Ici (0 : ℝ)).indicator (fun r => σ (s + r) ω j) r) = 0 := by
    intro ω r hr
    funext j
    by_cases h0 : r ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem h0, h.σ_vanish ω _ (hout hr h0)]
    · exact Set.indicator_of_notMem h0 _
  have hvγ : ∀ ω r e, r ∉ Set.Icc (0 : ℝ) (T - s) →
      (Set.Ici (0 : ℝ)).indicator (fun r => γ (s + r) ω e) r = 0 := by
    intro ω r e hr
    by_cases h0 : r ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem h0, h.γ_vanish ω _ e (hout hr h0)]
    · exact Set.indicator_of_notMem h0 _
  have hle : ∀ ω : Ω, Set.Icc (0 : ℝ) (T - s) ⊆ Set.Icc 0 (T - s + 1) := fun _ =>
    Set.Icc_subset_Icc_right (by linarith)
  have hσm' := fun j => Brownian.Ito.measurable_uncurry_restart (h.σ_meas j) s
  have hσp' := fun j => (h.σ_prog j).restart (s := s)
  have hσq' := fun j => Brownian.Ito.sq_int_global_restart hs (hσq j)
  have hγm' := Poisson.Compensated.measurable_marked_restart (φ := fun ω r e => γ r ω e)
    h.γ_meas s
  have hγp' := h.γ_prog.restart (s := s)
  have hγq' := Poisson.Compensated.sq_int_global_marked_restart (φ := fun ω r e => γ r ω e) hs hγq
  refine
    { σ_meas := hσm'
      σ_prog := hσp'
      σ_vanish := hvσ
      σ_sq := fun j => ((lintegral_mono fun ω => lintegral_mono_set (hle ω)).trans_lt
        (hσq' j _ hTs)).ne
      γ_meas := hγm'
      γ_prog := hγp'
      γ_vanish := hvγ
      γ_sq := ((lintegral_mono fun ω => lintegral_mono_set (hle ω)).trans_lt
        (hγq' _ hTs)).ne
      b_meas := Brownian.Ito.measurable_uncurry_restart h.b_meas s
      b_prog := h.b_prog.restart
      b_vanish := fun ω r hr => ?_
      b_sq := ((lintegral_mono fun ω => lintegral_mono_set (hle ω)).trans_lt
        (Brownian.Ito.sq_int_global_restart hs hbq _ hTs)).ne
      ξ₀_sq := h.memLp ⟨hs, hsT⟩
      X_adapted := fun t => h.X_adapted (s + max t 0)
      X_rightCont := fun ω t => ?_
      eqn := fun t ht => ?_ }
  · by_cases h0 : r ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem h0, h.b_vanish ω _ (hout hr h0)]
    · exact Set.indicator_of_notMem h0 _
  · rcases lt_or_ge t 0 with ht | ht
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with r hr
      rw [max_eq_right ht.le, max_eq_right hr.2.le]
    · rw [max_eq_left ht]
      refine (h.X_rightCont ω (s + t)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have hc : Continuous fun r : ℝ => s + max r 0 := by fun_prop
        have := (hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Set.Ioi t))
        rwa [max_eq_left ht] at this
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : t < r := hr
        rw [Set.mem_Ioi, max_eq_left (ht.trans hr'.le)]
        linarith
  · have hst : s + t ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    filter_upwards [h.eqn (s + t) hst, h.eqn s ⟨hs, hsT⟩,
      D.stochasticIntegral_shift_W hℱW hs rfl h𝒢W h.σ_meas h.σ_prog hσq hσm' hσp' hσq' ht.1
        (Z' := fun r ω j => (Set.Ici (0 : ℝ)).indicator (fun r => σ (s + r) ω j) r)
        (fun ω r hr => funext fun j => Set.indicator_of_mem (show r ∈ Set.Ici (0 : ℝ) from hr.1) _),
      D.stochasticIntegral_shift_N hℱN hs rfl h𝒢N (φ := fun ω r e => γ r ω e) h.γ_meas h.γ_prog
        hγq hγm' hγp' hγq' ht.1
        (ψ := fun ω r e => (Set.Ici (0 : ℝ)).indicator (fun r => γ (s + r) ω e) r)
        (fun ω r hr e => Set.indicator_of_mem (show r ∈ Set.Ici (0 : ℝ) from hr.1) _),
      Ito.Picard.ae_integrableOn_of_lintegral_sq h.b_meas hbq] with ω h1 h2 h3 h4 h5
    have hdr : ∫ r in Set.Icc (0 : ℝ) t, (Set.Ici (0 : ℝ)).indicator (fun r => b ω (s + r)) r
        = (∫ r in Set.Icc (0 : ℝ) (s + t), b ω r) - ∫ r in Set.Icc (0 : ℝ) s, b ω r := by
      rw [setIntegral_congr_fun measurableSet_Icc (g := fun r => b ω (s + r)) fun r hr =>
          Set.indicator_of_mem (show r ∈ Set.Ici (0 : ℝ) from hr.1) _,
        setIntegral_Icc_eq_intervalIntegral h.b_vanish,
        setIntegral_Icc_eq_intervalIntegral h.b_vanish, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_comp_add_left (fun r => b ω r) s, add_zero]
      have hI : ∀ {u : ℝ}, 0 ≤ u → IntervalIntegrable (b ω) volume 0 u := fun hu =>
        (intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 (h5 _)
      rw [eq_sub_iff_add_eq, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals (hI hs)
        ((hI hs).symm.trans (hI hst.1))
    rw [hdr, h3, h4, max_eq_left ht.1, h1, h2]
    ring

/-- **Delaying the linear forward equation by `s`.** If `X` solves the linear forward equation on
`[0, T]` for the driver restarted at `s ≥ 0`, over a filtration contained in the filtration `ℱ` of
`D` restarted at `s`, and `X_0` is measurable at every time of `ℱ`, then the process equal to
`X_0` up to `s` and to `X_{r - s}` after it solves on `[0, s + T]` the equation for `D` over `ℱ`
with the integrands moved to start at `s`. -/
theorem hold {𝒦 : Filtration ℝ ‹MeasurableSpace Ω›} {hs : 0 ≤ s}
    {h𝒦W : ∀ j : Fin d, Brownian.IsBrownianFiltration ((D.shift s hs).W.W j) 𝒦}
    {h𝒦N : Poisson.IsPoissonFiltration (D.shift s hs).N 𝒦}
    (h : LinearFSDEJ (D.shift s hs) 𝒦 h𝒦W h𝒦N T ξ₀ b X σ γ)
    (hle : ∀ t, 𝒦 t ≤ shiftFiltration ℱ s t) (h0 : ∀ t, Measurable[ℱ t] (X 0)) (hT : 0 ≤ T)
    (hℱW : ∀ j : Fin d, Brownian.IsBrownianFiltration (D.W.W j) ℱ)
    (hℱN : Poisson.IsPoissonFiltration D.N ℱ) :
    LinearFSDEJ D ℱ hℱW hℱN (s + T) ξ₀ (fun ω r => b ω (r - s)) (fun r => X (max (r - s) 0))
      (fun r => σ (r - s)) (fun r => γ (r - s)) := by
  replace h := h.mono_filtration hle (fun j => (hℱW j).shift hs) (hℱN.shift hs)
  have hneg : ∀ {r : ℝ}, r < 0 → r ∉ Set.Icc (0 : ℝ) T := fun hr h' => absurd h'.1 hr.not_ge
  have hσ0 : ∀ j ω r, r < 0 → σ r ω j = 0 := fun j ω r hr => by
    rw [h.σ_vanish ω r (hneg hr)]; rfl
  have hγ0 : ∀ ω r e, r < 0 → γ r ω e = 0 := fun ω r e hr => h.γ_vanish ω r e (hneg hr)
  have hb0 : ∀ ω r, r < 0 → b ω r = 0 := fun ω r hr => h.b_vanish ω r (hneg hr)
  have hσq := sq_int_global_of_vanishing h.σ_vanish h.σ_sq
  have hγq := marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq
  have hout : ∀ {r : ℝ}, r ∉ Set.Icc (0 : ℝ) (s + T) → r - s ∉ Set.Icc (0 : ℝ) T := fun hr h' =>
    hr ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have hσm' := fun j => Brownian.Ito.measurable_uncurry_unshift (h.σ_meas j) s
  have hσp' := fun j => (h.σ_prog j).unshift (hσ0 j)
  have hσq' := fun j => Brownian.Ito.sq_int_global_unshift hs (hσ0 j) (hσq j)
  have hγm' := Poisson.Compensated.measurable_marked_unshift (ψ := fun ω r e => γ r ω e)
    h.γ_meas s
  have hγp' := h.γ_prog.unshift hγ0
  have hγq' := Poisson.Compensated.sq_int_global_marked_unshift (ψ := fun ω r e => γ r ω e) hs hγ0
    hγq
  refine
    { σ_meas := hσm'
      σ_prog := hσp'
      σ_vanish := fun ω r hr => h.σ_vanish ω _ (hout hr)
      σ_sq := fun j => ?_
      γ_meas := hγm'
      γ_prog := hγp'
      γ_vanish := fun ω r e hr => h.γ_vanish ω _ e (hout hr)
      γ_sq := ?_
      b_meas := Brownian.Ito.measurable_uncurry_unshift h.b_meas s
      b_prog := h.b_prog.unshift hb0
      b_vanish := fun ω r hr => h.b_vanish ω _ (hout hr)
      b_sq := ?_
      ξ₀_sq := h.ξ₀_sq
      X_adapted := fun t => ?_
      X_rightCont := fun ω t => ?_
      eqn := fun t ht => ?_ }
  · exact ((Brownian.Ito.lintegral_sq_unshift hs T (hσ0 j)).trans_lt (h.σ_sq j).lt_top).ne
  · exact ((Poisson.Compensated.lintegral_sq_marked_unshift (ψ := fun ω r e => γ r ω e) hs T
      hγ0).trans_lt h.γ_sq.lt_top).ne
  · exact ((Brownian.Ito.lintegral_sq_unshift hs T hb0).trans_lt h.b_sq.lt_top).ne
  · change Measurable[ℱ t] (X (max (t - s) 0))
    rcases lt_or_ge t s with hts | hts
    · rw [max_eq_right (by linarith)]
      exact h0 t
    · rw [max_eq_left (by linarith)]
      have := h.X_adapted (t - s)
      rwa [shiftFiltration_of_nonneg ℱ s (sub_nonneg.2 hts), add_sub_cancel] at this
  · rcases lt_or_ge t s with hts | hts
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hts] with r hr
      rw [max_eq_right (by linarith), max_eq_right (by linarith [hr.2])]
    · rw [max_eq_left (sub_nonneg.2 hts)]
      refine (h.X_rightCont ω (t - s)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have hc : Continuous fun r : ℝ => max (r - s) 0 := by fun_prop
        have := (hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Set.Ioi t))
        rwa [max_eq_left (sub_nonneg.2 hts)] at this
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : t < r := hr
        rw [Set.mem_Ioi, max_eq_left (by linarith)]
        linarith
  · rcases le_or_gt t s with hts | hts
    · -- up to `s` the integrands vanish almost everywhere
      have hae : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), r - s < 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (Measure.ae_ne volume t)] with r hr hrt
        have : r < t := lt_of_le_of_ne hr.2 hrt
        linarith
      have hW := multidimStochasticIntegral_congr_of_energy (T := t) D.W hℱW hσm' hσp' hσq'
        (Z₂ := fun _ _ => 0) (fun _ => measurable_const) (fun _ => progressivelyMeasurable_zero _)
        (fun _ _ _ => by simp) (fun j => by
          simp only [Brownian.Ito.energy]
          refine (lintegral_congr fun ω => ?_).trans lintegral_zero
          refine (lintegral_congr_ae ?_).trans lintegral_zero
          filter_upwards [hae] with r hr
          simp [h.σ_vanish ω _ (hneg hr)]) le_rfl
      have hN := compensatedIntegral_congr_of_markedEnergy (T := t) D.N hℱN hγm' hγp' hγq'
        (φ₂ := fun _ _ _ => 0) measurable_const (markedProgressivelyMeasurable_zero _)
        (fun _ _ => by simp) (by
          simp only [Poisson.Compensated.markedEnergy]
          refine (lintegral_congr fun ω => ?_).trans lintegral_zero
          refine (lintegral_congr_ae ?_).trans lintegral_zero
          filter_upwards [hae] with r hr
          simp [hγ0 ω _ _ hr]) le_rfl
      have hN0 : Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun _ _ _ => (0 : ℝ))
          measurable_const (markedProgressivelyMeasurable_zero _) (fun _ _ => by simp) t
          =ᵐ[P] 0 :=
        Poisson.Compensated.stochasticIntegral_ae_zero_of_vanishing D.N hℱN
          _ _ _ _ ht.1 fun _ _ _ _ => rfl
      filter_upwards [h.initial_ae_eq hT, hW, multidimStochasticIntegral_zero_ae D.W ℱ hℱW
        (fun _ => measurable_const) (fun _ => progressivelyMeasurable_zero _)
        (fun _ _ _ => by simp) t, hN, hN0] with ω h1 h2 h3 h4 h5
      have hd : ∫ r in Set.Icc (0 : ℝ) t, b ω (r - s) = 0 := by
        refine (integral_congr_ae ?_).trans (integral_zero _ _)
        filter_upwards [hae] with r hr using hb0 ω _ hr
      rw [h2, h3, h4, h5, hd, max_eq_right (sub_nonpos.2 hts), h1]
      simp
    · have hu : 0 < t - s := sub_pos.2 hts
      have htu : t - s ∈ Set.Icc (0 : ℝ) T := ⟨hu.le, by linarith [ht.2]⟩
      have hW : ∀ j, _ := fun j => Brownian.Ito.stochasticIntegralBrownian_unshift (D.W.W j)
        (hℱW j) hs (h.σ_meas j) (h.σ_prog j) (hσq j) (hσ0 j) (hσm' j) (hσp' j) (hσq' j) hu
      have hN := Poisson.Compensated.stochasticIntegral_unshift D.N hℱN hs h.γ_meas h.γ_prog hγq
        hγ0 hγm' hγp' hγq' hu
      filter_upwards [h.eqn (t - s) htu, ae_all_iff.2 hW, hN] with ω h1 h2 h3
      have hd : ∫ r in Set.Icc (0 : ℝ) t, b ω (r - s) = ∫ r in Set.Icc (0 : ℝ) (t - s), b ω r := by
        rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
          ← integral_sub_right_eq_self ((Set.Icc (0 : ℝ) (t - s)).indicator (b ω)) s]
        congr 1
        funext r
        by_cases hr : r ∈ Set.Icc (0 : ℝ) t
        · rw [Set.indicator_of_mem hr]
          by_cases hr' : r - s ∈ Set.Icc (0 : ℝ) (t - s)
          · rw [Set.indicator_of_mem hr']
          · rw [Set.indicator_of_notMem hr']
            exact hb0 ω _ (not_le.1 fun h' => hr' ⟨h', by linarith [hr.2]⟩)
        · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem fun h' =>
            hr ⟨by linarith [h'.1], by linarith [h'.2]⟩]
      rw [show s + (t - s) = t by ring] at h2 h3
      rw [max_eq_left hu.le, h1, hd, h3]
      congr 2
      exact Finset.sum_congr rfl fun j _ => (h2 j).symm

end LinearFSDEJ

/-! ### The linear backward equation -/

open MVFBSDEJ.WellPosedness.BrownianPoisson

variable {Y : ℝ → Ω → ℝ} {Z : ℝ → Ω → (Fin d → ℝ)} {U : ℝ → Ω → E → ℝ}

/-- The linear backward equation only depends on the almost sure class of its terminal value and
on the values of its drift. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.congr_terminal {ξ' : Ω → ℝ}
    {φ' : Ω → ℝ → ℝ} (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) (hξ : ξ =ᵐ[P] ξ') (hφ : φ = φ') :
    LinearBSDEJ D ℱ hℱW hℱN T ξ' φ' Y Z U := by
  subst hφ
  exact { h with
    ξ_sq := h.ξ_sq.ae_eq hξ
    eqn := fun t ht => by
      filter_upwards [h.eqn t ht, hξ] with ω h1 h2
      rw [h1, h2] }

/-- The backward solution attains its terminal value almost surely. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.terminal_ae_eq
    (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) (hT : 0 ≤ T) : Y T =ᵐ[P] ξ := by
  filter_upwards [h.eqn T ⟨hT, le_rfl⟩] with ω hω
  rw [hω]
  simp

/-- **A solution of the linear backward equation solves it over a larger filtration** for which
the driver is still a Lévy driver. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.mono_filtration
    (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) (hT : 0 ≤ T) (hle : ∀ t, ℱ t ≤ 𝒢 t)
    (h𝒢W : ∀ j : Fin d, Brownian.IsBrownianFiltration (D.W.W j) 𝒢)
    (h𝒢N : Poisson.IsPoissonFiltration D.N 𝒢) :
    LinearBSDEJ D 𝒢 h𝒢W h𝒢N T ξ φ Y Z U :=
  (((h.linearFSDEJ (ae_eq_refl _) hT).mono_filtration hle h𝒢W h𝒢N).linearBSDEJ hT).congr_terminal
    (h.terminal_ae_eq hT) (by simp)

/-- **Restarting the linear backward equation at `s`.** If `(Y, Z, U)` solves the linear backward
equation on `[0, T]` and `0 ≤ s ≤ T`, then `r ↦ Y_{s + r⁺}` solves it on `[0, T - s]` with the same
terminal value, with the integrands moved by `s` and cut to the nonnegative times, for the driver
restarted at `s` over the filtration restarted at `s`. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.restart
    (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) (hs : 0 ≤ s) (hsT : s ≤ T)
    (h𝒢 : shiftFiltration ℱ s = 𝒢)
    (h𝒢W : ∀ j : Fin d, Brownian.IsBrownianFiltration ((D.shift s hs).W.W j) 𝒢)
    (h𝒢N : Poisson.IsPoissonFiltration (D.shift s hs).N 𝒢) :
    LinearBSDEJ (D.shift s hs) 𝒢 h𝒢W h𝒢N (T - s) ξ
      (fun ω r => (Set.Ici (0 : ℝ)).indicator (fun r => φ ω (s + r)) r)
      (fun r => Y (s + max r 0))
      (fun r ω j => (Set.Ici (0 : ℝ)).indicator (fun r => Z (s + r) ω j) r)
      (fun r ω e => (Set.Ici (0 : ℝ)).indicator (fun r => U (s + r) ω e) r) := by
  refine (((h.linearFSDEJ (ae_eq_refl _) (hs.trans hsT)).restart hs hsT h𝒢 h𝒢W
    h𝒢N).linearBSDEJ (sub_nonneg.2 hsT)).congr_terminal ?_ ?_
  · rw [max_eq_left (sub_nonneg.2 hsT), add_sub_cancel]
    exact h.terminal_ae_eq (hs.trans hsT)
  · funext ω r
    by_cases hr : r ∈ Set.Ici (0 : ℝ)
    · simp only [Set.indicator_of_mem hr, neg_neg]
    · simp only [Set.indicator_of_notMem hr, neg_zero]

/-- **Delaying the linear backward equation by `s`.** If `(Y, Z, U)` solves the linear backward
equation on `[0, T]` for the driver restarted at `s ≥ 0`, over a filtration contained in the
filtration `ℱ` of `D` restarted at `s`, and `Y_0` is measurable at every time of `ℱ`, then the
process equal to `Y_0` up to `s` and to `Y_{r - s}` after it solves on `[0, s + T]` the equation for
`D` over `ℱ` with the same terminal value and the integrands moved to start at `s`. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.hold
    {𝒦 : Filtration ℝ ‹MeasurableSpace Ω›} {hs : 0 ≤ s}
    {h𝒦W : ∀ j : Fin d, Brownian.IsBrownianFiltration ((D.shift s hs).W.W j) 𝒦}
    {h𝒦N : Poisson.IsPoissonFiltration (D.shift s hs).N 𝒦}
    (h : LinearBSDEJ (D.shift s hs) 𝒦 h𝒦W h𝒦N T ξ φ Y Z U)
    (hle : ∀ t, 𝒦 t ≤ shiftFiltration ℱ s t) (h0 : ∀ t, Measurable[ℱ t] (Y 0)) (hT : 0 ≤ T)
    (hℱW : ∀ j : Fin d, Brownian.IsBrownianFiltration (D.W.W j) ℱ)
    (hℱN : Poisson.IsPoissonFiltration D.N ℱ) :
    LinearBSDEJ D ℱ hℱW hℱN (s + T) ξ (fun ω r => φ ω (r - s)) (fun r => Y (max (r - s) 0))
      (fun r => Z (r - s)) (fun r => U (r - s)) := by
  refine (((h.linearFSDEJ (ae_eq_refl _) hT).hold hle h0 hT hℱW hℱN).linearBSDEJ
    (add_nonneg hs hT)).congr_terminal ?_ ?_
  · rw [add_sub_cancel_left, max_eq_left hT]
    exact h.terminal_ae_eq hT
  · simp only [neg_neg]

end MVFBSDEJ.WellPosedness.Stability
