/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.WellPosedness.Stability.LinearRestart
import LevyStochCalc.Brownian.HorizonPullOut
import LevyStochCalc.Poisson.CompensatedPullOut

/-!
# Initial weights in the linear equations with jumps

Let `η` be bounded and measurable at time `0`. If `X` solves the linear forward equation with jumps
from `ξ₀` with integrands `(b, σ, γ)`, then `η X` solves it from `η ξ₀` with integrands
`(η b, η σ, η γ)`; likewise for the linear backward equation.

## Main statements

* `LinearFSDEJ.mulInitial`, `LinearBSDEJ.mulInitial`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MVFBSDEJ.WellPosedness.Stability

open LevyStochCalc.BSDEJ.Solves LevyStochCalc MVFBSDEJ.WellPosedness.BrownianPoisson
open LevyStochCalc.Probability MVFBSDEJ.WellPosedness.Existence

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ} {η : Ω → ℝ} {M : ℝ}

section Measurability

/-- The product of a weight measurable at time `0` and a progressive process vanishing at the
negative times is progressive. -/
theorem progressivelyMeasurable_initial_mul {H : Ω → ℝ → ℝ} (hH : ProgressivelyMeasurable ℱ H)
    (h0 : ∀ ω s, s < 0 → H ω s = 0) (hη : StronglyMeasurable[ℱ 0] η) :
    ProgressivelyMeasurable ℱ fun ω s => η ω * H ω s := by
  intro t
  rcases lt_or_ge t 0 with ht | ht
  · have : (fun p : Ω × ℝ => (Set.Iic t).indicator ((fun ω s => η ω * H ω s) p.1) p.2)
        = fun _ => 0 := by
      funext p
      by_cases hs : p.2 ∈ Set.Iic t
      · rw [Set.indicator_of_mem hs]
        simp only [h0 p.1 p.2 (lt_of_le_of_lt hs ht), mul_zero]
      · exact Set.indicator_of_notMem hs _
    rw [this]
    exact @stronglyMeasurable_const _ _ (@Prod.instMeasurableSpace Ω ℝ (ℱ t) inferInstance) _ _
  · have : (fun p : Ω × ℝ => (Set.Iic t).indicator ((fun ω s => η ω * H ω s) p.1) p.2)
        = fun p : Ω × ℝ => η p.1 * (Set.Iic t).indicator (H p.1) p.2 := by
      funext p
      by_cases hs : p.2 ∈ Set.Iic t
      · simp only [Set.indicator_of_mem hs]
      · simp only [Set.indicator_of_notMem hs, mul_zero]
    rw [this]
    have hη' : @StronglyMeasurable (Ω × ℝ) ℝ _ (@Prod.instMeasurableSpace Ω ℝ (ℱ t) inferInstance)
        fun p => η p.1 :=
      (hη.mono (ℱ.mono ht)).comp_measurable
        (@measurable_fst Ω ℝ (ℱ t) inferInstance)
    exact hη'.mul (hH t)

/-- The product of a weight measurable at time `0` and a marked progressive process vanishing at
the negative times is marked progressive. -/
theorem markedProgressivelyMeasurable_initial_mul {φ : Ω → ℝ → E → ℝ}
    (hφ : MarkedProgressivelyMeasurable ℱ φ) (h0 : ∀ ω s e, s < 0 → φ ω s e = 0)
    (hη : StronglyMeasurable[ℱ 0] η) :
    MarkedProgressivelyMeasurable ℱ fun ω s e => η ω * φ ω s e := by
  intro t
  rcases lt_or_ge t 0 with ht | ht
  · have : (fun p : Ω × ℝ × E => (Set.Iic t).indicator (fun s => η p.1 * φ p.1 s p.2.2) p.2.1)
        = fun _ => 0 := by
      funext p
      by_cases hs : p.2.1 ∈ Set.Iic t
      · rw [Set.indicator_of_mem hs, h0 p.1 p.2.1 p.2.2 (lt_of_le_of_lt hs ht), mul_zero]
      · exact Set.indicator_of_notMem hs _
    rw [this]
    exact @stronglyMeasurable_const _ _
      (@Prod.instMeasurableSpace Ω (ℝ × E) (ℱ t) inferInstance) _ _
  · have : (fun p : Ω × ℝ × E => (Set.Iic t).indicator (fun s => η p.1 * φ p.1 s p.2.2) p.2.1)
        = fun p : Ω × ℝ × E => η p.1 * (Set.Iic t).indicator (fun s => φ p.1 s p.2.2) p.2.1 := by
      funext p
      by_cases hs : p.2.1 ∈ Set.Iic t
      · simp only [Set.indicator_of_mem hs]
      · simp only [Set.indicator_of_notMem hs, mul_zero]
    rw [this]
    have hη' : @StronglyMeasurable (Ω × ℝ × E) ℝ _
        (@Prod.instMeasurableSpace Ω (ℝ × E) (ℱ t) inferInstance) fun p => η p.1 :=
      (hη.mono (ℱ.mono ht)).comp_measurable (@measurable_fst Ω (ℝ × E) (ℱ t) inferInstance)
    exact hη'.mul (hφ t)

end Measurability

section Integrals

variable [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

/-- **An initial weight passes through the Itô integral** at each time. -/
theorem stochasticIntegralBrownian_initial_mul (W : Brownian.BrownianMotion P)
    (hℱ : Brownian.IsBrownianFiltration W ℱ) (hη : StronglyMeasurable[ℱ 0] η)
    (hM : ∀ ω, |η ω| ≤ M) {H : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry H))
    (hp : ProgressivelyMeasurable ℱ H)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hm' : Measurable (Function.uncurry fun ω s => η ω * H ω s))
    (hp' : ProgressivelyMeasurable ℱ fun ω s => η ω * H ω s)
    (hq' : ∀ T, 0 < T →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖η ω * H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) (t : ℝ) :
    Brownian.Ito.stochasticIntegralBrownian W ℱ hℱ (fun ω s => η ω * H ω s) hm' hp' hq' t
      =ᵐ[P] fun ω => η ω * Brownian.Ito.stochasticIntegralBrownian W ℱ hℱ H hm hp hq t ω := by
  rcases le_or_gt t 0 with ht | ht
  · filter_upwards [Brownian.Ito.stochasticIntegralBrownian_ae_zero_of_nonpos W ℱ hℱ _ hm' hp' hq'
        ht, Brownian.Ito.stochasticIntegralBrownian_ae_zero_of_nonpos W ℱ hℱ _ hm hp hq ht]
      with ω h1 h2
    rw [h1, h2, Pi.zero_apply, mul_zero]
  have hηm : Measurable η := hη.measurable.mono (ℱ.le 0) le_rfl
  have hIm := Brownian.Ito.measurable_uncurry_indIoc (Ω := Ω) 0 t
  have hIp := Brownian.Ito.progressivelyMeasurable_indIoc₀ ℱ ht
  have hIb : ∀ ω s, |Brownian.Ito.indIoc Ω 0 t ω s| ≤ 1 := Brownian.Ito.indIoc_le_one 0 t
  have hle : ∀ {A B : Ω → ℝ → ℝ}, (∀ ω s, |A ω s| ≤ |B ω s|) → (∀ T, 0 < T →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖B ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) → ∀ T, 0 < T →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖A ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := fun h hB T hT =>
    (lintegral_mono fun ω => lintegral_mono fun s => by
      gcongr
      exact h ω s).trans_lt (hB T hT)
  have h1m : Measurable (Function.uncurry fun ω s => Brownian.Ito.indIoc Ω 0 t ω s * H ω s) :=
    hIm.mul hm
  have h1p : ProgressivelyMeasurable ℱ fun ω s => Brownian.Ito.indIoc Ω 0 t ω s * H ω s :=
    hIp.mul hp
  have h1q := hle (A := fun ω s => Brownian.Ito.indIoc Ω 0 t ω s * H ω s) (fun ω s => by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hIb ω s)) hq
  have h2m : Measurable
      (Function.uncurry fun ω s => η ω * Brownian.Ito.indIoc Ω 0 t ω s * H ω s) :=
    ((hηm.comp measurable_fst).mul hIm).mul hm
  have hcomm : (fun ω s => η ω * Brownian.Ito.indIoc Ω 0 t ω s * H ω s)
      = fun ω s => Brownian.Ito.indIoc Ω 0 t ω s * (η ω * H ω s) := by
    funext ω s; ring
  have h2p : ProgressivelyMeasurable ℱ
      fun ω s => η ω * Brownian.Ito.indIoc Ω 0 t ω s * H ω s := hcomm ▸ hIp.mul hp'
  have h2q := hle (A := fun ω s => η ω * Brownian.Ito.indIoc Ω 0 t ω s * H ω s) (fun ω s => by
    rw [mul_right_comm, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hIb ω s)) hq'
  have hone : ∀ ω, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      Brownian.Ito.indIoc Ω 0 t ω s = 1 := fun ω => by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne volume 0)]
      with s hs h0
    simp [Brownian.Ito.indIoc, lt_of_le_of_ne hs.1 (Ne.symm h0), hs.2]
  filter_upwards [Brownian.Ito.mul_stochasticIntegralBrownian_indIoc W ℱ hℱ le_rfl ht ⟨M, hM⟩ hηm hη
      H hm hp hq h1m h1p h1q h2m h2p h2q ht,
    Brownian.Ito.stochasticIntegralBrownian_congr_ae W ℱ hℱ h1m h1p h1q hm hp hq ht
      (Eventually.of_forall fun ω => (hone ω).mono fun s hs => by rw [hs, one_mul]),
    Brownian.Ito.stochasticIntegralBrownian_congr_ae W ℱ hℱ h2m h2p h2q hm' hp' hq' ht
      (Eventually.of_forall fun ω => (hone ω).mono fun s hs => by rw [hs, mul_one])]
    with ω h1 h2 h3
  rw [← h3, ← h1, h2]

/-- **An initial weight passes through the compensated integral** at each time. -/
theorem compensatedIntegral_initial_mul (N : Poisson.PoissonRandomMeasure P ν)
    (hℱ : Poisson.IsPoissonFiltration N ℱ) (hη : StronglyMeasurable[ℱ 0] η)
    (hM : ∀ ω, |η ω| ≤ M) {φ : Ω → ℝ → E → ℝ}
    (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hp : MarkedProgressivelyMeasurable ℱ φ)
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (hm' : Measurable fun p : Ω × ℝ × E => η p.1 * φ p.1 p.2.1 p.2.2)
    (hp' : MarkedProgressivelyMeasurable ℱ fun ω s e => η ω * φ ω s e)
    (hq' : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖η ω * φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) (t : ℝ) :
    Poisson.Compensated.stochasticIntegral N ℱ hℱ (fun ω s e => η ω * φ ω s e) hm' hp' hq' t
      =ᵐ[P] fun ω => η ω * Poisson.Compensated.stochasticIntegral N ℱ hℱ φ hm hp hq t ω := by
  rcases le_or_gt t 0 with ht | ht
  · filter_upwards [Poisson.Compensated.stochasticIntegral_ae_zero_of_nonpos N hℱ hm' hp' hq' ht,
        Poisson.Compensated.stochasticIntegral_ae_zero_of_nonpos N hℱ hm hp hq ht] with ω h1 h2
    rw [h1, h2, Pi.zero_apply, mul_zero]
  let G : Poisson.Compensated.MarkedHorizonIntegrand P ν ℱ t :=
    { toFun := fun ω s e => (Set.Ioc (0 : ℝ) t).indicator (fun s => φ ω s e) s
      measurable_uncurry := by
        have hS : MeasurableSet {p : Ω × ℝ × E | p.2.1 ∈ Set.Ioc (0 : ℝ) t} :=
          (measurable_fst.comp measurable_snd) measurableSet_Ioc
        convert hm.indicator hS using 1
        funext p
        simp only [Set.indicator_apply, Set.mem_setOf_eq]
      progressive := hp.indicator_time measurableSet_Ioc
      vanishing := fun ω s e hs => Set.indicator_of_notMem (fun h => hs ⟨h.1.le, h.2⟩) _
      energy_ne_top := ((lintegral_mono fun ω => lintegral_mono fun s => lintegral_mono fun e => by
        beta_reduce
        by_cases hs : s ∈ Set.Ioc (0 : ℝ) t
        · rw [Set.indicator_of_mem hs]
        · rw [Set.indicator_of_notMem hs]
          simp).trans_lt (hq t ht)).ne }
  have hG0 : ∀ ω s e, s ≤ 0 → G.toFun ω s e = 0 := fun ω s e hs =>
    Set.indicator_of_notMem (s := Set.Ioc (0 : ℝ) t) (f := fun s => φ ω s e)
      fun h => absurd h.1 (not_lt.2 hs)
  have hone : ∀ᵐ q ∂(Poisson.Compensated.markedEnergyMeasure P ν t), q.2.1 ∈ Set.Ioc (0 : ℝ) t :=
    Poisson.Compensated.ae_mem_Ioc_markedEnergyMeasure ht.le
  filter_upwards [G.integral_mulLeft N hℱ ht le_rfl ht.le hG0 hη hM,
    Poisson.Compensated.stochasticIntegral_congr_ae N hℱ G.toFun φ G.measurable_uncurry hm
      G.progressive hp G.sq_int_global hq ht (hone.mono fun q hq =>
        Set.indicator_of_mem hq fun s => φ q.1 s q.2.2),
    Poisson.Compensated.stochasticIntegral_congr_ae N hℱ (G.mulLeft hG0 hη hM).toFun
      (fun ω s e => η ω * φ ω s e) (G.mulLeft hG0 hη hM).measurable_uncurry hm'
      (G.mulLeft hG0 hη hM).progressive hp' (G.mulLeft hG0 hη hM).sq_int_global hq' ht
      (hone.mono fun q hq => congrArg (η q.1 * ·)
        (Set.indicator_of_mem hq fun s => φ q.1 s q.2.2))] with ω h1 h2 h3
  rw [← h3, ← h2]
  exact h1

end Integrals

/-! ### The linear equations -/

variable [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {ξ₀ ξ : Ω → ℝ} {b φ : Ω → ℝ → ℝ} {X Y : ℝ → Ω → ℝ} {σ Z : ℝ → Ω → (Fin d → ℝ)}
  {γ U : ℝ → Ω → E → ℝ}

omit [IsProbabilityMeasure P] in
private theorem energy_mul_ne_top (hM : ∀ ω, |η ω| ≤ M) {H : Ω → ℝ → ℝ}
    (hH : Brownian.Ito.energy P T H ≠ ⊤) :
    Brownian.Ito.energy P T (fun ω s => η ω * H ω s) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hH)
    (?_ : _ ≤ ENNReal.ofReal M ^ 2 * Brownian.Ito.energy P T H)
  rw [Brownian.Ito.energy, Brownian.Ito.energy,
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun ω => ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun s => ?_
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow]
  gcongr
  rw [← enorm_eq_nnnorm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hM ω)

/-- **An initial weight passes through the linear forward equation**: if `X` solves it from `ξ₀`
with integrands `(b, σ, γ)` and `η` is bounded and measurable at time `0`, then `η X` solves it from
`η ξ₀` with integrands `(η b, η σ, η γ)`. -/
theorem LinearFSDEJ.mulInitial (h : LinearFSDEJ D ℱ hℱW hℱN T ξ₀ b X σ γ)
    (hη : ∀ t, StronglyMeasurable[ℱ t] η) (hM : ∀ ω, |η ω| ≤ M) :
    LinearFSDEJ D ℱ hℱW hℱN T (fun ω => η ω * ξ₀ ω) (fun ω s => η ω * b ω s)
      (fun t ω => η ω * X t ω) (fun s ω j => η ω * σ s ω j) (fun s ω e => η ω * γ s ω e) := by
  have hηm : Measurable η := (hη 0).measurable.mono (ℱ.le 0) le_rfl
  have hneg : ∀ {s : ℝ}, s < 0 → s ∉ Set.Icc (0 : ℝ) T := fun hs h' => absurd h'.1 (not_le.2 hs)
  have hσm : ∀ j, Measurable (Function.uncurry fun ω s => η ω * σ s ω j) := fun j =>
    (hηm.comp measurable_fst).mul (h.σ_meas j)
  have hσp : ∀ j, ProgressivelyMeasurable ℱ fun ω s => η ω * σ s ω j := fun j =>
    progressivelyMeasurable_initial_mul (h.σ_prog j)
      (fun ω s hs => congrFun (h.σ_vanish ω s (hneg hs)) j) (hη 0)
  have hσv : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → (fun j => η ω * σ s ω j) = 0 := fun ω s hs => by
    funext j
    simp [h.σ_vanish ω s hs]
  have hσq := fun j => energy_mul_ne_top hM (h.σ_sq j)
  have hγm : Measurable fun p : Ω × ℝ × E => η p.1 * γ p.2.1 p.1 p.2.2 :=
    (hηm.comp measurable_fst).mul h.γ_meas
  have hγp : MarkedProgressivelyMeasurable ℱ fun ω s e => η ω * γ s ω e :=
    markedProgressivelyMeasurable_initial_mul h.γ_prog
      (fun ω s e hs => h.γ_vanish ω s e (hneg hs)) (hη 0)
  have hγv : ∀ ω s e, s ∉ Set.Icc (0 : ℝ) T → η ω * γ s ω e = 0 := fun ω s e hs => by
    rw [h.γ_vanish ω s e hs, mul_zero]
  have hγq : Poisson.Compensated.markedEnergy P ν T (fun ω s e => η ω * γ s ω e) ≠ ⊤ :=
    Poisson.Compensated.markedEnergy_mul_ne_top h.γ_sq hM
  refine
    { σ_meas := hσm
      σ_prog := hσp
      σ_vanish := hσv
      σ_sq := hσq
      γ_meas := hγm
      γ_prog := hγp
      γ_vanish := hγv
      γ_sq := hγq
      b_meas := (hηm.comp measurable_fst).mul h.b_meas
      b_prog := progressivelyMeasurable_initial_mul h.b_prog
        (fun ω s hs => h.b_vanish ω s (hneg hs)) (hη 0)
      b_vanish := fun ω s hs => by rw [h.b_vanish ω s hs, mul_zero]
      b_sq := energy_mul_ne_top hM h.b_sq
      ξ₀_sq := MemLp.of_le_mul (c := M) h.ξ₀_sq
        (hηm.aestronglyMeasurable.mul h.ξ₀_sq.1) (Eventually.of_forall fun ω => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hM ω) (norm_nonneg _))
      X_adapted := fun t => (hη t).measurable.mul (h.X_adapted t)
      X_rightCont := fun ω t => (h.X_rightCont ω t).const_mul _
      eqn := fun t ht => ?_ }
  have hW : ∀ᵐ ω ∂P, ∀ j : Fin d, _ := ae_all_iff.2 fun j =>
    stochasticIntegralBrownian_initial_mul (D.W.W j) (hℱW j) (hη 0) hM (H := fun ω s => σ s ω j)
      (h.σ_meas j) (h.σ_prog j) (sq_int_global_of_vanishing h.σ_vanish h.σ_sq j) (hσm j) (hσp j)
      (sq_int_global_of_vanishing hσv hσq j) t
  filter_upwards [h.eqn t ht, hW, compensatedIntegral_initial_mul D.N hℱN (hη 0) hM
    (φ := fun ω s e => γ s ω e) h.γ_meas h.γ_prog
    (marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq) hγm hγp
    (marked_sq_int_global_of_vanishing hγv hγq) t] with ω h1 h2 h3
  have h4 := (Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h2 j).trans
    (Finset.mul_sum _ _ _).symm
  rw [h1, h3, integral_const_mul, mul_add, mul_add, mul_add]
  exact congrArg (_ + · + _) h4.symm

/-- **An initial weight passes through the linear backward equation.** -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.mulInitial
    (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) (hT : 0 ≤ T)
    (hη : ∀ t, StronglyMeasurable[ℱ t] η) (hM : ∀ ω, |η ω| ≤ M) :
    LinearBSDEJ D ℱ hℱW hℱN T (fun ω => η ω * ξ ω) (fun ω s => η ω * φ ω s)
      (fun t ω => η ω * Y t ω) (fun s ω j => η ω * Z s ω j) (fun s ω e => η ω * U s ω e) := by
  refine (((h.linearFSDEJ (ae_eq_refl _) hT).mulInitial hη hM).linearBSDEJ hT).congr_terminal ?_ ?_
  · filter_upwards [h.terminal_ae_eq hT] with ω hω
    rw [hω]
  · funext ω s
    ring

end MVFBSDEJ.WellPosedness.Stability
