/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellAffine
import LevyStochCalc.BSDEJ.HilbertCellRate
import LevyStochCalc.Brownian.ItoFiltrationChange
import LevyStochCalc.Probability.MarkedProgressiveSlice
import MVFBSDEJ.WellPosedness.Enlarged.Driver
import MVFBSDEJ.WellPosedness.Examples.BrownianFiltration
import MVFBSDEJ.WellPosedness.Examples.BrownianSolves
import MVFBSDEJ.WellPosedness.Existence.TerminalRepEnl

/-!
# The Brownian part of a Lévy driver

The Brownian motion of a Lévy driver `D`, together with the zero random measure, is a Lévy driver
of zero intensity. Its enlarged filtration is contained in that of `D`, a solution of a linear
equation driven by it solves the same equation driven by `D` with the zero jump integrand, and the
conditional expectation of a square-integrable functional of the Brownian part given the enlarged
filtration of `D` is the one given the enlarged filtration of the Brownian part.

## Main definitions

* `zeroPoisson` — the zero random measure, a Poisson random measure of zero intensity.
* `brownianPart` — the Brownian motion of `D` as a driver of zero intensity.

## Main statements

* `indep_brownianPart`, `enlJoint_brownianPart_le` — independence of the initial field and
  inclusion of the enlarged filtrations.
* `LinearFSDEJ.of_brownianPart`, `LinearBSDEJ.of_brownianPart` — the linear equations over `D`.
* `condExp_enlJoint_brownianPart`, `cellDefect_enlJoint_brownianPart` — conditional expectations
  and cell projections do not see the jump part.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace APosteriori.WellPosedness.Enlarged

open MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Existence
  MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Stability
  MVFBSDEJ.WellPosedness.BrownianPoisson LevyStochCalc LevyStochCalc.Driver
  LevyStochCalc.Probability LevyStochCalc.BSDEJ.Solves LevyStochCalc.BSDEJ.HilbertCell

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {d : ℕ}

/-! ### The driver of zero intensity -/

variable (E P) in
/-- **The zero random measure** is a Poisson random measure of zero intensity. -/
noncomputable def zeroPoisson : Poisson.PoissonRandomMeasure.{u, v, w} P (0 : Measure E) where
  N := fun _ => 0
  measurable_eval _ := measurable_const
  integer_valued _ _ := ae_of_all _ fun _ => ⟨0, by simp⟩
  infinite_at_infinite_intensity _ h := by simp [referenceIntensity_zero] at h
  poisson_law _ _ := by
    simp only [referenceIntensity_zero, Measure.coe_zero, Pi.zero_apply, ENNReal.toNNReal_zero,
      Poisson.poissonMeasureENN]
    have h0 : poissonMeasure 0 = Measure.dirac 0 := Measure.ext_of_singleton fun n => by
      rw [poissonMeasure_singleton, Measure.dirac_apply' _ (measurableSet_singleton n)]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp [hn.ne']
    rw [h0, Measure.map_const, Measure.map_dirac' measurable_from_top 0]
    simp
  independent_disjoint _ _ _ := by
    refine (iIndepFun_iff_measure_inter_preimage_eq_mul).mpr fun S A _ => ?_
    classical
    simp only [Measure.coe_zero, Pi.zero_apply, Set.preimage_const]
    by_cases h : ∀ i ∈ S, (0 : ℝ≥0∞) ∈ A i
    · rw [Finset.prod_eq_one fun i hi => by rw [if_pos (h i hi), measure_univ]]
      rw [Set.iInter₂_congr fun i hi => if_pos (h i hi)]
      simp
    · push Not at h
      obtain ⟨i, hi, hA⟩ := h
      rw [Finset.prod_eq_zero hi (by rw [if_neg hA, measure_empty])]
      refine measure_mono_null (Set.iInter₂_subset i hi) ?_
      rw [if_neg hA, measure_empty]
  joint_past_future_independent _ _ _ _ _ := by
    simp only [Measure.coe_zero, Pi.zero_apply, MeasurableSpace.comap_const]
    exact indep_bot_right _

/-- The natural filtration of the zero random measure is trivial. -/
theorem naturalFiltration_zeroPoisson (t : ℝ) :
    Poisson.naturalFiltration (zeroPoisson.{u, v, w} E P) t = ⊥ := by
  refine le_bot_iff.mp (iSup₂_le fun B _ => ?_)
  exact (MeasurableSpace.comap_const (0 : ℝ≥0∞)).le

/-- The σ-algebra of the zero random measure is trivial. -/
theorem sigmaPoisson_zeroPoisson : sigmaPoisson (zeroPoisson.{u, v, w} E P) = ⊥ := by
  refine le_bot_iff.mp (iSup₂_le fun B _ => ?_)
  exact (MeasurableSpace.comap_const (0 : ℝ≥0∞)).le

/-- **The Brownian part of a Lévy driver**: its Brownian motion, as a driver of zero intensity. -/
noncomputable def brownianPart (D : LevyDriver.{u, v, w} P d ν) :
    LevyDriver.{u, v, w} P d (0 : Measure E) where
  W := D.W
  N := zeroPoisson E P
  indep := by
    rw [sigmaPoisson_zeroPoisson]
    exact indep_bot_right _

/-- The filtration of the Brownian part is the natural filtration of the Brownian motion. -/
theorem filtration_brownianPart (D : LevyDriver.{u, v, w} P d ν) (t : ℝ) :
    (brownianPart D).filtration t = D.W.naturalFiltration t := by
  rw [LevyDriver.filtration_apply]
  exact (congrArg _ (naturalFiltration_zeroPoisson t)).trans (sup_bot_eq _)

/-- The filtration of the Brownian part lies in that of the driver. -/
theorem filtration_brownianPart_le (D : LevyDriver.{u, v, w} P d ν) (t : ℝ) :
    (brownianPart D).filtration t ≤ D.filtration t :=
  (filtration_brownianPart D t).trans_le (D.naturalFiltration_brownian_le t)

/-- **An initial field independent of the driver is independent of its Brownian part.** -/
theorem indep_brownianPart (D : LevyDriver.{u, v, w} P d ν)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) :
    Indep 𝒢₀ (⨆ t, (brownianPart D).filtration t) P :=
  indep_of_indep_of_le_right hind₀ (iSup_mono (filtration_brownianPart_le D))

/-- **The enlarged filtration of the Brownian part lies in that of the driver.** -/
theorem enlJoint_brownianPart_le (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ) (t : ℝ) :
    enlJoint 𝒢₀ (brownianPart D) h𝒢₀ t ≤ enlJoint 𝒢₀ D h𝒢₀ t :=
  aug_mono (Filtration.rightCont_mono
    (fun s => sup_le_sup_right (filtration_brownianPart_le D s) 𝒢₀) (max t 0))

/-! ### Linear equations -/

section Linear

/-- The compensated integral of the zero integrand vanishes almost surely. -/
theorem compensated_stochasticIntegral_zero (N : Poisson.PoissonRandomMeasure.{u, v, w} P ν)
    {ℱ : Filtration ℝ mΩ} (hℱ : Poisson.IsPoissonFiltration N ℱ)
    (hm : Measurable fun _ : Ω × ℝ × E => (0 : ℝ))
    (hp : MarkedProgressivelyMeasurable ℱ fun (_ : Ω) (_ : ℝ) (_ : E) => (0 : ℝ))
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ _ : Ω, ∫⁻ _ in Set.Icc (0 : ℝ) T, ∫⁻ _ : E,
      (‖(0 : ℝ)‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) (t : ℝ) :
    Poisson.Compensated.stochasticIntegral N ℱ hℱ (fun _ _ _ => 0) hm hp hq t =ᵐ[P] 0 := by
  rcases le_or_gt t 0 with ht | ht
  · exact (Poisson.Compensated.stochasticIntegral_ae_eq_process N ℱ hℱ _ hm hp hq t).trans
      (Poisson.Compensated.process_ae_zero_of_nonpos N ℱ hℱ _ hm hp hq ht)
  · have hiso := Poisson.Compensated.isometry_stochasticIntegral N ℱ hℱ _ hm hp hq t ht
    simp only [nnnorm_zero, ENNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, lintegral_zero] at hiso
    have hmt : Measurable (Poisson.Compensated.stochasticIntegral N ℱ hℱ _ hm hp hq t) :=
      (Poisson.Compensated.stochasticIntegral_adapted N ℱ hℱ _ hm hp hq t).mono
        (ℱ.rightCont.le t) le_rfl
    filter_upwards [(lintegral_eq_zero_iff (hmt.nnnorm.coe_nnreal_ennreal.pow_const 2)).mp hiso]
      with ω hω
    simpa using hω

/-- The vector Brownian integrals of one integrand over two nested filtrations agree almost surely
at each time. -/
theorem multidim_stochasticIntegral_congr_filtration
    (W : Brownian.Multidim.MultidimBrownianMotion P d) {ℱ 𝒢 : Filtration ℝ mΩ}
    (hℱ : ∀ i, Brownian.IsBrownianFiltration (W.W i) ℱ)
    (h𝒢 : ∀ i, Brownian.IsBrownianFiltration (W.W i) 𝒢) (hle : ∀ t, ℱ t ≤ 𝒢 t)
    {Z : ℝ → Ω → Fin d → ℝ}
    (hm : ∀ i : Fin d, Measurable (Function.uncurry fun ω s => Z s ω i))
    (hp : ∀ i : Fin d, ProgressivelyMeasurable ℱ fun ω s => Z s ω i)
    (hp' : ∀ i : Fin d, ProgressivelyMeasurable 𝒢 fun ω s => Z s ω i)
    (hq : ∀ i : Fin d, ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖Z s ω i‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) (t : ℝ) :
    Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral W ℱ hℱ Z hm hp hq t
      =ᵐ[P] Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral W 𝒢 h𝒢 Z hm hp' hq t := by
  filter_upwards [ae_all_iff.2 fun i => Brownian.Ito.stochasticIntegralBrownian_congr_filtration
    (W.W i) ℱ 𝒢 (hℱ i) (h𝒢 i) hle (fun ω s => Z s ω i) (hm i) (hp i) (hp' i) (hq i) t] with ω hω
  exact Finset.sum_congr rfl fun i _ => hω i

variable {D : LevyDriver.{u, v, w} P d ν} {ℱ 𝒦 : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : Poisson.IsPoissonFiltration D.N ℱ}
  {h𝒦W : ∀ j : Fin d, Brownian.IsBrownianFiltration ((brownianPart D).W.W j) 𝒦}
  {h𝒦N : Poisson.IsPoissonFiltration (brownianPart D).N 𝒦} {T : ℝ}

/-- **A linear forward equation driven by the Brownian part** over a filtration `𝒦 ≤ ℱ` is solved,
with the zero jump integrand, by the same process over `ℱ`. -/
theorem _root_.MVFBSDEJ.WellPosedness.Stability.LinearFSDEJ.of_brownianPart
    (hle : ∀ t, 𝒦 t ≤ ℱ t) {ξ₀ : Ω → ℝ} {b : Ω → ℝ → ℝ} {X : ℝ → Ω → ℝ} {σ : ℝ → Ω → Fin d → ℝ}
    {γ : ℝ → Ω → E → ℝ} (h : LinearFSDEJ (brownianPart D) 𝒦 h𝒦W h𝒦N T ξ₀ b X σ γ) :
    LinearFSDEJ D ℱ hℱW hℱN T ξ₀ b X σ (fun _ _ _ => 0) where
  σ_meas := h.σ_meas
  σ_prog j := (h.σ_prog j).mono hle
  σ_vanish := h.σ_vanish
  σ_sq := h.σ_sq
  γ_meas := measurable_const
  γ_prog := markedProgressivelyMeasurable_zero _
  γ_vanish _ _ _ _ := rfl
  γ_sq := by simp [Poisson.Compensated.markedEnergy]
  b_meas := h.b_meas
  b_prog := h.b_prog.mono hle
  b_vanish := h.b_vanish
  b_sq := h.b_sq
  ξ₀_sq := h.ξ₀_sq
  X_adapted t := (h.X_adapted t).mono (hle t) le_rfl
  X_rightCont := h.X_rightCont
  eqn t ht := by
    filter_upwards [h.eqn t ht,
      multidim_stochasticIntegral_congr_filtration D.W h𝒦W hℱW hle h.σ_meas h.σ_prog
        (fun j => (h.σ_prog j).mono hle) (sq_int_global_of_vanishing h.σ_vanish h.σ_sq) t,
      stochasticIntegral_nu_zero (brownianPart D).N 𝒦 h𝒦N (fun ω s e => γ s ω e) h.γ_meas h.γ_prog
        (marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq) t,
      compensated_stochasticIntegral_zero D.N hℱN measurable_const
        (markedProgressivelyMeasurable_zero _) (by simp) t] with ω h1 h2 h3 h4
    rw [h1, h3]
    refine Eq.trans ?_ (congrArg _ h4.symm)
    exact congrArg (ξ₀ ω + (∫ s in Set.Icc (0 : ℝ) t, b ω s) + · + 0) h2

/-- **A linear backward equation driven by the Brownian part** over a filtration `𝒦 ≤ ℱ` is solved,
with the zero jump integrand, by the same processes over `ℱ`. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.of_brownianPart
    (hle : ∀ t, 𝒦 t ≤ ℱ t) {ξ : Ω → ℝ} {φ : Ω → ℝ → ℝ} {Y : ℝ → Ω → ℝ} {Z : ℝ → Ω → Fin d → ℝ}
    {U : ℝ → Ω → E → ℝ} (h : LinearBSDEJ (brownianPart D) 𝒦 h𝒦W h𝒦N T ξ φ Y Z U) :
    LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z (fun _ _ _ => 0) where
  Z_meas := h.Z_meas
  Z_prog j := (h.Z_prog j).mono hle
  Z_vanish := h.Z_vanish
  Z_sq := h.Z_sq
  U_meas := measurable_const
  U_prog := markedProgressivelyMeasurable_zero _
  U_vanish _ _ _ _ := rfl
  U_sq := by simp [Poisson.Compensated.markedEnergy]
  φ_meas := h.φ_meas
  φ_prog := h.φ_prog.mono hle
  φ_vanish := h.φ_vanish
  φ_sq := h.φ_sq
  ξ_sq := h.ξ_sq
  Y_adapted t := (h.Y_adapted t).mono (hle t) le_rfl
  Y_rightCont := h.Y_rightCont
  eqn t ht := by
    have hW := fun r => multidim_stochasticIntegral_congr_filtration D.W h𝒦W hℱW hle h.Z_meas
      h.Z_prog (fun j => (h.Z_prog j).mono hle) (sq_int_global_of_vanishing h.Z_vanish h.Z_sq) r
    have hN := fun r => stochasticIntegral_nu_zero (brownianPart D).N 𝒦 h𝒦N (fun ω s e => U s ω e)
      h.U_meas h.U_prog (marked_sq_int_global_of_vanishing h.U_vanish h.U_sq) r
    have h0 := fun r => compensated_stochasticIntegral_zero D.N hℱN measurable_const
      (markedProgressivelyMeasurable_zero _) (by simp) r
    filter_upwards [h.eqn t ht, hW t, hW T, hN t, hN T, h0 t, h0 T] with ω h1 h2 h3 h4 h5 h6 h7
    rw [h1, h4, h5]
    refine Eq.trans ?_ (congrArg₂ (fun a b => _ - (a - b)) h7.symm h6.symm)
    exact congrArg (· - ((0 : ℝ) - 0)) (congrArg₂ (fun a b => _ - (a - b)) h3 h2)

end Linear

/-! ### Conditional expectations -/

section CondExp

variable {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : Poisson.IsPoissonFiltration D.N ℱ} {T : ℝ}

/-- **The solution of the linear backward equation with zero drift is the martingale closed by the
terminal value**, over a right-continuous filtration. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.condExp_eq
    [ℱ.IsRightContinuous] {ξ : Ω → ℝ} {Y : ℝ → Ω → ℝ} {Z : ℝ → Ω → Fin d → ℝ}
    {U : ℝ → Ω → E → ℝ} (h : LinearBSDEJ D ℱ hℱW hℱN T ξ (fun _ _ => 0) Y Z U) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) : P[ξ | ℱ t] =ᵐ[P] Y t := by
  have hrc : ℱ.rightCont = ℱ := Filtration.IsRightContinuous.eq
  set I := fun i : Fin d => Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hℱW i)
    (fun ω s => Z s ω i) (h.Z_meas i) (h.Z_prog i)
    (sq_int_global_of_vanishing h.Z_vanish h.Z_sq i) with hI
  set J := Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω s e => U s ω e) h.U_meas
    h.U_prog (marked_sq_int_global_of_vanishing h.U_vanish h.U_sq) with hJ
  have hIM : ∀ i, Martingale (I i) ℱ P := fun i => by
    have := Brownian.Ito.martingale_rightCont_stochasticIntegralBrownian (D.W.W i) ℱ (hℱW i)
      (fun ω s => Z s ω i) (h.Z_meas i) (h.Z_prog i)
      (sq_int_global_of_vanishing h.Z_vanish h.Z_sq i)
    rwa [hrc] at this
  have hJM : Martingale J ℱ P := by
    have := Poisson.Compensated.martingale_stochasticIntegral_rightCont D.N ℱ hℱN
      (fun ω s e => U s ω e) h.U_meas h.U_prog
      (marked_sq_int_global_of_vanishing h.U_vanish h.U_sq)
    rwa [hrc] at this
  have hMM : Martingale (∑ i, I i + J) ℱ P := by
    refine Martingale.add ?_ hJM
    refine Finset.sum_induction _ (fun M => Martingale M ℱ P) (fun _ _ => Martingale.add)
      (martingale_zero _ _ _) fun i _ => hIM i
  set M := ∑ i, I i + J with hM
  have hYt : Integrable (Y t) P := by
    have hY : Y t =ᵐ[P] fun ω => ξ ω - (M T ω - M t ω) := by
      filter_upwards [h.eqn t ht] with ω hω
      rw [hω, integral_zero, hM]
      simp only [Pi.add_apply, Finset.sum_apply]
      change _ - ((∑ i, I i T ω) - ∑ i, I i t ω) - (J T ω - J t ω) = _
      ring
    exact ((h.ξ_sq.integrable one_le_two).sub
      ((hMM.integrable T).sub (hMM.integrable t))).congr hY.symm
  have hξ : ξ =ᵐ[P] Y t + (M T - M t) := by
    filter_upwards [h.eqn t ht] with ω hω
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hω, integral_zero, hM]
    simp only [Pi.add_apply, Finset.sum_apply]
    change _ = _ - ((∑ i, I i T ω) - ∑ i, I i t ω) - (J T ω - J t ω) + _
    ring
  have hinc := (hMM.integrable T).sub (hMM.integrable t)
  refine (condExp_congr_ae hξ).trans ((condExp_add hYt hinc _).trans ?_)
  have h1 := hMM.condExp_ae_eq ht.2
  have h2 := condExp_sub (hMM.integrable T) (hMM.integrable t) (ℱ t)
  rw [condExp_of_stronglyMeasurable (ℱ.le t) (h.Y_adapted t).stronglyMeasurable hYt]
  rw [condExp_of_stronglyMeasurable (ℱ.le t) (hMM.stronglyMeasurable t) (hMM.integrable t)] at h2
  filter_upwards [h1, h2] with ω h1 h2
  rw [Pi.add_apply, h2, Pi.sub_apply, h1, sub_self, add_zero]

variable [MeasurableSpace.CountablyGenerated E]

/-- **The conditional expectation of a functional of the Brownian part does not see the jumps**:
for `ξ ∈ L²` measurable for the enlarged filtration of the Brownian part at `T`, the conditional
expectations given the enlarged filtrations of the Brownian part and of the driver at a time
`t ∈ [0, T]` agree almost surely. -/
theorem condExp_enlJoint_brownianPart (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hd : 0 < d) (hT : 0 < T) {ξ : Ω → ℝ}
    (hξ : MemLp ξ 2 P) (hξm : AEStronglyMeasurable[enlJoint 𝒢₀ (brownianPart D) h𝒢₀ T] ξ P)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    P[ξ | enlJoint 𝒢₀ D h𝒢₀ t] =ᵐ[P] P[ξ | enlJoint 𝒢₀ (brownianPart D) h𝒢₀ t] := by
  obtain ⟨Y, Z, U, h⟩ := hasTerminalRep_enlJoint (brownianPart D) h𝒢₀
    (indep_brownianPart D hind₀) hd hT ξ hξ hξm
  have h' : LinearBSDEJ D (enlJoint 𝒢₀ D h𝒢₀) (isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
      (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) T ξ (fun _ _ => 0) Y Z (fun _ _ _ => 0) :=
    h.of_brownianPart (enlJoint_brownianPart_le D h𝒢₀)
  exact (h'.condExp_eq ht).trans (h.condExp_eq ht).symm

/-- The Euclidean form of `condExp_enlJoint_brownianPart`. -/
theorem condExp_enlJoint_brownianPart_euclidean {ι : Type*} [Fintype ι]
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hd : 0 < d) (hT : 0 < T)
    {ξ : Ω → EuclideanSpace ℝ ι} (hξ : MemLp ξ 2 P)
    (hξm : AEStronglyMeasurable[enlJoint 𝒢₀ (brownianPart D) h𝒢₀ T] ξ P)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    P[ξ | enlJoint 𝒢₀ D h𝒢₀ t] =ᵐ[P] P[ξ | enlJoint 𝒢₀ (brownianPart D) h𝒢₀ t] := by
  have hc : ∀ i : ι, ∀ᵐ ω ∂P, (P[ξ | enlJoint 𝒢₀ D h𝒢₀ t] ω) i
      = (P[ξ | enlJoint 𝒢₀ (brownianPart D) h𝒢₀ t] ω) i := fun i => by
    let S : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    have h1 := S.comp_condExp_comm (m := enlJoint 𝒢₀ D h𝒢₀ t) (hξ.integrable one_le_two)
    have h2 := S.comp_condExp_comm (m := enlJoint 𝒢₀ (brownianPart D) h𝒢₀ t)
      (hξ.integrable one_le_two)
    have h3 := condExp_enlJoint_brownianPart D h𝒢₀ hind₀ hd hT (ξ := S ∘ ξ)
      (S.comp_memLp' hξ) (S.continuous.comp_aestronglyMeasurable hξm) ht
    filter_upwards [h1, h2, h3] with ω h1 h2 h3
    exact h1.trans (h3.trans h2.symm)
  filter_upwards [ae_all_iff.2 hc] with ω hω
  exact PiLp.ext hω

/-- **The cell projections of a process of the Brownian part do not see the jumps**: for `V` of
finite energy, progressive for the enlarged filtration of the Brownian part, the cell defects over
the enlarged filtrations of the Brownian part and of the driver agree. -/
theorem cellDefect_enlJoint_brownianPart {ι : Type*} [Fintype ι]
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hd : 0 < d) (hT : 0 < T)
    {V : Ω → ℝ → EuclideanSpace ℝ ι} (hV : StronglyMeasurable (Function.uncurry V))
    (hVp : ProgressivelyMeasurable (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) V)
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) (N : ℕ) :
    cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N V
      = cellDefect (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T N V := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le i).trans_lt hi'
  have hsub := Icc_gridPt_subset hT.le hi'
  have hlt : gridPt T N i ≤ gridPt T N (i + 1) := by
    have h1 := gridPt_succ_sub T N i
    have h2 : 0 < T / N := by positivity
    linarith
  have ha := hsub ⟨le_rfl, hlt⟩
  have hb := hsub ⟨hlt, le_rfl⟩
  have hm : StronglyMeasurable[enlJoint 𝒢₀ (brownianPart D) h𝒢₀ T]
      fun ω => ∫ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), V ω s :=
    (stronglyMeasurable_setIntegral_Icc_right hVp).mono (Filtration.mono _ hb.2)
  have hL : MemLp (fun ω => ∫ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), V ω s) 2 P :=
    memLp_setIntegral_Icc hV ((lintegral_cell_le_horizon hT.le hi' V).trans_lt hq)
  refine lintegral_congr_ae ?_
  filter_upwards [condExp_enlJoint_brownianPart_euclidean D h𝒢₀ hind₀ hd hT hL
    hm.aestronglyMeasurable ha] with ω hω
  simp only [cellAvg, Pi.smul_apply, hω]

end CondExp

end APosteriori.WellPosedness.Enlarged
