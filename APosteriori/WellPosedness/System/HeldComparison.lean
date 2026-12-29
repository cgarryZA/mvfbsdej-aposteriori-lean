/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.WellPosedness.System.Restart
import MVFBSDEJ.WellPosedness.Existence.CoeffBorel
import MVFBSDEJ.WellPosedness.Existence.OriginBound
import MVFBSDEJ.WellPosedness.System.Stability

/-!
# Comparison with a solution held on an initial interval

Let `Θ` solve (1.1) with coefficients `C` on `[0, T]`, let `0 ≤ δ ≤ T`, and let `Θ'` solve on
`[0, T - δ]` the system restarted at `δ`, from the initial datum `X_0` of `Θ`. The process `Θ⁰` held
at `(X'_0, Y'_0, 0, 0)` on `[0, δ)` and equal to `Θ'(· - δ)` from `δ` on solves on `[0, T]` the
system whose coefficients vanish before `δ` and are those of `C` from `δ` on. The coefficient
differences of the two systems along `Θ⁰` live on `[0, δ)`, where `Θ⁰` is constant in time, so the
stability estimate gives

`‖Θ - Θ⁰‖² ≤ C_stab δ (20 L² (𝔼|X'_0|² + 𝔼|Y'_0|²) + 2 B)`,

with `B` a bound of the squared origin values of the coefficients.

## Main statements

* `Solves.supSize_sub_hold_le` — the comparison.
-/

open MeasureTheory Filter MVFBSDEJ.Law
open scoped ENNReal NNReal

namespace MVFBSDEJ.WellPosedness.System

open MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.WellPosedness.Stability
open MVFBSDEJ.WellPosedness.Existence LevyStochCalc LevyStochCalc.Probability

universe u v w

section Energy

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {P : Measure Ω}
  {ν : Measure E} {T δ : ℝ}

private theorem setLIntegral_Icc_le {F K : ℝ → ℝ≥0∞} (h1 : ∀ s, s < δ → F s = K s)
    (h2 : ∀ s, δ ≤ s → F s = 0) :
    ∫⁻ s in Set.Icc (0 : ℝ) T, F s ≤ ∫⁻ s in Set.Icc (0 : ℝ) δ, K s := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_mono fun s => ?_
  by_cases hs : s ∈ Set.Icc (0 : ℝ) T
  · rw [Set.indicator_of_mem hs]
    rcases lt_or_ge s δ with h | h
    · rw [Set.indicator_of_mem (show s ∈ Set.Icc (0 : ℝ) δ from ⟨hs.1, h.le⟩), h1 s h]
    · rw [h2 s h]
      exact zero_le
  · rw [Set.indicator_of_notMem hs]
    exact zero_le

/-- The energy on `[0, T]` of an integrand vanishing from `δ` on is at most the energy on `[0, δ]`
of an integrand equal to it before `δ`. -/
theorem energy_le_of_eq_of_vanishing {H K : Ω → ℝ → ℝ} (h1 : ∀ ω s, s < δ → H ω s = K ω s)
    (h2 : ∀ ω s, δ ≤ s → H ω s = 0) : Brownian.Ito.energy P T H ≤ Brownian.Ito.energy P δ K :=
  lintegral_mono fun ω => setLIntegral_Icc_le (fun s hs => by rw [h1 ω s hs])
    fun s hs => by rw [h2 ω s hs]; simp

/-- The marked energy on `[0, T]` of an integrand vanishing at almost every time from `δ` on is at
most the marked energy on `[0, δ]` of an integrand equal to it before `δ`. -/
theorem markedEnergy_le_of_eq_of_vanishing [SFinite P] [SFinite ν] {H K : Ω → ℝ → E → ℝ}
    (hH : Measurable fun p : Ω × ℝ × E => H p.1 p.2.1 p.2.2)
    (h1 : ∀ ω s e, s < δ → H ω s e = K ω s e)
    (h2 : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), δ ≤ s → ∀ᵐ ω ∂P, ∀ᵐ e ∂ν, H ω s e = 0) :
    Poisson.Compensated.markedEnergy P ν T H ≤ Poisson.Compensated.markedEnergy P ν δ K := by
  have hF : Measurable fun p : Ω × ℝ => ∫⁻ e, (‖H p.1 p.2 e‖₊ : ℝ≥0∞) ^ 2 ∂ν :=
    ((hH.nnnorm.coe_nnreal_ennreal.pow_const 2).comp
      MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
  have hS : MeasurableSet {p : Ω × ℝ | p.2 < δ} := measurableSet_lt measurable_snd measurable_const
  have hcut : Poisson.Compensated.markedEnergy P ν T H
      = ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, {p : Ω × ℝ | p.2 < δ}.indicator
          (fun p => ∫⁻ e, (‖H p.1 p.2 e‖₊ : ℝ≥0∞) ^ 2 ∂ν) (ω, s) ∂volume ∂P := by
    rw [Poisson.Compensated.markedEnergy, lintegral_lintegral_swap hF.aemeasurable,
      lintegral_lintegral_swap (f := fun ω s => {p : Ω × ℝ | p.2 < δ}.indicator
        (fun p => ∫⁻ e, (‖H p.1 p.2 e‖₊ : ℝ≥0∞) ^ 2 ∂ν) (ω, s)) (hF.indicator hS).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [h2] with s hs
    rcases lt_or_ge s δ with h | h
    · refine lintegral_congr fun ω => ?_
      rw [Set.indicator_of_mem (show (ω, s) ∈ {p : Ω × ℝ | p.2 < δ} from h)]
    · refine lintegral_congr_ae ?_
      filter_upwards [hs h] with ω hω
      rw [Set.indicator_of_notMem (show (ω, s) ∉ {p : Ω × ℝ | p.2 < δ} from not_lt.2 h)]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hω] with e he
      rw [he]
      simp
  rw [hcut]
  refine lintegral_mono fun ω => setLIntegral_Icc_le (fun s hs => ?_) fun s hs => ?_
  · rw [Set.indicator_of_mem (show (ω, s) ∈ {p : Ω × ℝ | p.2 < δ} from hs)]
    exact lintegral_congr fun e => by rw [h1 ω s e hs]
  · exact Set.indicator_of_notMem (show (ω, s) ∉ {p : Ω × ℝ | p.2 < δ} from not_lt.2 hs) _

private theorem ae_lt_Icc (δ : ℝ) : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) δ)), r < δ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne volume δ)]
    with r hr hrt using lt_of_le_of_ne hr.2 hrt

end Energy

section Horizon

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ} {T δ : ℝ}

/-- A coefficient with a measurable cut-off to `[0, T]` has one to every shorter horizon. -/
theorem measurable_cutoff_mono {F : Type*} [MeasurableSpace F] [Zero F]
    {ψ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → F}
    (hψ : Measurable fun p : ℝ × TupleH ν n m d × P2 (TupleH ν n m d) =>
      (Set.Icc (0 : ℝ) T).indicator (fun t => ψ t p.2.1 p.2.2) p.1) (hδT : δ ≤ T) :
    Measurable fun p : ℝ × TupleH ν n m d × P2 (TupleH ν n m d) =>
      (Set.Icc (0 : ℝ) δ).indicator (fun t => ψ t p.2.1 p.2.2) p.1 := by
  have hS : MeasurableSet {p : ℝ × TupleH ν n m d × P2 (TupleH ν n m d) |
      p.1 ∈ Set.Icc (0 : ℝ) δ} := measurable_fst measurableSet_Icc
  convert hψ.indicator hS using 1
  funext p
  by_cases hp : p.1 ∈ Set.Icc (0 : ℝ) δ
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (s := {p : ℝ × TupleH ν n m d ×
      P2 (TupleH ν n m d) | p.1 ∈ Set.Icc (0 : ℝ) δ}) hp,
      Set.indicator_of_mem (show p.1 ∈ Set.Icc (0 : ℝ) T from ⟨hp.1, hp.2.trans hδT⟩)]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (s := {p : ℝ × TupleH ν n m d ×
      P2 (TupleH ν n m d) | p.1 ∈ Set.Icc (0 : ℝ) δ}) hp]

/-- The joint measurability (2.3) of the coefficients passes to shorter horizons. -/
theorem _root_.MVFBSDEJ.WellPosedness.Existence.CoeffBorel.mono_horizon {C : Coeffs ν n m d}
    (hC : CoeffBorel T C) (hδT : δ ≤ T) : CoeffBorel δ C :=
  ⟨measurable_cutoff_mono hC.b_meas hδT, measurable_cutoff_mono hC.σ_meas hδT,
    measurable_cutoff_mono hC.h_meas hδT, measurable_cutoff_mono hC.f_meas hδT⟩

end Horizon

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {ℱ 𝒦 : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T δ : ℝ} {hδ : 0 ≤ δ}
  {h𝒦W : ∀ j : Fin d, Brownian.IsBrownianFiltration ((D.shift δ hδ).W.W j) 𝒦}
  {h𝒦N : Poisson.IsPoissonFiltration (D.shift δ hδ).N 𝒦} {C : Coeffs ν n m d}
  {ξ₀ : Fin n → Ω → ℝ} {X X' : Fin n → ℝ → Ω → ℝ} {Y Y' : Fin m → ℝ → Ω → ℝ}
  {Z Z' : Fin m → ℝ → Ω → Fin d → ℝ} {U U' : Fin m → ℝ → Ω → E → ℝ}
  {γ γ' : Fin n → ℝ → Ω → E → ℝ} {L cG α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {B : ℝ≥0∞}

/-- **Comparison with a solution held on `[0, δ)`.** Let `(X, Y, Z, U)` solve (1.1) with
coefficients `C` on `[0, T]`, under the hypotheses of the stability estimate, let `0 ≤ δ ≤ T`, and
let `(X', Y', Z', U')` solve on `[0, T - δ]` the restarted system with coefficients `C(δ + ·)` and
initial datum `X_0`, for the driver restarted at `δ` over a filtration contained in the restarted
one, with `X'_0` and `Y'_0` measurable at every time of `ℱ`. If the squared origin values of `C` are
at most `B` on `[0, T]`, the solution differs from `(X', Y', Z', U')` delayed by `δ` and held at
`(X'_0, Y'_0, 0, 0)` on `[0, δ)` by at most
`C_stab δ (20 L² (𝔼|X'_0|² + 𝔼|Y'_0|²) + 2 B)` in squared norm. -/
theorem Solves.supSize_sub_hold_le (h : Solves D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (hδT : δ ≤ T)
    (h' : Solves (D.shift δ hδ) 𝒦 h𝒦W h𝒦N (T - δ) (C.shift δ) (fun i => X i 0) X' Y' Z' U' γ')
    (hle : ∀ t, 𝒦 t ≤ shiftFiltration ℱ δ t) (hX0 : ∀ i t, Measurable[ℱ t] (X' i 0))
    (hY0 : ∀ k t, Measurable[ℱ t] (Y' k 0)) (hC : CoeffBorel T C)
    (hg : ∀ ρ, Measurable fun x => C.g x ρ)
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    (hL : DiagonalLipschitz ℱ P T L C) (hLT : TerminalLipschitz ℱ P T L C.g) (hcG : 0 ≤ cG)
    (hGf : n ≤ m → GCoerciveForward (GX G) cG) (hGb : m ≤ n → GCoerciveBackward (GX G) cG)
    (hconst : Constants n m α β₁ β₂) (hM : DiagonalMonotone ℱ P T G β₁ β₂ C)
    (hMT : TerminalMonotone ℱ P T G α C.g) (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, originSq C t ≤ B) :
    supSize P ν T (fun i t ω => X i t ω - holdState δ X' i t ω)
        (fun k t ω => Y k t ω - holdState δ Y' k t ω)
        (fun k t ω j => Z k t ω j - holdMart δ Z' k t ω j)
        (fun k t ω e => U k t ω e - holdMark δ U' k t ω e)
      ≤ ENNReal.ofReal (aprioriConst T (10 * L ^ 2) (4 * L ^ 2) ‖GX G‖ cG α β₁ β₂ 1)
        * (ENNReal.ofReal δ * (ENNReal.ofReal (20 * L ^ 2)
            * (∫⁻ ω, esq (fun i => X' i 0 ω) ∂P + ∫⁻ ω, esq (fun k => Y' k 0 ω) ∂P) + 2 * B)) := by
  have hH := h'.hold hle hX0 hY0 (sub_nonneg.2 hδT) hℱW hℱN
  rw [add_sub_cancel] at hH
  have hΘ := hH.progTuple
  refine (h.supSize_sub_le hH (hC.crossEval hΘ) hg hg 𝒲 hℱ0 hnull hT hL hLT hcG hGf hGb hconst hM
    hMT).trans (mul_le_mul_right ?_ _)
  set X₂ := holdState δ X'
  set Y₂ := holdState δ Y'
  set Z₂ := holdMart δ Z'
  set U₂ := holdMark δ U'
  set C₂ := (C.shift δ).hold δ with hC₂
  -- the initial and terminal differences vanish
  have hξ : ∫⁻ ω, esq (fun i => ξ₀ i ω - X i 0 ω) ∂P = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_all_iff.2 fun i => (h.linearFSDEJ i).initial_ae_eq hT.le] with ω hω
    simp [esq, hω]
  have hgT : ∫⁻ ω, esq (fun k => terminalVal P T C X₂ k ω - terminalVal P T C₂ X₂ k ω) ∂P = 0 := by
    have : ∀ k ω, terminalVal P T C₂ X₂ k ω = terminalVal P T C X₂ k ω := fun _ _ => rfl
    simp [esq, this]
  -- the coefficients of the two systems agree from `δ` on
  have hshift : ∀ {s : ℝ}, δ + (s - δ) = s := fun {s} => add_sub_cancel δ s
  have hIcc : ∀ {s : ℝ}, s < δ → (s ∈ Set.Icc (0 : ℝ) T ↔ s ∈ Set.Icc (0 : ℝ) δ) := fun hs =>
    ⟨fun h => ⟨h.1, hs.le⟩, fun h => ⟨h.1, hs.le.trans hδT⟩⟩
  have hbE : ∀ i, Brownian.Ito.energy P T (fun ω s =>
      driftProc P T C X₂ Y₂ Z₂ U₂ i ω s - driftProc P T C₂ X₂ Y₂ Z₂ U₂ i ω s)
      ≤ Brownian.Ito.energy P δ (driftProc P δ C X₂ Y₂ Z₂ U₂ i) := fun i => by
    refine energy_le_of_eq_of_vanishing (fun ω s hs => ?_) fun ω s hs => ?_
    · simp only [driftProc, Set.indicator_apply, hIcc hs, hC₂, Coeffs.hold, if_neg (not_le.2 hs)]
      split_ifs <;> simp
    · simp only [driftProc, Set.indicator_apply, hC₂, Coeffs.hold, Coeffs.shift, if_pos hs, hshift,
        sub_self]
  have hσE : ∀ i j, Brownian.Ito.energy P T (fun ω s =>
      diffusionProc P T C X₂ Y₂ Z₂ U₂ i s ω j - diffusionProc P T C₂ X₂ Y₂ Z₂ U₂ i s ω j)
      ≤ Brownian.Ito.energy P δ (fun ω s => diffusionProc P δ C X₂ Y₂ Z₂ U₂ i s ω j) :=
    fun i j => by
    refine energy_le_of_eq_of_vanishing (fun ω s hs => ?_) fun ω s hs => ?_
    · simp only [diffusionProc, Set.indicator_apply, hIcc hs, hC₂, Coeffs.hold,
        if_neg (not_le.2 hs)]
      split_ifs <;> simp
    · simp only [diffusionProc, Set.indicator_apply, hC₂, Coeffs.hold, Coeffs.shift, if_pos hs,
        hshift, sub_self]
  have hfE : ∀ k, Brownian.Ito.energy P T (fun ω s =>
      driverProc P T C X₂ Y₂ Z₂ U₂ k ω s - driverProc P T C₂ X₂ Y₂ Z₂ U₂ k ω s)
      ≤ Brownian.Ito.energy P δ (driverProc P δ C X₂ Y₂ Z₂ U₂ k) := fun k => by
    refine energy_le_of_eq_of_vanishing (fun ω s hs => ?_) fun ω s hs => ?_
    · simp only [driverProc, Set.indicator_apply, hIcc hs, hC₂, Coeffs.hold, if_neg (not_le.2 hs)]
      split_ifs <;> simp
    · simp only [driverProc, Set.indicator_apply, hC₂, Coeffs.hold, Coeffs.shift, if_pos hs, hshift,
        sub_self]
  set γ₂ : Fin n → ℝ → Ω → E → ℝ := fun i r ω e =>
    (Set.Ici δ).indicator (fun r => γ' i (r - δ) ω e) r with hγ₂
  have hhE : ∀ i, Poisson.Compensated.markedEnergy P ν T (fun ω s e =>
      jumpProc T (coeffJump P T C X₂ Y₂ Z₂ U₂) i s ω e - jumpProc T γ₂ i s ω e)
      ≤ Poisson.Compensated.markedEnergy P ν δ
        (fun ω s e => jumpProc δ (coeffJump P δ C X₂ Y₂ Z₂ U₂) i s ω e) := fun i => by
    refine markedEnergy_le_of_eq_of_vanishing
      (((hC.crossEval hΘ).h_meas i).sub (hH.linearFSDEJ i).γ_meas) (fun ω s e hs => ?_) ?_
    · simp only [coeffJump, Set.indicator_apply, hIcc hs, jumpProc, hγ₂, Set.mem_Ici,
        if_neg (not_le.2 hs), ite_self, sub_zero]
    · filter_upwards [hH.jump_rep, ae_restrict_mem measurableSet_Icc] with s hs hsT hδs
      filter_upwards [hs] with ω hω
      filter_upwards [hω, coeffJump_ae_eq (P := P) (C := C) (X := X₂) (Y := Y₂) (Z := Z₂) (U := U₂)
        hsT ω] with e h1 h2
      have h3 : C₂.h s (tupleAt ν X₂ Y₂ Z₂ U₂ s ω) (lawP2 P (tupleAt ν X₂ Y₂ Z₂ U₂ s))
          = C.h s (tupleAt ν X₂ Y₂ Z₂ U₂ s ω) (lawP2 P (tupleAt ν X₂ Y₂ Z₂ U₂ s)) := by
        simp only [hC₂, Coeffs.hold, Coeffs.shift, if_pos hδs, hshift]
      rw [h3, ← h2] at h1
      have h4 := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h1
      simp only at h4
      simp only [jumpProc, Set.indicator_of_mem hsT]
      exact sub_eq_zero.2 h4.symm
  -- the growth bound on `[0, δ]`
  have hΘδ : ProgTuple ℱ P ν δ X₂ Y₂ Z₂ U₂ :=
    { hΘ with
      Z_sq := fun k j => ((lintegral_mono fun ω => lintegral_mono_set
        (Set.Icc_subset_Icc_right hδT)).trans_lt (hΘ.Z_sq k j).lt_top).ne
      U_sq := fun k => ((lintegral_mono fun ω => lintegral_mono_set
        (Set.Icc_subset_Icc_right hδT)).trans_lt (hΘ.U_sq k).lt_top).ne }
  have hCδ : CoeffBorel δ C := hC.mono_horizon hδT
  have hLδ : DiagonalLipschitz ℱ P δ L C :=
    ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right hδT) hL
  have hconstE : ∀ {q : ℕ} (V : Fin q → ℝ → Ω → ℝ) (i : Fin q),
      Brownian.Ito.energy P δ (fun ω s => holdState δ V i s ω)
        = ENNReal.ofReal δ * ∫⁻ ω, (‖V i 0 ω‖₊ : ℝ≥0∞) ^ 2 ∂P := by
    intro q V i
    rw [Brownian.Ito.energy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => (‖V i 0 ω‖₊ : ℝ≥0∞) ^ 2)
      fun s hs => by simp only [holdState_of_ge V hs.2]]
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]
  have hXe : ∀ i, Brownian.Ito.energy P δ (fun ω s => X₂ i s ω) ≠ ⊤ := fun i => by
    rw [hconstE X' i]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_enorm_sq_lt_top
      ((h'.linearFSDEJ i).memLp ⟨le_rfl, sub_nonneg.2 hδT⟩)).ne
  have hYe : ∀ k, Brownian.Ito.energy P δ (fun ω s => Y₂ k s ω) ≠ ⊤ := fun k => by
    rw [hconstE Y' k]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_enorm_sq_lt_top
      ((h'.linearBSDEJ k).memLp_initial (sub_nonneg.2 hδT))).ne
  have hZ0 : ∀ k j, Brownian.Ito.energy P δ (fun ω s => Z₂ k s ω j) = 0 := fun k j => by
    refine (lintegral_congr fun ω => ?_).trans lintegral_zero
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_lt_Icc δ] with s hs
    have : Z₂ k s ω = 0 := (h'.linearBSDEJ k).Z_vanish ω _ fun h0 => by linarith [h0.1]
    simp [this]
  have hU0 : ∀ k, Poisson.Compensated.markedEnergy P ν δ (fun ω s e => U₂ k s ω e) = 0 :=
    fun k => by
    refine (lintegral_congr fun ω => ?_).trans lintegral_zero
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_lt_Icc δ] with s hs
    have : ∀ e, U₂ k s ω e = 0 := fun e =>
      (h'.linearBSDEJ k).U_vanish ω _ e fun h0 => by linarith [h0.1]
    simp [this]
  have hgrow := hΘδ.coeffEnergy_le hXe hYe (hCδ.crossEval hΘδ) hLδ
  have horig : ∫⁻ s in Set.Icc (0 : ℝ) δ, originSq C s ≤ ENNReal.ofReal δ * B := by
    refine (setLIntegral_mono' measurableSet_Icc fun s hs =>
      hB s ⟨hs.1, hs.2.trans hδT⟩).trans ?_
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]
  unfold dataSize
  rw [hξ, hgT, zero_add, zero_add]
  calc _ ≤ _ := add_le_add (add_le_add (add_le_add (Finset.sum_le_sum fun i _ => hbE i)
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hσE i j))
        (Finset.sum_le_sum fun i _ => hhE i)) (Finset.sum_le_sum fun k _ => hfE k)
    _ ≤ _ := hgrow
    _ ≤ ENNReal.ofReal (20 * L ^ 2) * (ENNReal.ofReal δ * ∫⁻ ω, esq (fun i => X' i 0 ω) ∂P
          + ENNReal.ofReal δ * ∫⁻ ω, esq (fun k => Y' k 0 ω) ∂P)
          + 2 * (ENNReal.ofReal δ * B) := by
        simp only [hZ0, hU0, Finset.sum_const_zero, add_zero]
        refine add_le_add (mul_le_mul_right (add_le_add ?_ ?_) _) (mul_le_mul_right horig _)
        · rw [Finset.sum_congr rfl fun i _ => hconstE X' i, ← Finset.mul_sum]
          exact mul_le_mul_right (le_lintegral_finsetSum _ _) _
        · rw [Finset.sum_congr rfl fun k _ => hconstE Y' k, ← Finset.mul_sum]
          exact mul_le_mul_right (le_lintegral_finsetSum _ _) _
    _ = _ := by ring

end MVFBSDEJ.WellPosedness.System
