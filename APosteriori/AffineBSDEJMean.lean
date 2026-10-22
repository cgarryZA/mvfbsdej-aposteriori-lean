/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkFeedbackLinear
import MVFBSDEJ.WellPosedness.BrownianPoisson.Estimate
import MVFBSDEJ.WellPosedness.BrownianPoisson.SupBound

/-!
# Linear backward equations with affine drifts have deterministic solutions

Let `(Y_k, Z_k, U_k)`, `k < m`, solve the linear backward equations with jumps

`Y_{k,t} = ξ_k + ∫_t^T φ_{k,s} ds − ∫_t^T Z_{k,s} dW_s − ∫_t^T ∫_E U_{k,s}(e) Ñ(ds, de)`

over a filtration whose null sets lie in its time-`0` field, whose right-continuation is constant
before `0` and which admits a cross witness. If the terminal values vanish and the drift is
bounded by the solution, `𝔼|φ_s|² ≤ c 𝔼|Y_s|²`, then the solution has zero energy, so its drift
has zero energy too, and the `S²` bound
`𝔼 sup_{t ≤ T} |Y_t|² ≤ 3 𝔼|Y_0|² + 3T 𝔼 ∫_0^T |φ|² + 12 𝔼 ∫_0^T (|Z|² + ‖U‖²) = 0`
makes `Y` vanish on `[0, T]` almost surely.

For deterministic terminal values `ξ_k = c_k` and a drift affine in the solution with
deterministic bounded coefficients, `φ_{k,s} = ∑_j L_{kj}(s) Y_{j,s} + κ_k(s)`, the centred
solution `Y − 𝔼 Y` is of the first kind (`LinearBSDEJ.exists_centred_of_affine`). Hence the
solution is deterministic: almost surely `Y_{k,t} = 𝔼 Y_{k,t}` for every `t ∈ [0, T]`.

## Main statements

* `LinearBSDEJ.memLp_of_mem_Icc` — a solution is square integrable at every time of `[0, T]`.
* `LinearBSDEJ.ae_forall_eq_zero_of_rate` — zero terminal values and a drift bounded by the
  solution make the solution vanish on `[0, T]`.
* `LinearBSDEJ.ae_forall_eq_integral_of_affine` — deterministic terminal values and affine
  drifts with deterministic bounded coefficients make the solution deterministic on `[0, T]`.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace APosteriori.WellPosedness.BrownianPoisson.LinearBSDEJ
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.BrownianPoisson APosteriori.WellPosedness.BrownianPoisson
        MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ
            APosteriori.WellPosedness.BrownianPoisson.LinearBSDEJ

open LevyStochCalc.BSDEJ.Solves LevyStochCalc MVFBSDEJ.WellPosedness.Stability
    APosteriori.WellPosedness.Stability

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d m : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T : ℝ}
  {ξ : Fin m → Ω → ℝ} {φ : Fin m → Ω → ℝ → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}

/-- **A solution of the linear backward equation is square integrable at every time** of
`[0, T]`, over a filtration whose null sets lie in its time-`0` field, whose right-continuation
is constant before `0` and which admits a cross witness. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.memLp_of_mem_Icc {ξ' : Ω → ℝ}
    {φ' : Ω → ℝ → ℝ}
    {Y' : ℝ → Ω → ℝ} {Z' : ℝ → Ω → Fin d → ℝ} {U' : ℝ → Ω → E → ℝ}
    (h : LinearBSDEJ D ℱ hℱW hℱN T ξ' φ' Y' Z' U') (𝒲 : D.CrossWitness ℱ)
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) : MemLp (Y' t) 2 P :=
  Brownian.Ito.memLp_two_of_lintegral_sq_lt_top
    ((h.Y_adapted t).mono (ℱ.le t) le_rfl).aestronglyMeasurable
    (lt_of_le_of_lt (lintegral_mono fun ω => le_iSup₂
      (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) => (‖Y' t ω‖₊ : ℝ≥0∞) ^ 2) t ht)
      (h.lintegral_biSup_sq_lt_top 𝒲 hℱ0 hnull hT))

/-- **Zero terminal values and a drift bounded by the solution make the solution vanish.** Let
`(Y_k, Z_k, U_k)` solve the linear backward equation with terminal value `ξ_k = 0` almost surely
and drift `φ_k`, over a filtration whose null sets lie in its time-`0` field, whose
right-continuation is constant before `0` and which admits a cross witness. If at almost every
time `𝔼|φ_s|² ≤ c 𝔼|Y_s|²`, then almost surely `Y_{k,t} = 0` for every `t ∈ [0, T]`. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.ae_forall_eq_zero_of_rate
    (hY : ∀ k, LinearBSDEJ D ℱ hℱW hℱN T (ξ k) (φ k) (Y k) (Z k) (U k))
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    (hξ : ∀ k, ξ k =ᵐ[P] 0) {c : ℝ} (hc : 0 ≤ c)
    (hrate : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      sampleEnergy P φ s ≤ ENNReal.ofReal c * sampleEnergy P (fun k ω s => Y k s ω) s) :
    ∀ k, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, Y k t ω = 0 := by
  obtain ⟨hY0, hYe, hZ, hU⟩ := LinearBSDEJ.energy_eq_zero_of_rate hY 𝒲 hT hξ hc hrate
  have hYm : ∀ k, Measurable (Function.uncurry fun ω s => Y k s ω) := fun k =>
    (hY k).measurable_uncurry.comp measurable_swap
  -- the drift has zero energy
  have hφ : ∑ k, Brownian.Ito.energy P T (φ k) = 0 := by
    rw [← lintegral_sampleEnergy (fun k => (hY k).φ_meas) T]
    refine le_antisymm ?_ zero_le
    calc ∫⁻ s in Set.Icc (0 : ℝ) T, sampleEnergy P φ s
        ≤ ∫⁻ s in Set.Icc (0 : ℝ) T,
          ENNReal.ofReal c * sampleEnergy P (fun k ω s => Y k s ω) s := lintegral_mono_ae hrate
      _ = ENNReal.ofReal c * ∑ k, Brownian.Ito.energy P T (fun ω s => Y k s ω) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sampleEnergy hYm T]
      _ = 0 := by simp [hYe]
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies] at hφ
  intro k
  -- the initial value vanishes
  have hk0 : ∫⁻ ω, (‖Y k 0 ω‖₊ : ℝ≥0∞) ^ 2 ∂P = 0 := by
    refine le_antisymm (hY0 ▸ lintegral_mono fun ω => ?_) zero_le
    exact Finset.single_le_sum (f := fun j => (‖Y j 0 ω‖₊ : ℝ≥0∞) ^ 2)
      (fun _ _ => zero_le) (Finset.mem_univ k)
  -- the `S²` bound
  have hsup : ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y k t ω‖₊ : ℝ≥0∞) ^ 2) ∂P = 0 := by
    refine le_antisymm ((hY k).lintegral_biSup_sq_le 𝒲 hℱ0 hnull hT |>.trans ?_) zero_le
    simp [hk0, hφ k, hZ k, hU k]
  have hmeas := measurable_biSup_sq_of_rightContinuous hT.le
    (fun t => ((hY k).Y_adapted t).mono (ℱ.le t) le_rfl) (hY k).Y_rightCont
  filter_upwards [(lintegral_eq_zero_iff hmeas).mp hsup] with ω hω t ht
  have hle := le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) => (‖Y k t ω‖₊ : ℝ≥0∞) ^ 2) t ht
  rw [hω, Pi.zero_apply] at hle
  simpa using hle

/-- **Deterministic terminal values and affine drifts give deterministic solutions.** Let
`(Y_k, Z_k, U_k)` solve the linear backward equation with terminal value `ξ_k = c_k` almost
surely and drift `φ_k`, over a filtration whose null sets lie in its time-`0` field, whose
right-continuation is constant before `0` and which admits a cross witness, for `T > 0`. If at
almost every time `s ∈ [0, T]`, almost surely, `φ_{k,s} = ∑_j L_{kj}(s) Y_{j,s} + κ_k(s)` with
deterministic `L(s)`, `κ(s)` and `|L_{kj}(s)| ≤ B` on `[0, T]`, then almost surely
`Y_{k,t} = 𝔼 Y_{k,t}` for every `t ∈ [0, T]`. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.ae_forall_eq_integral_of_affine
    (hY : ∀ k, LinearBSDEJ D ℱ hℱW hℱN T (ξ k) (φ k) (Y k) (Z k) (U k))
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    {c : Fin m → ℝ} (hξ : ∀ k, ξ k =ᵐ[P] fun _ => c k)
    {L : ℝ → Matrix (Fin m) (Fin m) ℝ} {κ : ℝ → Fin m → ℝ} {B : ℝ}
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k j, |L s k j| ≤ B)
    (hφ : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ᵐ ω ∂P,
      ∀ k, φ k ω s = ∑ j, L s k j * Y j s ω + κ s k) :
    ∀ k, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, Y k t ω = ∫ ω', Y k t ω' ∂P := by
  obtain ⟨v, ψ, hmean, hW, hrate⟩ := LinearBSDEJ.exists_centred_of_affine hY 𝒲 hT hξ hL hφ
  have hξW : ∀ k, (fun ω => ξ k ω - c k) =ᵐ[P] 0 := fun k => by
    filter_upwards [hξ k] with ω hω
    simp [hω]
  have h0 := ae_forall_eq_zero_of_rate hW 𝒲 hℱ0 hnull hT hξW (by positivity) hrate
  intro k
  filter_upwards [h0 k] with ω hω t ht
  rw [hmean k t ht]
  exact sub_eq_zero.1 (hω t ht)

end APosteriori.WellPosedness.BrownianPoisson.LinearBSDEJ
