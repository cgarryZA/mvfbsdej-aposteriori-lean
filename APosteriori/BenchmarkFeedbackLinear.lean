/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.MulDeterministic
import MVFBSDEJ.WellPosedness.BrownianPoisson.Example
import MVFBSDEJ.WellPosedness.Remarks.LinearMean
import MVFBSDEJ.WellPosedness.Stability.BackwardEnergy
import APosteriori.WellPosedness.System.Tuple
import APosteriori.WellPosedness.Stability.ForcingYoung
import APosteriori.Law.Triangle

/-!
# Linear backward equations with deterministic terminal values and affine drifts

Let `(Y_k, Z_k, U_k)`, `k < m`, solve the linear backward equations with jumps

`Y_{k,t} = ξ_k + ∫_t^T φ_{k,s} ds − ∫_t^T Z_{k,s} dW_s − ∫_t^T ∫_E U_{k,s}(e) Ñ(ds, de)`

with deterministic terminal values `ξ_k = c_k` and drifts that are affine in `Y` with
deterministic coefficients, `φ_{k,s} = ∑_j L_{kj}(s) Y_{j,s} + κ_k(s)`, the matrices `L(s)`
bounded on `[0, T]`. Then the integrands vanish: `Z = 0` and `U = 0` in `L²(Ω × [0, T])`.

The means `v_k(t) = 𝔼 Y_{k,t}` solve `v_k(t) = c_k + ∫_t^T ψ_k`, with `ψ_k(s) = 𝔼 φ_{k,s}`,
because the stochastic integrals have mean zero; this deterministic process solves the linear
backward equation with zero integrands. The difference `Y − v` solves the linear backward
equation with terminal value `0`, drift `φ − ψ = L (Y − v)` and the integrands `Z`, `U`, so the
weighted backward energy bound with the rate `m² B²`, `B` a bound of the entries of `L`, gives
it zero energy.

The file also records the linear combinations used to build such a system from a solution of
the forward equation and deterministic weights: for solutions `X_i` of the linear forward
equation and weights `q_i` with continuous derivatives on `[0, T]`, `Y − ∑_i q_i X_i` solves the
linear backward equation, by the product rule for a deterministic weight.

## Main statements

* `LinearBSDEJ.zero`, `LinearBSDEJ.finsetSum` — the zero solution and finite sums of solutions.
* `LinearBSDEJ.sub_sum_mul` — `Y − ∑_i q_i X_i` for solutions `X_i` of the forward equation.
* `integral_setIntegral_comm` — Fubini for the drift integral.
* `LinearBSDEJ.integral_eq` — `𝔼 Y_t = 𝔼 ξ + ∫_t^T 𝔼 φ_s ds`.
* `linearBSDEJ_deterministic` — the deterministic solution `c + ∫_t^T ψ`.
* `LinearBSDEJ.energy_eq_zero_of_rate` — zero terminal values and a drift bounded by `Y` give
  zero solutions.
* `LinearBSDEJ.exists_centred_of_affine` — for an affine drift, `Y − 𝔼 Y` solves a linear
  backward equation with a drift bounded by `Y − 𝔼 Y`.
* `LinearBSDEJ.energy_eq_zero_of_affine` — deterministic terminal values and affine drifts
  with deterministic bounded coefficients give zero integrands.
* `ae_eq_zero_of_energy_eq_zero`, `ae_ae_eq_zero_of_markedEnergy_eq_zero` — integrands of zero
  energy vanish almost everywhere.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace APosteriori.WellPosedness.Stability
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.Stability APosteriori.WellPosedness.Stability

open LevyStochCalc.BSDEJ.Solves LevyStochCalc MVFBSDEJ.WellPosedness.BrownianPoisson
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T : ℝ}

/-! ### Deterministic solutions -/

/-- **A deterministic solution.** For `ψ` measurable, vanishing off `[0, T]` and square
integrable on `[0, T]`, the deterministic process `v(t) = c + ∫_t^T ψ`, with zero integrands,
solves the linear backward equation with terminal value `c` and drift `ψ`. -/
theorem linearBSDEJ_deterministic (hT : 0 ≤ T) (c : ℝ) {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    (hψv : ∀ s, s ∉ Set.Icc (0 : ℝ) T → ψ s = 0)
    (hψq : ∫⁻ s in Set.Icc (0 : ℝ) T, (‖ψ s‖₊ : ℝ≥0∞) ^ 2 ≠ ⊤) :
    LinearBSDEJ D ℱ hℱW hℱN T (fun _ => c) (fun _ s => ψ s) (fun t _ => c + ∫ s in t..T, ψ s)
      (fun _ _ => 0) (fun _ _ _ => 0) := by
  have hq : Brownian.Ito.energy P T (fun (_ : Ω) s => ψ s) ≠ ⊤ := by
    simpa [Brownian.Ito.energy] using hψq
  have hint : IntegrableOn ψ (Set.Icc 0 T) := by
    obtain ⟨ω, hω⟩ := (ae_mem_integrablePaths (P := P) (b := fun (_ : Ω) s => ψ s)
      (hψm.comp measurable_snd) hq).exists
    exact hω
  have hint' : Integrable ψ := hint.integrable_of_forall_notMem_eq_zero hψv
  have hcont : Continuous fun t => ∫ s in t..T, ψ s := by
    have h := (intervalIntegral.continuous_primitive (μ := volume)
      (fun _ _ => hint'.intervalIntegrable) T).neg
    refine h.congr fun t => ?_
    exact (intervalIntegral.integral_symm T t).symm
  refine
    { Z_meas := fun _ => measurable_const
      Z_prog := fun _ => Probability.progressivelyMeasurable_zero _
      Z_vanish := fun _ _ _ => rfl
      Z_sq := fun _ => by simp [Brownian.Ito.energy]
      U_meas := measurable_const
      U_prog := Poisson.Compensated.markedProgressivelyMeasurable_zero _
      U_vanish := fun _ _ _ _ => rfl
      U_sq := by simp [Poisson.Compensated.markedEnergy]
      φ_meas := hψm.comp measurable_snd
      φ_prog := fun t => by
        letI : MeasurableSpace Ω := ℱ t
        exact ((hψm.indicator measurableSet_Iic).comp measurable_snd).stronglyMeasurable
      φ_vanish := fun _ s hs => hψv s hs
      φ_sq := hq
      ξ_sq := memLp_const c
      Y_adapted := fun _ => measurable_const
      Y_rightCont := fun _ t =>
        ((continuous_const.add hcont).tendsto t).mono_left nhdsWithin_le_nhds
      eqn := ?_ }
  intro t ht
  have hN : ∀ r : ℝ, 0 ≤ r → Poisson.Compensated.stochasticIntegral D.N ℱ hℱN
      (fun _ _ _ => (0 : ℝ)) measurable_const
      (Poisson.Compensated.markedProgressivelyMeasurable_zero _) (fun _ _ => by simp) r
        =ᵐ[P] 0 := fun r hr =>
    Poisson.Compensated.stochasticIntegral_ae_zero_of_vanishing D.N hℱN _ _ _ _ hr
      fun _ _ _ _ => rfl
  have hW := multidimStochasticIntegral_zero_ae D.W ℱ hℱW (fun _ => measurable_const)
    (fun _ => Probability.progressivelyMeasurable_zero _) (fun _ _ _ => by simp)
  filter_upwards [hW T, hW t, hN T hT, hN t ht.1] with ω h1 h2 h3 h4
  simp only [Pi.zero_apply] at h1 h2 h3 h4
  rw [h1, h2, h3, h4, intervalIntegral.integral_of_le ht.2, integral_Icc_eq_integral_Ioc]
  ring

/-- **The zero solution** of the linear backward equation. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.zero
    (hT : 0 ≤ T) :
    LinearBSDEJ D ℱ hℱW hℱN T (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ _ => 0) := by
  simpa using linearBSDEJ_deterministic (D := D) (ℱ := ℱ) (hℱW := hℱW) (hℱN := hℱN) hT 0
    (ψ := fun _ => 0) measurable_const (fun _ _ => rfl) (by simp)

/-! ### Finite sums and weighted forward solutions -/

/-- **Finite sums of solutions of the linear backward equation are solutions**, with the summed
data. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.finsetSum
    {ι : Type*} (s : Finset ι) {ξ : ι → Ω → ℝ}
    {φ : ι → Ω → ℝ → ℝ} {Y : ι → ℝ → Ω → ℝ} {Z : ι → ℝ → Ω → Fin d → ℝ}
    {U : ι → ℝ → Ω → E → ℝ} (hT : 0 ≤ T)
    (h : ∀ i ∈ s, LinearBSDEJ D ℱ hℱW hℱN T (ξ i) (φ i) (Y i) (Z i) (U i)) :
    LinearBSDEJ D ℱ hℱW hℱN T (fun ω => ∑ i ∈ s, ξ i ω) (fun ω r => ∑ i ∈ s, φ i ω r)
      (fun t ω => ∑ i ∈ s, Y i t ω) (fun r ω j => ∑ i ∈ s, Z i r ω j)
      (fun r ω e => ∑ i ∈ s, U i r ω e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact LinearBSDEJ.zero hT
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **A solution of the backward equation minus weighted solutions of the forward equation.**
Let `(Y, Z, U)` solve the linear backward equation with terminal value `ξ` and drift `φ`, let
`X_i` solve the linear forward equation with drift `b_i`, diffusion vector `σ_i` and jump
integrand `γ_i`, and let `q_i` have continuous derivative `q'_i` on `[0, T]`. Then
`Y − ∑_i q_i X_i` solves the linear backward equation with terminal value
`ξ − ∑_i q_i(T) X_{i,T}`, drift `φ + ∑_i (q'_i X_i + q_i b_i)` on `[0, T]`, and integrands
`Z − ∑_i q_i σ_i`, `U − ∑_i q_i γ_i`, the weights read at the time clamped to `[0, T]`. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.sub_sum_mul
    {ι : Type*} [Fintype ι] {ξ : Ω → ℝ} {φ : Ω → ℝ → ℝ}
    {Y : ℝ → Ω → ℝ} {Z : ℝ → Ω → Fin d → ℝ} {U : ℝ → Ω → E → ℝ}
    (hY : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) {ξ₀ : ι → Ω → ℝ} {b : ι → Ω → ℝ → ℝ}
    {X : ι → ℝ → Ω → ℝ} {σ : ι → ℝ → Ω → Fin d → ℝ} {γ : ι → ℝ → Ω → E → ℝ}
    (hX : ∀ i, LinearFSDEJ D ℱ hℱW hℱN T (ξ₀ i) (b i) (X i) (σ i) (γ i)) (hT : 0 ≤ T)
    {q q' : ι → ℝ → ℝ}
    (hq : ∀ i, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (q i) (q' i t) (Set.Icc 0 T) t)
    (hq' : ∀ i, ContinuousOn (q' i) (Set.Icc 0 T)) :
    LinearBSDEJ D ℱ hℱW hℱN T (fun ω => ξ ω - ∑ i, q i T * X i T ω)
      (fun ω s => φ ω s
        + ∑ i, (Set.Icc 0 T).indicator (fun s => q' i s * X i s ω + q i s * b i ω s) s)
      (fun t ω => Y t ω - ∑ i, q i (clampTime T t) * X i t ω)
      (fun s ω j => Z s ω j - ∑ i, q i (clampTime T s) * σ i s ω j)
      (fun s ω e => U s ω e - ∑ i, q i (clampTime T s) * γ i s ω e) := by
  have hTT : clampTime T T = T := clampTime_of_mem ⟨hT, le_rfl⟩
  have hB : ∀ i ∈ (Finset.univ : Finset ι), LinearBSDEJ D ℱ hℱW hℱN T
      (fun ω => q i T * X i T ω)
      (fun ω s => -(Set.Icc 0 T).indicator (fun s => q' i s * X i s ω + q i s * b i ω s) s)
      (fun t ω => q i (clampTime T t) * X i t ω) (fun s ω j => q i (clampTime T s) * σ i s ω j)
      (fun s ω e => q i (clampTime T s) * γ i s ω e) := fun i _ => by
    have h := ((hX i).mul_deterministic hT (hq i) (hq' i)).linearBSDEJ hT
    simp only [hTT] at h
    exact h
  have h := hY.sub (LinearBSDEJ.finsetSum Finset.univ hT hB)
  simpa only [Finset.sum_neg_distrib, sub_neg_eq_add] using h

/-! ### Means -/

omit [IsProbabilityMeasure P] in
/-- **Fubini for the drift integral**: for a jointly measurable drift of finite energy on
`[0, T]` and `[a, b] ⊆ [0, T]`, `𝔼 ∫_a^b φ_s ds = ∫_a^b 𝔼 φ_s ds`. -/
theorem integral_setIntegral_comm [IsFiniteMeasure P] {φ : Ω → ℝ → ℝ}
    (hm : Measurable (Function.uncurry φ)) (hq : Brownian.Ito.energy P T φ ≠ ⊤) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ T) :
    ∫ ω, (∫ s in Set.Icc a b, φ ω s) ∂P = ∫ s in Set.Icc a b, ∫ ω, φ ω s ∂P := by
  have hL : MemLp (Function.uncurry φ) 2 (P.prod (volume.restrict (Set.Icc 0 T))) :=
    Brownian.Ito.memLp_of_energy_ne_top hm hq
  exact integral_integral_swap ((hL.integrable one_le_two).mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_mono (Set.Icc_subset_Icc ha hb) le_rfl)))

/-- **The mean of a solution of the linear backward equation**:
`𝔼 Y_t = 𝔼 ξ + ∫_t^T 𝔼 φ_s ds` for `t ∈ [0, T]`, the stochastic integrals having mean zero. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.integral_eq
    {ξ : Ω → ℝ} {φ : Ω → ℝ → ℝ} {Y : ℝ → Ω → ℝ}
    {Z : ℝ → Ω → Fin d → ℝ} {U : ℝ → Ω → E → ℝ} (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∫ ω, Y t ω ∂P = ∫ ω, ξ ω ∂P + ∫ s in Set.Icc t T, ∫ ω, φ ω s ∂P := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  set M := Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW Z h.Z_meas
    h.Z_prog (sq_int_global_of_vanishing h.Z_vanish h.Z_sq) with hMdef
  set J := Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U s ω' e) h.U_meas
    h.U_prog (marked_sq_int_global_of_vanishing h.U_vanish h.U_sq) with hJdef
  set A := fun ω => ∫ s in Set.Icc t T, φ ω s with hAdef
  have hM : ∀ r, Integrable (M r) P := fun r => (h.memLp_brownianIntegral r).integrable one_le_two
  have hJ : ∀ r, Integrable (J r) P := fun r => (Poisson.Compensated.stochasticIntegral_memLp
    D.N ℱ hℱN _ h.U_meas h.U_prog (marked_sq_int_global_of_vanishing h.U_vanish h.U_sq)
    r).integrable one_le_two
  have hM0 : ∀ r, 0 ≤ r → ∫ ω, M r ω ∂P = 0 := fun r hr =>
    integral_multidimStochasticIntegral_eq_zero _ _ _ _ _ _ hr
  have hJ0 : ∀ r, 0 ≤ r → ∫ ω, J r ω ∂P = 0 := fun r hr =>
    integral_compensatedStochasticIntegral_eq_zero _ _ _ _ _ _ hr
  have hA : Integrable A P :=
    (memLp_setIntegral_Icc_horizon h.φ_meas h.φ_sq ht).integrable one_le_two
  have hA' : ∫ ω, A ω ∂P = ∫ s in Set.Icc t T, ∫ ω, φ ω s ∂P :=
    integral_setIntegral_comm h.φ_meas h.φ_sq ht.1 le_rfl
  have hξ : Integrable ξ P := h.ξ_sq.integrable one_le_two
  have h1 : Integrable (fun ω => ξ ω + A ω) P := hξ.add hA
  have h2 : Integrable (fun ω => M T ω - M t ω) P := (hM T).sub (hM t)
  have h3 : Integrable (fun ω => J T ω - J t ω) P := (hJ T).sub (hJ t)
  have h4 : Integrable (fun ω => ξ ω + A ω - (M T ω - M t ω)) P := h1.sub h2
  have e : (fun ω => Y t ω) =ᵐ[P] fun ω => ξ ω + A ω - (M T ω - M t ω) - (J T ω - J t ω) := by
    filter_upwards [h.eqn t ht] with ω hω
    rw [hω]
  rw [integral_congr_ae e, integral_sub h4 h3, integral_sub h1 h2, integral_add hξ hA,
    integral_sub (hM T) (hM t), integral_sub (hJ T) (hJ t), hM0 T hT, hM0 t ht.1, hJ0 T hT,
    hJ0 t ht.1, hA']
  ring

/-! ### Zero energy -/

variable {m : ℕ}

/-- **Zero terminal values and a drift bounded by the solution give zero solutions.** Let
`(Y_k, Z_k, U_k)` solve the linear backward equation with terminal value `ξ_k = 0` almost surely
and drift `φ_k`, over a filtration with a cross witness. If at almost every time
`𝔼|φ_s|² ≤ c 𝔼|Y_s|²`, then `𝔼|Y_0|² = 0`, `𝔼 ∫_0^T |Y|² ds = 0`, `𝔼 ∫_0^T |Z|²_F ds = 0` and
`𝔼 ∫_0^T ‖U‖²_{L²(ν)} ds = 0`. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.energy_eq_zero_of_rate
    {ξ : Fin m → Ω → ℝ} {φ : Fin m → Ω → ℝ → ℝ}
    {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}
    (hY : ∀ k, LinearBSDEJ D ℱ hℱW hℱN T (ξ k) (φ k) (Y k) (Z k) (U k))
    (𝒲 : D.CrossWitness ℱ) (hT : 0 < T) (hξ : ∀ k, ξ k =ᵐ[P] 0) {c : ℝ} (hc : 0 ≤ c)
    (hrate : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      sampleEnergy P φ s ≤ ENNReal.ofReal c * sampleEnergy P (fun k ω s => Y k s ω) s) :
    ∫⁻ ω, esq (fun k => Y k 0 ω) ∂P = 0
      ∧ (∀ k, Brownian.Ito.energy P T (fun ω s => Y k s ω) = 0)
      ∧ (∀ k j, Brownian.Ito.energy P T (fun ω s => Z k s ω j) = 0)
      ∧ ∀ k, Poisson.Compensated.markedEnergy P ν T (fun ω s e => U k s ω e) = 0 := by
  have hb := backward_energy_le hY 𝒲 hT hc (G := fun _ => 0) measurable_const (by simp)
    (hrate.mono fun s hs => by
      refine hs.trans ?_
      rw [add_zero]
      gcongr
      rw [add_assoc]
      exact le_self_add)
  have hξ0 : ∫⁻ ω, esq (fun k => ξ k ω) ∂P = 0 := by
    have e : (fun ω => esq fun k => ξ k ω) =ᵐ[P] 0 := by
      filter_upwards [ae_all_iff.2 hξ] with ω hω
      simp [esq, hω]
    rw [lintegral_congr_ae e]
    simp
  rw [hξ0] at hb
  simp only [ENNReal.toReal_zero, lintegral_const, zero_mul, add_zero, mul_zero] at hb
  set S := ∑ k, Brownian.Ito.energy P T (fun ω s => Y k s ω)
    + ∑ k, ∑ j, Brownian.Ito.energy P T (fun ω s => Z k s ω j)
    + ∑ k, Poisson.Compensated.markedEnergy P ν T (fun ω s e => U k s ω e) with hS
  have hSf : S ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨ENNReal.sum_ne_top.2 fun k _ => ((hY k).energy_lt_top 𝒲 hT).ne,
      ENNReal.sum_ne_top.2 fun k _ => ENNReal.sum_ne_top.2 fun j _ => (hY k).Z_sq j⟩,
    ENNReal.sum_ne_top.2 fun k _ => (hY k).U_sq⟩
  have hS0 : S = 0 := by
    have h0 : S.toReal = 0 :=
      le_antisymm (by linarith [ENNReal.toReal_nonneg (a := ∫⁻ ω, esq (fun k => Y k 0 ω) ∂P)])
        ENNReal.toReal_nonneg
    rcases (ENNReal.toReal_eq_zero_iff S).1 h0 with h | h
    · exact h
    · exact absurd h hSf
  have hY0f : ∫⁻ ω, esq (fun k => Y k 0 ω) ∂P ≠ ⊤ := by
    change ∫⁻ ω, ∑ k, (‖Y k 0 ω‖₊ : ℝ≥0∞) ^ 2 ∂P ≠ ⊤
    rw [lintegral_finsetSum' _ fun k _ =>
      ((hY k).memLp_initial hT.le).1.aemeasurable.nnnorm.coe_nnreal_ennreal.pow_const 2]
    exact ENNReal.sum_ne_top.2 fun k _ =>
      (Ito.SecondMoment.lintegral_sq_lt_top_of_memLp_two ((hY k).memLp_initial hT.le)).ne
  have hY0 : ∫⁻ ω, esq (fun k => Y k 0 ω) ∂P = 0 := by
    have h0 : (∫⁻ ω, esq (fun k => Y k 0 ω) ∂P).toReal = 0 :=
      le_antisymm (by linarith [ENNReal.toReal_nonneg (a := S)]) ENNReal.toReal_nonneg
    rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h | h
    · exact h
    · exact absurd h hY0f
  rw [hS] at hS0
  simp only [add_eq_zero, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies] at hS0
  exact ⟨hY0, hS0.1.1, fun k j => hS0.1.2 k j, hS0.2⟩

/-- `(∑_j a_j w_j)² ≤ m B² ∑_j w_j²` for `|a_j| ≤ B`, by the Cauchy–Schwarz inequality. -/
theorem sum_mul_mul_self_le {a w : Fin m → ℝ} {B : ℝ} (ha : ∀ j, |a j| ≤ B) :
    (∑ j, a j * w j) * (∑ j, a j * w j) ≤ m * B ^ 2 * ∑ j, w j * w j := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a w
  have h2 : ∑ j, a j ^ 2 ≤ m * B ^ 2 := by
    calc ∑ j, a j ^ 2 ≤ ∑ _j : Fin m, B ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (ha j) 2
      _ = m * B ^ 2 := by simp
  have h3 : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  calc (∑ j, a j * w j) * (∑ j, a j * w j) = (∑ j, a j * w j) ^ 2 := by ring
    _ ≤ (∑ j, a j ^ 2) * ∑ j, w j ^ 2 := h1
    _ ≤ m * B ^ 2 * ∑ j, w j ^ 2 := mul_le_mul_of_nonneg_right h2 h3
    _ = m * B ^ 2 * ∑ j, w j * w j := by simp only [sq]

/-- `|∑_j a_j w_j|² ≤ m B² ∑_j |w_j|²` in `ℝ≥0∞`, for `|a_j| ≤ B`. -/
theorem sq_nnnorm_sum_mul_le {a w : Fin m → ℝ} {B : ℝ} (ha : ∀ j, |a j| ≤ B) :
    (‖∑ j, a j * w j‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (m * B ^ 2) * ∑ j, (‖w j‖₊ : ℝ≥0∞) ^ 2 := by
  simp only [sq_nnnorm_eq_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_self_nonneg (w j),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (sum_mul_mul_self_le ha)

/-- **The centred solution of a linear backward equation with an affine drift.** Let
`(Y_k, Z_k, U_k)` solve the linear backward equation with terminal value `ξ_k = c_k` almost
surely and drift `φ_k`, over a filtration with a cross witness, for `T > 0`. If at almost every
time `s ∈ [0, T]`, almost surely, `φ_{k,s} = ∑_j L_{kj}(s) Y_{j,s} + κ_k(s)` with deterministic
`L(s)`, `κ(s)` and `|L_{kj}(s)| ≤ B` on `[0, T]`, then there are deterministic `v_k` and `ψ_k`
with `v_k(t) = 𝔼 Y_{k,t}` on `[0, T]` such that `(Y_k − v_k, Z_k, U_k)` solves the linear backward
equation with terminal value `ξ_k − c_k` and drift `φ_k − ψ_k`, and at almost every time
`𝔼|φ_s − ψ_s|² ≤ m² B² 𝔼|Y_s − v_s|²`. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.exists_centred_of_affine
    {ξ : Fin m → Ω → ℝ} {φ : Fin m → Ω → ℝ → ℝ}
    {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}
    (hY : ∀ k, LinearBSDEJ D ℱ hℱW hℱN T (ξ k) (φ k) (Y k) (Z k) (U k))
    (𝒲 : D.CrossWitness ℱ) (hT : 0 < T) {c : Fin m → ℝ} (hξ : ∀ k, ξ k =ᵐ[P] fun _ => c k)
    {L : ℝ → Matrix (Fin m) (Fin m) ℝ} {κ : ℝ → Fin m → ℝ} {B : ℝ}
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k j, |L s k j| ≤ B)
    (hφ : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ᵐ ω ∂P,
      ∀ k, φ k ω s = ∑ j, L s k j * Y j s ω + κ s k) :
    ∃ v ψ : Fin m → ℝ → ℝ, (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) T, ∫ ω, Y k t ω ∂P = v k t)
      ∧ (∀ k, LinearBSDEJ D ℱ hℱW hℱN T (fun ω => ξ k ω - c k) (fun ω s => φ k ω s - ψ k s)
        (fun t ω => Y k t ω - v k t) (Z k) (U k))
      ∧ ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        sampleEnergy P (fun k ω s => φ k ω s - ψ k s) s
          ≤ ENNReal.ofReal ((m : ℝ) * ((m : ℝ) * B ^ 2))
            * sampleEnergy P (fun k ω s => Y k s ω - v k s) s := by
  -- the mean drift `ψ_k(s) = 𝔼 φ_{k,s}`
  set ψ : Fin m → ℝ → ℝ := fun k s => ∫ ω, φ k ω s ∂P with hψ
  have hψm : ∀ k, Measurable (ψ k) := fun k =>
    ((hY k).φ_meas.stronglyMeasurable.integral_prod_left (μ := P)).measurable
  have hψv : ∀ k s, s ∉ Set.Icc (0 : ℝ) T → ψ k s = 0 := fun k s hs => by
    simp only [hψ, (hY k).φ_vanish _ s hs, integral_zero]
  have hjensen : ∀ k s, (‖ψ k s‖₊ : ℝ≥0∞) ^ 2 ≤ ∫⁻ ω, (‖φ k ω s‖₊ : ℝ≥0∞) ^ 2 ∂P := by
    intro k s
    have hae : AEStronglyMeasurable (fun ω => φ k ω s) P :=
      ((hY k).φ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have h1 : (‖ψ k s‖₊ : ℝ≥0∞) ≤ eLpNorm (fun ω => φ k ω s) 2 P := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_enorm]
      exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two hae
    calc (‖ψ k s‖₊ : ℝ≥0∞) ^ 2 ≤ eLpNorm (fun ω => φ k ω s) 2 P ^ 2 := by gcongr
      _ = _ := Brownian.Ito.eLpNorm_sq_eq_lintegral P _
  have hψq : ∀ k, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖ψ k s‖₊ : ℝ≥0∞) ^ 2 ≠ ⊤ := fun k => by
    refine ne_top_of_le_ne_top (hY k).φ_sq ?_
    calc ∫⁻ s in Set.Icc (0 : ℝ) T, (‖ψ k s‖₊ : ℝ≥0∞) ^ 2
        ≤ ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, (‖φ k ω s‖₊ : ℝ≥0∞) ^ 2 ∂P :=
          lintegral_mono fun s => hjensen k s
      _ = Brownian.Ito.energy P T (φ k) :=
          (lintegral_lintegral_swap
            ((hY k).φ_meas.nnnorm.coe_nnreal_ennreal.pow_const 2).aemeasurable).symm
  -- the means `v_k(t) = c_k + ∫_t^T ψ_k`
  set v : Fin m → ℝ → ℝ := fun k t => c k + ∫ s in t..T, ψ k s with hv
  have hvB : ∀ k, LinearBSDEJ D ℱ hℱW hℱN T (fun _ => c k) (fun _ s => ψ k s)
      (fun t _ => v k t) (fun _ _ => 0) (fun _ _ _ => 0) := fun k =>
    linearBSDEJ_deterministic hT.le (c k) (hψm k) (hψv k) (hψq k)
  have hmean : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) T, ∫ ω, Y k t ω ∂P = v k t := fun k t ht => by
    rw [(hY k).integral_eq ht, integral_congr_ae (hξ k), integral_const, probReal_univ,
      one_smul]
    change c k + _ = c k + ∫ s in t..T, ψ k s
    rw [intervalIntegral.integral_of_le ht.2, integral_Icc_eq_integral_Ioc]
  -- the centred solutions
  have hW := fun k => (hY k).sub (hvB k)
  have hYm : ∀ k, Measurable (Function.uncurry fun ω s => Y k s ω) := fun k =>
    (hY k).measurable_uncurry.comp measurable_swap
  have hYs : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ j, MemLp (fun ω => Y j s ω) 2 P :=
    ae_all_iff.2 fun j => Ito.SecondMoment.ae_memLp_two_eval (hYm j)
      ((hY j).energy_lt_top 𝒲 hT)
  have hrate : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      sampleEnergy P (fun k ω s => φ k ω s - ψ k s) s
        ≤ ENNReal.ofReal ((m : ℝ) * ((m : ℝ) * B ^ 2))
          * sampleEnergy P (fun k ω s => Y k s ω - v k s) s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hφ, hYs] with s hs hφs hYs
    have hψs : ∀ k, ψ k s = ∑ j, L s k j * v j s + κ s k := fun k => by
      have hint : ∀ j, Integrable (fun ω => L s k j * Y j s ω) P := fun j =>
        ((hYs j).integrable one_le_two).const_mul _
      calc ψ k s = ∫ ω, (∑ j, L s k j * Y j s ω + κ s k) ∂P :=
            integral_congr_ae (hφs.mono fun ω hω => hω k)
        _ = ∑ j, L s k j * ∫ ω, Y j s ω ∂P + κ s k := by
            rw [integral_add (integrable_finsetSum _ fun j _ => hint j) (integrable_const _),
              integral_finsetSum _ fun j _ => hint j, integral_const, probReal_univ, one_smul]
            simp only [integral_const_mul]
        _ = ∑ j, L s k j * v j s + κ s k := by
            simp only [hmean _ s hs]
    have hpt : ∀ᵐ ω ∂P, ∀ k, φ k ω s - ψ k s = ∑ j, L s k j * (Y j s ω - v j s) := by
      filter_upwards [hφs] with ω hω k
      rw [hω k, hψs k]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have hmeas : ∀ j, Measurable fun ω => (‖Y j s ω - v j s‖₊ : ℝ≥0∞) ^ 2 := fun j =>
      (((hYm j).comp (measurable_id.prodMk measurable_const)).sub_const _).nnnorm
        |>.coe_nnreal_ennreal.pow_const 2
    unfold sampleEnergy
    calc ∑ k, ∫⁻ ω, (‖φ k ω s - ψ k s‖₊ : ℝ≥0∞) ^ 2 ∂P
        ≤ ∑ k : Fin m, ∫⁻ ω, ENNReal.ofReal ((m : ℝ) * B ^ 2)
          * ∑ j, (‖Y j s ω - v j s‖₊ : ℝ≥0∞) ^ 2 ∂P :=
          Finset.sum_le_sum fun k _ => lintegral_mono_ae (hpt.mono fun ω hω => by
            rw [hω k]
            exact sq_nnnorm_sum_mul_le fun j => hL s hs k j)
      _ = ∑ _k : Fin m, ENNReal.ofReal ((m : ℝ) * B ^ 2)
          * ∑ j, ∫⁻ ω, (‖Y j s ω - v j s‖₊ : ℝ≥0∞) ^ 2 ∂P := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum' _ fun j _ => (hmeas j).aemeasurable]
      _ = ENNReal.ofReal ((m : ℝ) * ((m : ℝ) * B ^ 2))
          * ∑ j, ∫⁻ ω, (‖Y j s ω - v j s‖₊ : ℝ≥0∞) ^ 2 ∂P := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.ofReal_mul (q := (m : ℝ) * B ^ 2) (Nat.cast_nonneg m),
            ENNReal.ofReal_natCast]
  exact ⟨v, ψ, hmean, fun k => by simpa only [Pi.zero_apply, sub_zero] using hW k, hrate⟩

/-- **Deterministic terminal values and affine drifts give zero integrands.** Let
`(Y_k, Z_k, U_k)` solve the linear backward equation with terminal value `ξ_k = c_k` almost
surely and drift `φ_k`, over a filtration with a cross witness, for `T > 0`. If at almost every
time `s ∈ [0, T]`, almost surely, `φ_{k,s} = ∑_j L_{kj}(s) Y_{j,s} + κ_k(s)` with deterministic
`L(s)`, `κ(s)` and `|L_{kj}(s)| ≤ B` on `[0, T]`, then `𝔼 ∫_0^T |Z|²_F ds = 0` and
`𝔼 ∫_0^T ‖U‖²_{L²(ν)} ds = 0`. -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.energy_eq_zero_of_affine
    {ξ : Fin m → Ω → ℝ} {φ : Fin m → Ω → ℝ → ℝ}
    {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}
    (hY : ∀ k, LinearBSDEJ D ℱ hℱW hℱN T (ξ k) (φ k) (Y k) (Z k) (U k))
    (𝒲 : D.CrossWitness ℱ) (hT : 0 < T) {c : Fin m → ℝ} (hξ : ∀ k, ξ k =ᵐ[P] fun _ => c k)
    {L : ℝ → Matrix (Fin m) (Fin m) ℝ} {κ : ℝ → Fin m → ℝ} {B : ℝ}
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k j, |L s k j| ≤ B)
    (hφ : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ᵐ ω ∂P,
      ∀ k, φ k ω s = ∑ j, L s k j * Y j s ω + κ s k) :
    (∀ k j, Brownian.Ito.energy P T (fun ω s => Z k s ω j) = 0)
      ∧ ∀ k, Poisson.Compensated.markedEnergy P ν T (fun ω s e => U k s ω e) = 0 := by
  obtain ⟨v, ψ, -, hW, hrate⟩ := LinearBSDEJ.exists_centred_of_affine hY 𝒲 hT hξ hL hφ
  have hξW : ∀ k, (fun ω => ξ k ω - c k) =ᵐ[P] 0 := fun k => by
    filter_upwards [hξ k] with ω hω
    simp [hω]
  obtain ⟨-, -, hZ, hU⟩ := LinearBSDEJ.energy_eq_zero_of_rate hW 𝒲 hT hξW (by positivity) hrate
  exact ⟨hZ, hU⟩

/-! ### Integrands of zero energy -/

section ZeroIntegrand

omit [IsProbabilityMeasure P]

/-- **A jointly measurable integrand of zero energy on `[0, T]` vanishes** almost everywhere for
the product of `P` with Lebesgue measure on `[0, T]`. -/
theorem ae_eq_zero_of_energy_eq_zero {H : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry H))
    (h : Brownian.Ito.energy P T H = 0) :
    ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), H p.1 p.2 = 0 := by
  have hs : AEStronglyMeasurable (fun p : Ω × ℝ => H p.1 p.2) (Brownian.Ito.energyMeasure P T) :=
    hm.aestronglyMeasurable
  rw [Brownian.Ito.energy_eq_eLpNorm_sq hm, pow_eq_zero_iff two_ne_zero] at h
  exact (eLpNorm_eq_zero_iff hs two_ne_zero).mp h

/-- **A jointly measurable marked integrand of zero marked energy on `[0, T]` vanishes**: for
almost every `(ω, s) ∈ Ω × [0, T]`, it vanishes at `ν`-almost every mark. -/
theorem ae_ae_eq_zero_of_markedEnergy_eq_zero {φ : Ω → ℝ → E → ℝ}
    (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (h : Poisson.Compensated.markedEnergy P ν T φ = 0) :
    ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), ∀ᵐ e ∂ν, φ p.1 p.2 e = 0 := by
  have hg := measurable_uncurry_lintegral_sq_mark (ν := ν) hm
  have h0 : ∫⁻ p, ∫⁻ e, (‖φ p.1 p.2 e‖₊ : ℝ≥0∞) ^ 2 ∂ν
      ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) = 0 := by
    rw [lintegral_prod (fun p : Ω × ℝ => ∫⁻ e, (‖φ p.1 p.2 e‖₊ : ℝ≥0∞) ^ 2 ∂ν)
      hg.aemeasurable]
    exact h
  filter_upwards [(lintegral_eq_zero_iff hg).1 h0] with p hp
  have hme : Measurable fun e => (‖φ p.1 p.2 e‖₊ : ℝ≥0∞) ^ 2 :=
    (hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).nnnorm
      |>.coe_nnreal_ennreal.pow_const 2
  filter_upwards [(lintegral_eq_zero_iff hme).1 hp] with e he
  simpa using he

/-- A property holding almost everywhere for `P ⊗ μ` holds, for `μ`-almost every time, at
`P`-almost every sample point. -/
theorem _root_.MVFBSDEJ.WellPosedness.Stability.ae_ae_swap_of_ae_prod {μ : Measure ℝ} [SFinite μ]
    [SFinite P] {p : Ω × ℝ → Prop}
    (h : ∀ᵐ q ∂(P.prod μ), p q) : ∀ᵐ s ∂μ, ∀ᵐ ω ∂P, p (ω, s) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := P)).quasiMeasurePreserving.ae h)

end ZeroIntegrand

end APosteriori.WellPosedness.Stability
