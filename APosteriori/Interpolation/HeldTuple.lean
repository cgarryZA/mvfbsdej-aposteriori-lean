/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Channels
import APosteriori.FreezingStep
import APosteriori.Interpolation.Held
import APosteriori.Interpolation.LinearComparison
import APosteriori.NodeHyps
import APosteriori.StateIncrement

/-!
# Held interpolations of nodal tuples

On the uniform grid `t_i = i T / N`, let `θ_i` be square-integrable tuples measurable at `t_i`. A
held interpolation of `θ` is a pair of linear forward equations, for `X` and for `Y`, whose
integrands on `(t_i, t_{i+1}]` are the coefficients `b, σ, h, −f` evaluated at `(t_i, θ_i, Law θ_i)`
and the integrand channels of `θ_i`, with nodal values close to the state channels of `θ_i`.

## Main definitions

* `IsHeldInterp` — held interpolations, with an error `e` in the state `Y` and at the horizon.

## Main statements

* `lintegral_stateVec_sub_sq_le` — the increments of a vector of linear equations on a cell.
* `lintegral_nodeCoeff_le` — the coefficients at a node have linear growth in the nodal tuple.
* `IsHeldInterp.lintegral_channelSq_sub_le` — the distance to the nodal tuple in the cell.
* `IsHeldInterp.lintegral_freezeSqAt_le` — the freezing defect of the coefficients in the cell.
-/

open MeasureTheory ProbabilityTheory Filter WithLp
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver MVFBSDEJ.WellPosedness.System
  APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
  MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.Law
  MVFBSDEJ.WellPosedness.BrownianPoisson

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] {P : Measure Ω} [IsProbabilityMeasure P] {n m d : ℕ}
  {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T L : ℝ} {N : ℕ}

/-! ### Increments of a vector of linear equations -/

/-- The integral over `[a, t]` of a function bounded by `c` on `(a, t]` is at most `(t − a) c`. -/
theorem setLIntegral_Icc_le_of_Ioc {a t : ℝ} {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ s ∈ Set.Ioc a t, f s ≤ c) : ∫⁻ s in Set.Icc a t, f s ≤ ENNReal.ofReal (t - a) * c := by
  rw [← setLIntegral_congr Ioc_ae_eq_Icc]
  refine (setLIntegral_mono measurable_const h).trans (le_of_eq ?_)
  rw [setLIntegral_const, Real.volume_Ioc, mul_comm]

/-- **The increments of a vector of linear forward equations with integrands held on `(a, t]`**: if
drift, diffusion and jump integrand equal `β`, `ς` and `χ` on `(a, t]`, then
`𝔼|X_t − X_a|² ≤ 3 (T + d + 1) (t − a) 𝔼(|β|² + |ς|² + ‖χ‖²)`. -/
theorem lintegral_stateVec_sub_sq_le {k : ℕ} {x₀ : Fin k → Ω → ℝ} {b : Fin k → Ω → ℝ → ℝ}
    {X : Fin k → ℝ → Ω → ℝ} {σ : Fin k → ℝ → Ω → Fin d → ℝ} {γ : Fin k → ℝ → Ω → E → ℝ}
    (h : ∀ i, LinearFSDEJ D ℱ hℱW hℱN T (x₀ i) (b i) (X i) (σ i) (γ i)) {a t : ℝ} (ha : 0 ≤ a)
    (hat : a ≤ t) (htT : t ≤ T) {β : Ω → EuclideanSpace ℝ (Fin k)}
    {ς : Ω → EuclideanSpace ℝ (Fin k × Fin d)} {χ : Ω → Lp (EuclideanSpace ℝ (Fin k)) 2 ν}
    (hb : ∀ s ∈ Set.Ioc a t, ∀ ω, toLp 2 (fun i => b i ω s) = β ω)
    (hσ : ∀ s ∈ Set.Ioc a t, ∀ ω, toLp 2 (fun p : Fin k × Fin d => σ p.1 s ω p.2) = ς ω)
    (hγ : ∀ s ∈ Set.Ioc a t, ∀ ω,
      (fun e => (toLp 2 fun i => γ i s ω e : EuclideanSpace ℝ (Fin k))) =ᵐ[ν] χ ω) :
    ∫⁻ ω, ‖stateVec X t ω - stateVec X a ω‖ₑ ^ 2 ∂P
      ≤ 3 * (ENNReal.ofReal T + d + 1) * ENNReal.ofReal (t - a)
        * ∫⁻ ω, (‖β ω‖ₑ ^ 2 + ‖ς ω‖ₑ ^ 2 + ‖χ ω‖ₑ ^ 2) ∂P := by
  set τ := ENNReal.ofReal (t - a)
  set J := ∫⁻ ω, (‖β ω‖ₑ ^ 2 + ‖ς ω‖ₑ ^ 2 + ‖χ ω‖ₑ ^ 2) ∂P
  have hpull : ∀ F : Ω → ℝ≥0∞, (∀ ω, F ω ≤ ‖β ω‖ₑ ^ 2 + ‖ς ω‖ₑ ^ 2 + ‖χ ω‖ₑ ^ 2) →
      ∫⁻ ω, τ * F ω ∂P ≤ τ * J := fun F hF => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (lintegral_mono hF) _
  have h1 : ∑ i, ∫⁻ ω, ∫⁻ s in Set.Icc a t, ‖b i ω s‖ₑ ^ 2 ∂volume ∂P ≤ τ * J := by
    refine (le_lintegral_finsetSum _ _).trans ((lintegral_mono fun ω =>
      (le_lintegral_finsetSum _ _).trans (setLIntegral_Icc_le_of_Ioc fun s hs => ?_)).trans
        (hpull (fun ω => ‖β ω‖ₑ ^ 2) fun ω => by rw [add_assoc]; exact le_self_add))
    rw [← hb s hs ω, enorm_toLp_sq]
    exact le_rfl
  have h2 : ∑ i, ∑ j, ∫⁻ ω, ∫⁻ s in Set.Icc a t, ‖σ i s ω j‖ₑ ^ 2 ∂volume ∂P ≤ τ * J := by
    rw [← Fintype.sum_prod_type']
    refine (le_lintegral_finsetSum _ _).trans ((lintegral_mono fun ω =>
      (le_lintegral_finsetSum _ _).trans (setLIntegral_Icc_le_of_Ioc fun s hs => ?_)).trans
        (hpull (fun ω => ‖ς ω‖ₑ ^ 2) fun ω => le_add_right le_add_self))
    rw [← hσ s hs ω, enorm_toLp_sq]
    exact le_rfl
  have h3 : ∑ i, ∫⁻ ω, ∫⁻ s in Set.Icc a t, ∫⁻ e, ‖γ i s ω e‖ₑ ^ 2 ∂ν ∂volume ∂P ≤ τ * J :=
    (le_lintegral_finsetSum _ _).trans ((lintegral_mono fun ω =>
      (le_lintegral_finsetSum _ _).trans (setLIntegral_Icc_le_of_Ioc fun s hs =>
        sum_lintegral_le_enorm_sq (hγ s hs ω))).trans
        (hpull (fun ω => ‖χ ω‖ₑ ^ 2) fun ω => le_add_self))
  have hm : ∀ i s, Measurable (X i s) := fun i s => ((h i).X_adapted s).mono (ℱ.le s) le_rfl
  calc _ = ∑ i, ∫⁻ ω, ‖X i t ω - X i a ω‖ₑ ^ 2 ∂P := by
        have hm' : ∀ i ∈ Finset.univ, Measurable fun ω => ‖X i t ω - X i a ω‖ₑ ^ 2 := fun i _ =>
          ((hm i t).sub (hm i a)).enorm.pow_const 2
        rw [← lintegral_finsetSum _ hm']
        exact lintegral_congr fun ω => enorm_stateVec_sub_sq X t a ω
    _ ≤ ∑ i, 3 * (τ * ∫⁻ ω, ∫⁻ s in Set.Icc a t, ‖b i ω s‖ₑ ^ 2 ∂volume ∂P
          + d * ∑ j, ∫⁻ ω, ∫⁻ s in Set.Icc a t, ‖σ i s ω j‖ₑ ^ 2 ∂volume ∂P
          + ∫⁻ ω, ∫⁻ s in Set.Icc a t, ∫⁻ e, ‖γ i s ω e‖ₑ ^ 2 ∂ν ∂volume ∂P) :=
        Finset.sum_le_sum fun i _ => lintegral_linearFSDEJ_sub_sq_le (h i) ha hat htT
    _ = 3 * (τ * ∑ i, ∫⁻ ω, ∫⁻ s in Set.Icc a t, ‖b i ω s‖ₑ ^ 2 ∂volume ∂P
          + d * ∑ i, ∑ j, ∫⁻ ω, ∫⁻ s in Set.Icc a t, ‖σ i s ω j‖ₑ ^ 2 ∂volume ∂P
          + ∑ i, ∫⁻ ω, ∫⁻ s in Set.Icc a t, ∫⁻ e, ‖γ i s ω e‖ₑ ^ 2 ∂ν ∂volume ∂P) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ 3 * (ENNReal.ofReal T * (τ * J) + d * (τ * J) + τ * J) := by
        gcongr
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := by ring

/-! ### Growth of the coefficients at a node -/

variable [MeasurableSpace.CountablyGenerated E] {C : Coeffs ν n m d}

/-- **The coefficients at the time `t` along a square-integrable tuple have linear growth**: under
Assumption 2.3 at `t`, `𝔼(|b|² + |σ|² + ‖h‖² + |f|²) ≤ 20 L² 𝔼|Θ|²_H + 2 |ψ(t, 0, δ₀)|²`. -/
theorem lintegral_nodeCoeff_le {t : ℝ} (hL : APosteriori.DiagonalLipschitzHAt ℱ P t L C)
    {Θ : Ω → TupleH ν n m d} (hΘm : StronglyMeasurable[ℱ t] Θ) (hΘ : MemLp Θ 2 P) :
    ∫⁻ ω, (‖C.b t (Θ ω) (lawP2 P Θ)‖ₑ ^ 2 + ‖C.σ t (Θ ω) (lawP2 P Θ)‖ₑ ^ 2
        + ‖C.h t (Θ ω) (lawP2 P Θ)‖ₑ ^ 2 + ‖C.f t (Θ ω) (lawP2 P Θ)‖ₑ ^ 2) ∂P
      ≤ ENNReal.ofReal (20 * L ^ 2) * ∫⁻ ω, ENNReal.ofReal (channelSq (Θ ω)) ∂P
        + 2 * originSq C t := by
  have hb := hL Θ (fun _ => 0) hΘm stronglyMeasurable_const hΘ (memLp_const 0)
  simp only [lawP2_const_zero, sub_zero] at hb
  have hW : ENNReal.ofReal (w2H (lawP2 P Θ) (P2.dirac 0) ^ 2)
      ≤ ∫⁻ ω, ENNReal.ofReal (channelSq (Θ ω)) ∂P := by
    have h := ofReal_w2H_lawP2_sq_le hΘ (memLp_const (0 : TupleH ν n m d))
    rw [lawP2_const_zero] at h
    simpa only [sub_zero] using h
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (4 * L ^ 2) * (4 * ENNReal.ofReal (channelSq (Θ ω))
          + ENNReal.ofReal (w2H (lawP2 P Θ) (P2.dirac 0) ^ 2)) + 2 * originSq C t) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hb] with ω hω
        refine (enorm_sq_add_le_of_sub_le _ _ _ _ _ _ _ _ hω).trans ?_
        unfold originSq
        gcongr
        refine (ENNReal.ofReal_le_ofReal (tupleNorm_sq_le _)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal (4 * L ^ 2) * (4 * ∫⁻ ω, ENNReal.ofReal (channelSq (Θ ω)) ∂P
          + ENNReal.ofReal (w2H (lawP2 P Θ) (P2.dirac 0) ^ 2)) + 2 * originSq C t := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num),
          lintegral_const, lintegral_const, measure_univ, mul_one, mul_one]
    _ ≤ ENNReal.ofReal (4 * L ^ 2) * (4 * ∫⁻ ω, ENNReal.ofReal (channelSq (Θ ω)) ∂P
          + ∫⁻ ω, ENNReal.ofReal (channelSq (Θ ω)) ∂P) + 2 * originSq C t := by gcongr
    _ = _ := by
        have h20 : ENNReal.ofReal (20 * L ^ 2) = ENNReal.ofReal (4 * L ^ 2) * 5 := by
          rw [← ENNReal.ofReal_ofNat 5, ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
        rw [h20]
        ring

/-! ### Held interpolations -/

/-- **Held interpolations of the nodal tuples `θ_i`, `i < N`, with error `e`.** `X` and `Y` solve
linear forward equations whose integrands on `(t_i, t_{i+1}]` are `b, σ, h` and `−f` at
`(t_i, θ_i, Law θ_i)` and the channels `z, u` of `θ_i`; `X_{t_i}` is the first channel of `θ_i`,
`Y_{t_i}` is its second channel up to a mean-square error `e`, and
`𝔼|Y_T − g(X_T, Law X_T)|² ≤ e`. -/
structure IsHeldInterp (D : LevyDriver.{u, v, w} P d ν) (ℱ : Filtration ℝ mΩ)
    (hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ)
    (hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ) (T : ℝ) (N : ℕ) (C : Coeffs ν n m d)
    (θ : ℕ → Ω → TupleH ν n m d) (e : ℝ≥0∞) (x₀ : Fin n → Ω → ℝ) (b : Fin n → Ω → ℝ → ℝ)
    (X : Fin n → ℝ → Ω → ℝ) (σ : Fin n → ℝ → Ω → Fin d → ℝ) (η : Fin n → ℝ → Ω → E → ℝ)
    (y₀ : Fin m → Ω → ℝ) (φ : Fin m → Ω → ℝ → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
    (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ) : Prop where
  /-- The nodal tuples are measurable at the nodes. -/
  node_meas : ∀ i < N, StronglyMeasurable[ℱ (gridPt T N i)] (θ i)
  /-- The nodal tuples are square integrable. -/
  node_memLp : ∀ i < N, MemLp (θ i) 2 P
  /-- The equation of `X`. -/
  fwd : ∀ a, LinearFSDEJ D ℱ hℱW hℱN T (x₀ a) (b a) (X a) (σ a) (η a)
  /-- The equation of `Y`, in forward form. -/
  bwd : ∀ c, LinearFSDEJ D ℱ hℱW hℱN T (y₀ c) (φ c) (Y c) (Z c) (U c)
  /-- The drift of `X` on the cells. -/
  b_eq : ∀ i < N, ∀ s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), ∀ ω,
    toLp 2 (fun a => b a ω s) = C.b (gridPt T N i) (θ i ω) (lawP2 P (θ i))
  /-- The diffusion of `X` on the cells. -/
  σ_eq : ∀ i < N, ∀ s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), ∀ ω,
    toLp 2 (fun p : Fin n × Fin d => σ p.1 s ω p.2) = C.σ (gridPt T N i) (θ i ω) (lawP2 P (θ i))
  /-- The jump integrand of `X` on the cells. -/
  η_eq : ∀ i < N, ∀ s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), ∀ ω,
    (fun x => (toLp 2 fun a => η a s ω x : EuclideanSpace ℝ (Fin n)))
      =ᵐ[ν] C.h (gridPt T N i) (θ i ω) (lawP2 P (θ i))
  /-- The drift of `Y` on the cells. -/
  φ_eq : ∀ i < N, ∀ s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), ∀ ω,
    toLp 2 (fun c => φ c ω s) = -C.f (gridPt T N i) (θ i ω) (lawP2 P (θ i))
  /-- The Brownian integrand of `Y` on the cells. -/
  Z_eq : ∀ i < N, ∀ s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), ∀ ω,
    toLp 2 (fun p : Fin m × Fin d => Z p.1 s ω p.2) = (θ i ω).2.2.1
  /-- The jump integrand of `Y` on the cells. -/
  U_eq : ∀ i < N, ∀ s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), ∀ ω,
    (fun x => (toLp 2 fun c => U c s ω x : EuclideanSpace ℝ (Fin m))) =ᵐ[ν] (θ i ω).2.2.2
  /-- The values of `X` at the nodes. -/
  X_node : ∀ i < N, stateVec X (gridPt T N i) =ᵐ[P] fun ω => (θ i ω).1
  /-- The values of `Y` at the nodes. -/
  Y_node : ∀ i < N, ∫⁻ ω, ‖stateVec Y (gridPt T N i) ω - (θ i ω).2.1‖ₑ ^ 2 ∂P ≤ e
  /-- The value of `Y` at the horizon. -/
  Y_term : ∫⁻ ω, esq (fun c => Y c T ω - terminalVal P T C X c ω) ∂P ≤ e

namespace IsHeldInterp

variable {θ : ℕ → Ω → TupleH ν n m d} {e : ℝ≥0∞} {x₀ : Fin n → Ω → ℝ} {b : Fin n → Ω → ℝ → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {σ : Fin n → ℝ → Ω → Fin d → ℝ} {η : Fin n → ℝ → Ω → E → ℝ}
  {y₀ : Fin m → Ω → ℝ} {φ : Fin m → Ω → ℝ → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}

/-- The jump channel of the interpolation in the cell is that of the nodal tuple. -/
theorem uLift_eq (h : IsHeldInterp D ℱ hℱW hℱN T N C θ e x₀ b X σ η y₀ φ Y Z U) {i : ℕ}
    (hi : i < N) {s : ℝ} (hs : s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1))) (ω : Ω) :
    uLift ν (fun x c => U c s ω x) = (θ i ω).2.2.2 := by
  have hU := h.U_eq i hi s hs ω
  rw [uLift_of_memLp ((memLp_congr_ae hU).mpr (Lp.memLp _))]
  exact Lp.ext ((MemLp.coeFn_toLp _).trans hU)

/-- In the cell the tuple of the interpolation differs from the nodal tuple only in the state. -/
theorem channelSq_sub_eq (h : IsHeldInterp D ℱ hℱW hℱN T N C θ e x₀ b X σ η y₀ φ Y Z U) {i : ℕ}
    (hi : i < N) {s : ℝ} (hs : s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1))) (ω : Ω) :
    ENNReal.ofReal (channelSq (tupleAt ν X Y Z U s ω - θ i ω))
      = ‖stateVec X s ω - (θ i ω).1‖ₑ ^ 2 + ‖stateVec Y s ω - (θ i ω).2.1‖ₑ ^ 2 := by
  have h1 : (tupleAt ν X Y Z U s ω - θ i ω).2.2.1 = 0 := sub_eq_zero.mpr (h.Z_eq i hi s hs ω)
  have h2 : (tupleAt ν X Y Z U s ω - θ i ω).2.2.2 = 0 := sub_eq_zero.mpr (h.uLift_eq hi hs ω)
  rw [ofReal_channelSq, h1, h2]
  simp only [enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rfl

/-- **The distance of the interpolation to the nodal tuple in the cell**: with `κ = 3 (T + d + 1)`
and `B` a bound on the squared origin values, for `s ∈ (t_i, t_{i+1}]`,
`𝔼|Θ_s − θ_i|²_H ≤ 2 κ τ ((20 L² + 1) 𝔼|θ_i|²_H + 2 B) + 2 e`. -/
theorem lintegral_channelSq_sub_le (h : IsHeldInterp D ℱ hℱW hℱN T N C θ e x₀ b X σ η y₀ φ Y Z U)
    (hT : 0 < T) {i : ℕ} (hi : i < N)
    (hL : APosteriori.DiagonalLipschitzHAt ℱ P (gridPt T N i) L C) {B : ℝ≥0∞}
    (hB : originSq C (gridPt T N i) ≤ B) {s : ℝ}
    (hs : s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1))) :
    ∫⁻ ω, ENNReal.ofReal (channelSq (tupleAt ν X Y Z U s ω - θ i ω)) ∂P
      ≤ 2 * (3 * (ENNReal.ofReal T + d + 1) * ENNReal.ofReal (T / N)
          * ((ENNReal.ofReal (20 * L ^ 2) + 1) * ∫⁻ ω, ENNReal.ofReal (channelSq (θ i ω)) ∂P
            + 2 * B)) + 2 * e := by
  set t := gridPt T N i
  set κ := 3 * (ENNReal.ofReal T + d + 1)
  set ε := ∫⁻ ω, ENNReal.ofReal (channelSq (θ i ω)) ∂P
  have ht0 : 0 ≤ t := gridPt_nonneg hT.le N i
  have hsT : s ≤ T := hs.2.trans (gridPt_le hT.le hi)
  have hsub : Set.Ioc t s ⊆ Set.Ioc t (gridPt T N (i + 1)) := Set.Ioc_subset_Ioc_right hs.2
  have hτ : ENNReal.ofReal (s - t) ≤ ENNReal.ofReal (T / N) :=
    ENNReal.ofReal_le_ofReal (by rw [← gridPt_succ_sub T N i]; linarith [hs.2])
  have hG := (lintegral_nodeCoeff_le hL (h.node_meas i hi) (h.node_memLp i hi)).trans
    (add_le_add le_rfl (mul_le_mul_right hB 2))
  have hXi := lintegral_stateVec_sub_sq_le h.fwd ht0 hs.1.le hsT
    (fun r hr => h.b_eq i hi r (hsub hr)) (fun r hr => h.σ_eq i hi r (hsub hr))
    (fun r hr => h.η_eq i hi r (hsub hr))
  have hYi := lintegral_stateVec_sub_sq_le h.bwd ht0 hs.1.le hsT
    (fun r hr => h.φ_eq i hi r (hsub hr)) (fun r hr => h.Z_eq i hi r (hsub hr))
    (fun r hr => h.U_eq i hi r (hsub hr))
  have hmX : ∀ r, Measurable (stateVec X r) := fun r => measurable_toLp_of_forall fun a =>
    ((h.fwd a).X_adapted r).mono (ℱ.le r) le_rfl
  have hmY : ∀ r, Measurable (stateVec Y r) := fun r => measurable_toLp_of_forall fun a =>
    ((h.bwd a).X_adapted r).mono (ℱ.le r) le_rfl
  have hcm : AEMeasurable (fun ω => ENNReal.ofReal (channelSq (θ i ω))) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (continuous_channelSq.measurable.comp_aemeasurable
      (h.node_memLp i hi).aestronglyMeasurable.aemeasurable)
  -- the two families of coefficients together
  have hsum : ∫⁻ ω, (‖C.b t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2 + ‖C.σ t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2
        + ‖C.h t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2) ∂P
      + ∫⁻ ω, (‖-C.f t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2 + ‖(θ i ω).2.2.1‖ₑ ^ 2
        + ‖(θ i ω).2.2.2‖ₑ ^ 2) ∂P
      ≤ (ENNReal.ofReal (20 * L ^ 2) + 1) * ε + 2 * B := by
    calc _ ≤ ∫⁻ ω, ((‖C.b t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2 + ‖C.σ t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2
          + ‖C.h t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2 + ‖C.f t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2)
          + ENNReal.ofReal (channelSq (θ i ω))) ∂P := by
          refine (le_lintegral_add _ _).trans (lintegral_mono fun ω => ?_)
          rw [ofReal_channelSq, enorm_neg]
          calc _ = (‖C.b t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2 + ‖C.σ t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2
                + ‖C.h t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2 + ‖C.f t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2)
                + (‖(θ i ω).2.2.1‖ₑ ^ 2 + ‖(θ i ω).2.2.2‖ₑ ^ 2) := by ring
            _ ≤ _ := by
                gcongr
                exact le_add_self
      _ = _ := lintegral_add_right' _ hcm
      _ ≤ _ := (add_le_add hG le_rfl).trans (le_of_eq (by ring))
  have hY2 : ∫⁻ ω, ‖stateVec Y s ω - (θ i ω).2.1‖ₑ ^ 2 ∂P
      ≤ 2 * ∫⁻ ω, ‖stateVec Y s ω - stateVec Y t ω‖ₑ ^ 2 ∂P + 2 * e :=
    (lintegral_enorm_sub_sq_le ((hmY s).sub (hmY t)).aestronglyMeasurable).trans
      (add_le_add le_rfl (mul_le_mul_right (h.Y_node i hi) 2))
  have hX2 : ∫⁻ ω, ‖stateVec X s ω - (θ i ω).1‖ₑ ^ 2 ∂P
      = ∫⁻ ω, ‖stateVec X s ω - stateVec X t ω‖ₑ ^ 2 ∂P :=
    lintegral_congr_ae ((h.X_node i hi).mono fun ω hω => by
      have hω' : stateVec X t ω = (θ i ω).1 := hω
      simp only [hω'])
  calc _ = ∫⁻ ω, ‖stateVec X s ω - (θ i ω).1‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ‖stateVec Y s ω - (θ i ω).2.1‖ₑ ^ 2 ∂P := by
        rw [lintegral_congr (h.channelSq_sub_eq hi hs)]
        exact lintegral_add_left' (((hmX s).aestronglyMeasurable.sub
          (h.node_memLp i hi).aestronglyMeasurable.fst).enorm.pow_const 2) _
    _ ≤ κ * ENNReal.ofReal (T / N) * ∫⁻ ω, (‖C.b t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2
            + ‖C.σ t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2 + ‖C.h t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2) ∂P
          + (2 * (κ * ENNReal.ofReal (T / N) * ∫⁻ ω, (‖-C.f t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2
            + ‖(θ i ω).2.2.1‖ₑ ^ 2 + ‖(θ i ω).2.2.2‖ₑ ^ 2) ∂P) + 2 * e) := by
        rw [hX2]
        refine add_le_add (hXi.trans ?_) (hY2.trans ?_)
        · gcongr
        · gcongr
          refine hYi.trans ?_
          gcongr
    _ ≤ 2 * (κ * ENNReal.ofReal (T / N)
          * (∫⁻ ω, (‖C.b t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2
            + ‖C.σ t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2 + ‖C.h t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2) ∂P
          + ∫⁻ ω, (‖-C.f t (θ i ω) (lawP2 P (θ i))‖ₑ ^ 2
            + ‖(θ i ω).2.2.1‖ₑ ^ 2 + ‖(θ i ω).2.2.2‖ₑ ^ 2) ∂P)) + 2 * e := by
        rw [← add_assoc, mul_add (κ * _), mul_add 2]
        refine add_le_add (add_le_add ?_ le_rfl) le_rfl
        rw [two_mul]
        exact le_self_add
    _ ≤ _ := by gcongr

/-- **The freezing defect of the coefficients along the interpolation**: at a time `s` of the cell
at which Assumption 2.3 holds, the defect against the nodal values is at most
`20 L² 𝔼|Θ_s − θ_i|²_H + 24 ω(τ)² (1 + 2 𝔼|θ_i|²_H)`. -/
theorem lintegral_freezeSqAt_le (h : IsHeldInterp D ℱ hℱW hℱN T N C θ e x₀ b X σ η y₀ φ Y Z U)
    (hT : 0 < T) {i : ℕ} (hi : i < N) {s : ℝ}
    (hs : s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)))
    (hL : APosteriori.DiagonalLipschitzHAt ℱ P s L C)
    (hΘm : StronglyMeasurable[ℱ s] (tupleAt ν X Y Z U s)) (hΘ : MemLp (tupleAt ν X Y Z U s) 2 P) :
    ∫⁻ ω, freezeSqAt C s (gridPt T N i) (tupleAt ν X Y Z U s ω) (θ i ω)
        (lawP2 P (tupleAt ν X Y Z U s)) (lawP2 P (θ i)) ∂P
      ≤ ENNReal.ofReal (20 * L ^ 2)
          * ∫⁻ ω, ENNReal.ofReal (channelSq (tupleAt ν X Y Z U s ω - θ i ω)) ∂P
        + 24 * timeModulus T C (T / N) ^ 2
          * (1 + 2 * ∫⁻ ω, ENNReal.ofReal (channelSq (θ i ω)) ∂P) := by
  have hsub := Icc_gridPt_subset hT.le hi
  have hsI : s ∈ Set.Icc (gridPt T N i) (gridPt T N (i + 1)) := ⟨hs.1.le, hs.2⟩
  have htI : gridPt T N i ∈ Set.Icc (gridPt T N i) (gridPt T N (i + 1)) :=
    ⟨le_rfl, hs.1.le.trans hs.2⟩
  exact APosteriori.lintegral_freezeSqAt_le hΘ (h.node_memLp i hi)
    (hL _ _ hΘm ((h.node_meas i hi).mono (ℱ.mono hs.1.le)) hΘ (h.node_memLp i hi))
    (enorm_sub_le_timeModulus_mul (hsub hsI) (hsub htI) (abs_sub_gridPt_le hsI))

end IsHeldInterp

end APosteriori
