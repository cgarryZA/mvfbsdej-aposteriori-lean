/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.SlopeChain.BrownianCell
import APosteriori.SlopeChain.StepResidual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The rotated chain of a slope scheme

Let `(V_i, p_i)` be a slope scheme and `A_i = √Σ(h_i, p_i)`. The chain starts from the solution
`ζ_0` of `ζ_0 cosh h_0 + V_0(ζ_0) sinh h_0 = ξ₀` and moves by `ζ_{i+1} = ζ_i + A_i(ζ_i) ΔW_i`. The
variables `m_i = V_{i+1}(ζ_{i+1}) − V_i(ζ_i) − p_i(ζ_i) A_i(ζ_i) ΔW_i` are martingale increments
orthogonal to the noise, with `E m_i² ≤ K τ²`.

## Main definitions

* `SlopeScheme.start` — the inverse of `y ↦ y cosh h_0 + V_0(y) sinh h_0`.
* `RotatedChain` — the chain.
* `RotatedChain.dM` — the martingale increments `m_i`.

## Main statements

* `RotatedChain.nonempty` — existence of the chain.
* `RotatedChain.memLp_ζ`, `RotatedChain.stronglyMeasurable_ζ` — integrability and adaptedness.
* `RotatedChain.integral_ζ_zero_sq_le` — a bound of `E ζ_0²` independent of the grid.
* `RotatedChain.condExp_comp`, `RotatedChain.condExp_dM`, `RotatedChain.inner_step_I_dM`,
  `RotatedChain.integral_dM_sq_le` — the conditional law of a step and the martingale increments.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u v w

namespace APosteriori.SlopeChain

open MVFBSDEJ LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ APosteriori.Slope
  MVFBSDEJ.WellPosedness.Enlarged

/-! ### The starting point -/

namespace SlopeScheme

variable {T : ℝ} {S : SlopeCoeff T} {N : ℕ} {g : ℝ → ℝ} {B : ℝ} (𝒮 : SlopeScheme S N g B)

/-- The forward state `y ↦ y cosh h_0 + V_0(y) sinh h_0` at the first node. -/
noncomputable def initial (y : ℝ) : ℝ :=
  y * Real.cosh (timeLeft T N 0) + 𝒮.V 0 y * Real.sinh (timeLeft T N 0)

/-- The inverse of the forward state at the first node. -/
noncomputable def start : ℝ → ℝ := Function.invFun 𝒮.initial

variable (hT : 0 ≤ T)
include hT

theorem sub_le_initial_sub {x y : ℝ} (hxy : y ≤ x) : x - y ≤ 𝒮.initial x - 𝒮.initial y := by
  have h0 := (timeLeft_mem (T := T) hT (Nat.zero_le N)).1
  have h1 := Real.one_le_cosh (timeLeft T N 0)
  have h2 := mul_nonneg (sub_nonneg.2 (𝒮.monotone_V (Nat.zero_le N) hxy))
    (Real.sinh_nonneg_iff.2 h0)
  unfold initial
  nlinarith

theorem abs_sub_le_abs_initial_sub (x y : ℝ) : |x - y| ≤ |𝒮.initial x - 𝒮.initial y| := by
  rcases le_total y x with h | h
  · have := 𝒮.sub_le_initial_sub hT h
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact this.trans (le_abs_self _)
  · have := 𝒮.sub_le_initial_sub hT h
    rw [abs_sub_comm, abs_sub_comm (𝒮.initial x), abs_of_nonneg (sub_nonneg.2 h)]
    exact this.trans (le_abs_self _)

theorem surjective_initial : Function.Surjective 𝒮.initial := by
  have hc : Continuous 𝒮.initial := by
    have := 𝒮.continuous_V (Nat.zero_le N)
    unfold initial
    fun_prop
  refine hc.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right atTop (𝒮.initial 0) tendsto_id)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have := 𝒮.sub_le_initial_sub hT hx
    simp only [id]
    linarith
  · refine tendsto_atBot_mono' atBot ?_
      (tendsto_atBot_add_const_right atBot (𝒮.initial 0) tendsto_id)
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    have := 𝒮.sub_le_initial_sub hT hx
    simp only [id]
    linarith

theorem initial_start (x : ℝ) : 𝒮.initial (𝒮.start x) = x :=
  Function.rightInverse_invFun (𝒮.surjective_initial hT) x

theorem lipschitzWith_start : LipschitzWith 1 𝒮.start := LipschitzWith.of_dist_le_mul fun x y => by
  have h := 𝒮.abs_sub_le_abs_initial_sub hT (𝒮.start x) (𝒮.start y)
  rwa [𝒮.initial_start hT, 𝒮.initial_start hT, ← Real.dist_eq, ← Real.dist_eq,
    ← one_mul (dist x y), ← NNReal.coe_one] at h

/-- The starting point has linear growth, uniformly in the grid. -/
theorem abs_start_le (x : ℝ) : |𝒮.start x| ≤ |x| + (|g 0| + T * B) * Real.cosh T := by
  have h := 𝒮.abs_sub_le_abs_initial_sub hT (𝒮.start x) 0
  have h0 := timeLeft_mem (T := T) hT (Nat.zero_le N)
  have h1 : |𝒮.initial 0| ≤ (|g 0| + T * B) * Real.cosh T := by
    have h2 := 𝒮.abs_V_zero_le hT (Nat.zero_le N)
    have h3 : |Real.sinh (timeLeft T N 0)| ≤ Real.cosh T := by
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.2 h0.1)]
      exact (Real.sinh_lt_cosh _).le.trans (Real.cosh_le_cosh.2 (by
        rw [abs_of_nonneg h0.1, abs_of_nonneg hT]; exact h0.2))
    have e : 𝒮.initial 0 = 𝒮.V 0 0 * Real.sinh (timeLeft T N 0) := by simp [initial]
    rw [e, abs_mul]
    exact mul_le_mul h2 h3 (abs_nonneg _) ((abs_nonneg _).trans h2)
  rw [𝒮.initial_start hT, sub_zero] at h
  linarith [abs_sub x (𝒮.initial 0)]

theorem abs_p_mul_vol_le {i : ℕ} (hi : i < N) (y : ℝ) : |𝒮.p i y * 𝒮.vol i y| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (𝒮.p_mem i hi y).1]
  exact mul_le_one₀ (𝒮.p_mem i hi y).2 (abs_nonneg _) (𝒮.abs_vol_le hT hi y)

end SlopeScheme

/-! ### The chain -/

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {S : SlopeCoeff T}
  {N : ℕ} {g : ℝ → ℝ} {B : ℝ}

/-- **The rotated chain** `ζ_{i+1} = ζ_i + A_i(ζ_i) ΔW_i` of a slope scheme, from the solution `ζ_0`
of `ζ_0 cosh h_0 + V_0(ζ_0) sinh h_0 = ξ₀`. -/
structure RotatedChain (𝒮 : SlopeScheme S N g B)
    (D : LevyDriver.{u, v, w} P 1 (0 : Measure E)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hτ : 0 < T / N) (ξ₀ : Ω → ℝ) where
  /-- The states. -/
  ζ : Fin (N + 1) → Ω → ℝ
  ζ_zero : ζ 0 = fun ω => 𝒮.start (ξ₀ ω)
  ζ_succ : ∀ i : Fin N, ζ i.succ = fun ω =>
    ζ i.castSucc ω + 𝒮.vol i (ζ i.castSucc ω) * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω

namespace RotatedChain

variable {𝒮 : SlopeScheme S N g B} {D : LevyDriver.{u, v, w} P 1 (0 : Measure E)} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {hτ : 0 < T / N} {ξ₀ : Ω → ℝ}

theorem nonempty : Nonempty (RotatedChain 𝒮 D h𝒢₀ hind₀ hτ ξ₀) :=
  ⟨⟨Fin.induction (motive := fun _ => Ω → ℝ) (fun ω => 𝒮.start (ξ₀ ω)) fun i Z ω =>
    Z ω + 𝒮.vol i (Z ω) * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω,
    Fin.induction_zero _ _, fun i => Fin.induction_succ _ _ i⟩⟩

variable (Γ : RotatedChain 𝒮 D h𝒢₀ hind₀ hτ ξ₀)

/-- The martingale increment `V_{i+1}(ζ_{i+1}) − V_i(ζ_i) − p_i(ζ_i) A_i(ζ_i) ΔW_i`. -/
noncomputable def dM (i : Fin N) (ω : Ω) : ℝ :=
  𝒮.mart i (Γ.ζ i.castSucc ω) (cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω)

theorem dM_eq (i : Fin N) (ω : Ω) : Γ.dM i ω = 𝒮.V (i + 1) (Γ.ζ i.succ ω)
    - 𝒮.V i (Γ.ζ i.castSucc ω) - 𝒮.p i (Γ.ζ i.castSucc ω) * 𝒮.vol i (Γ.ζ i.castSucc ω)
      * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω := by
  rw [Γ.ζ_succ]
  rfl

theorem horizon_nonneg (hτ : 0 < T / N) : 0 ≤ T := by
  by_contra h
  exact absurd hτ (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (Nat.cast_nonneg N)))

/-- A bounded multiple of the noise of the past. -/
theorem memLp_mul_noise {a : Ω → ℝ} {i : Fin N} {K : ℝ}
    (ham : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] a)
    (hK : ∀ ω, |a ω| ≤ K) :
    MemLp (fun ω => a ω * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω) 2 P := by
  have h := memLp_cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i
  refine h.of_le_mul (c := K) ((ham.mono
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _)).aestronglyMeasurable.mul h.1)
    (ae_of_all _ fun ω => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK ω) (norm_nonneg _)

variable (hξ : MemLp ξ₀ 2 P)
  (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀)
include hξ hξm

theorem memLp_stronglyMeasurable_ζ (j : Fin (N + 1)) :
    MemLp (Γ.ζ j) 2 P ∧
      StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ j] (Γ.ζ j) := by
  have hT := horizon_nonneg hτ
  induction j using Fin.induction with
  | zero =>
    have hc := (𝒮.lipschitzWith_start hT).continuous
    rw [Γ.ζ_zero]
    refine ⟨(hξ.norm.add (memLp_const ((|g 0| + T * B) * Real.cosh T))).of_le
      (hc.comp_aestronglyMeasurable hξ.1) (ae_of_all _ fun ω => ?_),
      hc.comp_stronglyMeasurable hξm⟩
    exact (𝒮.abs_start_le hT _).trans (le_abs_self _)
  | succ i ih =>
    have h1 := (𝒮.continuous_vol hT i.isLt).comp_stronglyMeasurable ih.2
    have hle := (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).mono (Fin.castSucc_lt_succ (i := i)).le
    rw [Γ.ζ_succ]
    exact ⟨ih.1.add (memLp_mul_noise h1 fun ω => 𝒮.abs_vol_le hT i.isLt _),
      (ih.2.mono hle).add ((h1.mono hle).mul (stronglyMeasurable_cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i))⟩

theorem memLp_ζ (j : Fin (N + 1)) : MemLp (Γ.ζ j) 2 P :=
  (Γ.memLp_stronglyMeasurable_ζ hξ hξm j).1

theorem stronglyMeasurable_ζ (j : Fin (N + 1)) :
    StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ j] (Γ.ζ j) :=
  (Γ.memLp_stronglyMeasurable_ζ hξ hξm j).2

omit hξm in
/-- `E ζ_0² ≤ 2 E ξ₀² + 2 ((|g(0)| + T B) cosh T)²`, a bound independent of the grid. -/
theorem integral_ζ_zero_sq_le :
    ∫ ω, Γ.ζ 0 ω ^ 2 ∂P ≤ 2 * ∫ ω, ξ₀ ω ^ 2 ∂P + 2 * ((|g 0| + T * B) * Real.cosh T) ^ 2 := by
  have hT := horizon_nonneg hτ
  have hi : Integrable (fun ω => 2 * ξ₀ ω ^ 2) P := hξ.integrable_sq.const_mul 2
  have h : ∫ ω, Γ.ζ 0 ω ^ 2 ∂P
      ≤ ∫ ω, (2 * ξ₀ ω ^ 2 + 2 * ((|g 0| + T * B) * Real.cosh T) ^ 2) ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (hi.add (integrable_const _)) (ae_of_all _ fun ω => ?_)
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (𝒮.abs_start_le hT (ξ₀ ω)) 2
    simp only [Γ.ζ_zero]
    rw [sq_abs] at h1
    refine h1.trans ?_
    nlinarith [sq_nonneg (|ξ₀ ω| - (|g 0| + T * B) * Real.cosh T), sq_abs (ξ₀ ω)]
  rw [integral_add hi (integrable_const _), integral_const_mul] at h
  simpa using h

theorem memLp_V (j : Fin (N + 1)) : MemLp (fun ω => 𝒮.V j (Γ.ζ j ω)) 2 P := by
  have hT := horizon_nonneg hτ
  have hj : (j : ℕ) ≤ N := Nat.lt_succ_iff.1 j.isLt
  have h := Γ.memLp_ζ hξ hξm j
  exact ((memLp_const (|g 0| + T * B)).add h.norm).of_le
    ((𝒮.continuous_V hj).comp_aestronglyMeasurable h.1)
    (ae_of_all _ fun ω => (𝒮.abs_V_le hT hj _).trans (le_abs_self _))

theorem stronglyMeasurable_V (j : Fin (N + 1)) :
    StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ j]
      fun ω => 𝒮.V j (Γ.ζ j ω) :=
  (𝒮.continuous_V (Nat.lt_succ_iff.1 j.isLt)).comp_stronglyMeasurable
    (Γ.stronglyMeasurable_ζ hξ hξm j)

/-- **The conditional law of a step**: `E[φ(ζ_i, ΔW_i) | ℱ_i] = E φ(y, n)` at `y = ζ_i`. -/
theorem condExp_comp (i : Fin N) {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ)
    (hi : Integrable (fun ω => φ (Γ.ζ i.castSucc ω, cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω)) P) :
    P[fun ω => φ (Γ.ζ i.castSucc ω, cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω)
        | (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc]
      =ᵐ[P] fun ω => ∫ n, φ (Γ.ζ i.castSucc ω, n) ∂gaussianReal 0 (T / N).toNNReal :=
  condExp_freeze₁ 𝒢₀ D h𝒢₀ hind₀ hτ i (Γ.memLp_ζ hξ hξm _) (Γ.stronglyMeasurable_ζ hξ hξm _) hφ hi

theorem stronglyMeasurable_p_mul_vol (i : Fin N) :
    StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc]
      fun ω => 𝒮.p i (Γ.ζ i.castSucc ω) * 𝒮.vol i (Γ.ζ i.castSucc ω) :=
  ((𝒮.continuous_p i.isLt).mul
    (𝒮.continuous_vol (horizon_nonneg hτ) i.isLt)).comp_stronglyMeasurable
      (Γ.stronglyMeasurable_ζ hξ hξm _)

theorem memLp_dM (i : Fin N) : MemLp (Γ.dM i) 2 P := by
  have e : Γ.dM i = fun ω => 𝒮.V (i + 1) (Γ.ζ i.succ ω) - 𝒮.V i (Γ.ζ i.castSucc ω)
      - 𝒮.p i (Γ.ζ i.castSucc ω) * 𝒮.vol i (Γ.ζ i.castSucc ω)
        * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω := funext (Γ.dM_eq i)
  rw [e]
  exact ((Γ.memLp_V hξ hξm i.succ).sub (Γ.memLp_V hξ hξm i.castSucc)).sub
    (memLp_mul_noise (Γ.stronglyMeasurable_p_mul_vol hξ hξm i) fun ω =>
      𝒮.abs_p_mul_vol_le (horizon_nonneg hτ) i.isLt _)

theorem stronglyMeasurable_dM (i : Fin N) :
    StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.succ] (Γ.dM i) := by
  have hle := (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).mono (Fin.castSucc_lt_succ (i := i)).le
  exact (𝒮.continuous_mart (horizon_nonneg hτ) i.isLt).comp_stronglyMeasurable
    (((Γ.stronglyMeasurable_ζ hξ hξm _).mono hle).prodMk
      (stronglyMeasurable_cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i))

/-- The increments are centred given the past. -/
theorem condExp_dM (i : Fin N) :
    P[Γ.dM i | (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] =ᵐ[P] 0 := by
  have hT := horizon_nonneg hτ
  refine (Γ.condExp_comp hξ hξm i (𝒮.continuous_mart hT i.isLt).measurable
    ((Γ.memLp_dM hξ hξm i).integrable one_le_two)).trans (ae_of_all _ fun ω => ?_)
  exact 𝒮.integral_mart hT i.isLt _

/-- **The energy of the increments.** -/
theorem integral_dM_sq_le (i : Fin N) :
    ∫ ω, Γ.dM i ω ^ 2 ∂P ≤ 8 * SlopeScheme.slopeLip S B ^ 2 * (T / N) ^ 2 := by
  have hT := horizon_nonneg hτ
  have hφ : Measurable fun q : ℝ × ℝ => 𝒮.mart i q.1 q.2 ^ 2 :=
    (𝒮.continuous_mart hT i.isLt).measurable.pow_const 2
  have hi := (Γ.memLp_dM hξ hξm i).integrable_sq
  have h := integral_freeze₁ 𝒢₀ D h𝒢₀ hind₀ hτ i (Γ.memLp_ζ hξ hξm _)
    (Γ.stronglyMeasurable_ζ hξ hξm _) hφ hi
  refine h.trans_le ?_
  refine (integral_mono (integrable_freeze₁ 𝒢₀ D h𝒢₀ hind₀ hτ i (Γ.memLp_ζ hξ hξm _)
    (Γ.stronglyMeasurable_ζ hξ hξm _) hφ hi) (integrable_const _)
    fun ω => 𝒮.integral_mart_sq_le hT i.isLt _).trans ?_
  simp

/-- **The increments are orthogonal to the increments of all integrands of the past.** -/
theorem inner_step_I_dM (i : Fin N) (U : lpMeas (LevyL2Integrand 1 (0 : Measure E)) ℝ
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc) 2 P) :
    inner ℝ (((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).I U)
      ((Γ.memLp_dM hξ hξm i).toLp _) = 0 := by
  have hT := horizon_nonneg hτ
  refine inner_step_I_eq_zero 𝒢₀ D h𝒢₀ hind₀ hτ i _ (fun A hA => ?_) U
  have h := setIntegral_freeze₁ 𝒢₀ D h𝒢₀ hind₀ hτ i (Γ.memLp_ζ hξ hξm _)
    (Γ.stronglyMeasurable_ζ hξ hξm _) (φ := fun q => 𝒮.mart i q.1 q.2 * q.2)
    ((𝒮.continuous_mart hT i.isLt).mul continuous_snd).measurable
    ((Γ.memLp_dM hξ hξm i).integrable_mul (memLp_cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i)) hA
  refine h.2.trans (setIntegral_eq_zero_of_forall_eq_zero fun ω _ => ?_)
  exact 𝒮.integral_mart_mul hT i.isLt _

end RotatedChain

end APosteriori.SlopeChain
