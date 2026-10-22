/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkMean
import APosteriori.InventoryReference
import APosteriori.BenchmarkContRate

/-!
# The benchmark with nonlinear mean dependence

§6.2.2 of the a-posteriori paper adds nonlinear mean dependence to the scalar benchmark: with
`m = 𝔼X`,

`b = 0.2 m − y`, `σ = 0.5 − z`, `h = 0.5 − u`, `f = x + 0.2 m + λ tanh(m / 0.5)`,
`g = x + 0.2 m`,

the scalar linear benchmark (`G = 1`, `ā = c̄ = Ḡ = 0.2`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 0.5`) with the
driver term `λ tanh(m / 0.5)` in the state mean (`nonlinMeanCoeffs`). For `λ ≥ 0` the term is
`2λ`-Lipschitz, vanishes at `0` and is monotone, so the benchmark keeps the hypotheses of the
paper with the constants of the scalar benchmark, the Lipschitz constant increased by `2λ`.

Along an exact discrete solution the state mean `mᵢ = 𝔼Xᵢ` is deterministic, so the driver term
is a deterministic offset, and backward induction from `Y_N = X_N + 0.2 m_N` gives
`Yᵢ = Aᵢ Xᵢ + Cᵢ` with the scalar Riccati recursion `A_N = 1`,
`Aᵢ = (A_{i+1} + τ) / (1 + τ A_{i+1})`, which is `1` at every node, and

`C_N = 0.2 m_N`,
`Cᵢ = ((0.2 A_{i+1} + 0.2) mᵢ τ + λ τ tanh(mᵢ / 0.5) + C_{i+1}) / (1 + A_{i+1} τ)`,

with `M ≡ 0`; the one-step decomposition gives `(Zᵢ, Uᵢ) = A_{i+1} / (1 + A_{i+1}) (σ₀, h₀)`, and
the forward step `m_{i+1} = mᵢ + τ (0.2 mᵢ − (Aᵢ mᵢ + Cᵢ))`.

## Main definitions

* `nonlinMeanDriver` — the driver term `λ tanh(m / 0.5)` as a map `ℝ¹ → ℝ¹`.
* `nonlinMeanCoeffs` — the benchmark with nonlinear mean dependence.
* `HVecTuple.nonlinOffset` — the offset recursion along a tuple.

## Main statements

* `strictMono_tanh`, `lipschitzWith_tanh` — `Real.tanh` is strictly increasing and `1`-Lipschitz.
* `nonlinMean_assumptionsB` — the hypotheses of the paper for the benchmark.
* `HVecTuple.Y_ae_eq_nonlinMean`, `HVecTuple.M_ae_eq_zero_nonlinMean`,
  `HVecTuple.Z_ae_eq_nonlinMean`, `HVecTuple.integral_X_succ_nonlinMean` — the exact discrete
  reference.
-/

open MeasureTheory Filter WithLp APosteriori.OneStep MVFBSDEJ.Law APosteriori.Law Matrix

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
        APosteriori.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec

/-! ### `Real.tanh` -/

/-- The derivative of `Real.tanh` is `1 / cosh²`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have key : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  have ht : (Real.sinh / Real.cosh) = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [key, ht] at h
  exact h

/-- `Real.tanh` is strictly increasing. -/
theorem strictMono_tanh : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_tanh x).deriv]
    have := Real.cosh_pos x
    positivity

/-- `Real.tanh` is `1`-Lipschitz. -/
theorem lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_tanh x).differentiableAt)
    fun x => ?_
  rw [(hasDerivAt_tanh x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one,
    Real.norm_eq_abs, abs_of_pos (by have := Real.cosh_pos x; positivity)]
  have h1 := Real.one_le_cosh x
  rw [div_le_one (by positivity)]
  nlinarith

/-! ### The driver term -/

/-- The driver term `λ tanh(m / 0.5)` of §6.2.2, as a map `ℝ¹ → ℝ¹`. -/
noncomputable def nonlinMeanDriver (lam : ℝ) :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun x => EuclideanSpace.single 0 (lam * Real.tanh (x 0 / (1 / 2)))

variable {lam : ℝ}

@[simp]
theorem nonlinMeanDriver_apply (x : EuclideanSpace ℝ (Fin 1)) :
    nonlinMeanDriver lam x 0 = lam * Real.tanh (x 0 / (1 / 2)) := by
  simp [nonlinMeanDriver]

/-- The driver term vanishes at the origin. -/
theorem nonlinMeanDriver_zero : nonlinMeanDriver lam 0 = 0 := by
  ext i
  fin_cases i
  simp [nonlinMeanDriver, Real.tanh_zero]

/-- For `λ ≥ 0` the driver term is `2λ`-Lipschitz. -/
theorem lipschitzWith_nonlinMeanDriver (hlam : 0 ≤ lam) :
    LipschitzWith (Real.toNNReal (2 * lam)) (nonlinMeanDriver lam) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, norm_fin_one,
    norm_fin_one,
    PiLp.sub_apply, PiLp.sub_apply, nonlinMeanDriver_apply, nonlinMeanDriver_apply, ← mul_sub,
    abs_mul, abs_of_nonneg hlam]
  have h := lipschitzWith_tanh.dist_le_mul (x 0 / (1 / 2)) (y 0 / (1 / 2))
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    show x 0 / (1 / 2) - y 0 / (1 / 2) = 2 * (x 0 - y 0) by ring, abs_mul, abs_two] at h
  nlinarith [mul_le_mul_of_nonneg_left h hlam]

/-- For `λ ≥ 0` the driver term is monotone: `(φ(a) − φ(b)) (a − b) ≥ 0`, the pairing
`⟨φ(a) − φ(b), G (a − b)⟩` at `G = 1`. -/
theorem inner_nonlinMeanDriver_sub_nonneg (hlam : 0 ≤ lam) (a b : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ inner ℝ (nonlinMeanDriver lam a - nonlinMeanDriver lam b)
      (GX (1 : Matrix (Fin 1) (Fin 1) ℝ) (a - b)) := by
  rw [GX_one, ContinuousLinearMap.id_apply, PiLp.inner_apply, Fin.sum_univ_one, PiLp.sub_apply,
    PiLp.sub_apply, nonlinMeanDriver_apply, nonlinMeanDriver_apply, RCLike.inner_apply',
    conj_trivial]
  rcases le_total (b 0) (a 0) with h | h
  · have ht := strictMono_tanh.monotone
      (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have : 0 ≤ lam * Real.tanh (a 0 / (1 / 2)) - lam * Real.tanh (b 0 / (1 / 2)) := by
      rw [← mul_sub]; exact mul_nonneg hlam (sub_nonneg.mpr ht)
    exact mul_nonneg this (sub_nonneg.mpr h)
  · have ht := strictMono_tanh.monotone
      (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have : lam * Real.tanh (a 0 / (1 / 2)) - lam * Real.tanh (b 0 / (1 / 2)) ≤ 0 := by
      rw [← mul_sub]; exact mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr ht)
    exact mul_nonneg_of_nonpos_of_nonpos this (sub_nonpos.mpr h)

/-! ### The benchmark -/

variable {E : Type*} [MeasurableSpace E]

/-- **The benchmark with nonlinear mean dependence of §6.2.2**: on `H = ℝ × ℝ × ℝ × L²(ν)`, with
`m = m_X(μ)` the state mean of the law `μ` and `𝔟(ρ)` the barycentre of the terminal law,
`b = 0.2 m − y`, `σ = 0.5 − z`, `h = 0.5 − u`, `f = x + 0.2 m + λ tanh(m / 0.5)`,
`g(x, ρ) = x + 0.2 𝔟(ρ)`: the scalar linear benchmark with the driver term
`nonlinMeanDriver λ`. -/
noncomputable def nonlinMeanCoeffs (ν : Measure E) [IsFiniteMeasure ν] (lam : ℝ) :
    Coeffs ν 1 1 1 :=
  benchMeanCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1
    (EuclideanSpace.single (0, 0) (1 / 2))
    (Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2))) (nonlinMeanDriver lam)

section Admissible

open Spec

variable {ν : Measure E} [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
  {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- The printed Lipschitz constant of the scalar benchmark is `1`. -/
theorem benchLipPrinted_scalar :
    benchLipPrinted (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1 = 1 := by
  have h1 : ‖GX (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [GX_one, ContinuousLinearMap.norm_id]
  unfold benchLipPrinted
  rw [h1]
  norm_num

/-- The smallest eigenvalue of the dissipation matrix of the scalar benchmark is
`1 + (1 − √2) / 10`. -/
theorem benchLambdaMin_scalar :
    benchLambdaMin (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) 1 1
      = 1 + (1 - Real.sqrt 2) / 10 := by
  have hs : sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := sMin_one
  have h2 : Real.sqrt (2 / 25) = Real.sqrt 2 / 5 := by
    rw [Real.sqrt_div' 2 (by norm_num : (0 : ℝ) ≤ 25),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold benchLambdaMin lambdaMin2
  rw [hs, show ((1 : ℝ) + 1 / 5 - 1) ^ 2 + 4 * (-((1 / 5 : ℝ) * Real.sqrt ((1 ^ 2)⁻¹) / 2)) ^ 2
    = 2 / 25 by simp; norm_num, h2]
  ring

/-- `1 + (1 − √2) / 10` lies in `(0, 1)`. -/
theorem scalarFloor_mem : 0 < 1 + (1 - Real.sqrt 2) / 10 ∧ 1 + (1 - Real.sqrt 2) / 10 < 1 := by
  have hsq : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsq2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- **The hypotheses of the paper for the benchmark with nonlinear mean dependence**: for
`λ ≥ 0`, a horizon `T > 0` and `ξ₀ ∈ L²(Ω, ℱ₀; ℝ)`, with the floor `λ̂ = 1 + (1 − √2) / 10` of
the scalar benchmark and `L = 1 + 2λ`: the joint Borel measurability of §2.2, Assumption 2.2,
Assumption 2.3 with `L`, Assumption 2.5 with `G = 1`, `α = 1` and `β̂₁ = β̂₂ = λ̂`, Convention 3.1
on every grid, time independence and Assumption C.1 with `L`. -/
theorem nonlinMean_assumptionsB (hT : 0 < T) (hlam : 0 ≤ lam)
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)} (hξ₀ : StronglyMeasurable[ℱ 0] ξ₀)
    (hξ₀2 : MemLp ξ₀ 2 P) :
    JointBorel T (nonlinMeanCoeffs ν lam)
      ∧ Assumption22 ℱ P T (nonlinMeanCoeffs ν lam) ξ₀
      ∧ Assumption23 ℱ P T (1 + 2 * lam) (nonlinMeanCoeffs ν lam)
      ∧ Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (1 + (1 - Real.sqrt 2) / 10)
          (1 + (1 - Real.sqrt 2) / 10) (nonlinMeanCoeffs ν lam)
      ∧ (∀ N, Convention31 ℱ P T N (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 + 2 * lam)
          (1 + (1 - Real.sqrt 2) / 10) (1 + (1 - Real.sqrt 2) / 10) (nonlinMeanCoeffs ν lam))
      ∧ TimeIndependent T (nonlinMeanCoeffs ν lam)
      ∧ AssumptionC1 T (1 + 2 * lam) (nonlinMeanCoeffs ν lam) := by
  have hdet : (1 / 5 : ℝ) ^ 2 * (sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2)⁻¹ / 4
      < (1 + 1 / 5) * 1 := by
    rw [sMin_one]; norm_num
  obtain ⟨-, hJ, h22, h23, h25, h31, hti, hC1⟩ := benchMean_assumptionsB (ℱ := ℱ) (P := P)
    (ν := ν) (n := 1) (m := 1) (d := 1)
    (σ₀ := EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (1 / 2))
    (h₀ := Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
    (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (abar := 1 / 5)
    (cbar := 1 / 5) (Gbar := 1 / 5) (β₁ := 1) (β₂ := 1) hT
        MVFBSDEJ.WellPosedness.System.rank_one_eq_min one_pos zero_le_one
    (fun h => absurd h (lt_irrefl 1)) (by norm_num) hdet (lipschitzWith_nonlinMeanDriver hlam)
    nonlinMeanDriver_zero (inner_nonlinMeanDriver_sub_nonneg hlam) hξ₀ hξ₀2
  have hmin : min 1 (benchLambdaMin (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) 1 1)
      = 1 + (1 - Real.sqrt 2) / 10 := by
    rw [benchLambdaMin_scalar, min_eq_right scalarFloor_mem.2.le]
  have hL : benchLipPrinted (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1
      + ((Real.toNNReal (2 * lam) : NNReal) : ℝ) = 1 + 2 * lam := by
    rw [benchLipPrinted_scalar, Real.coe_toNNReal _ (by positivity)]
  rw [hmin] at h25 h31
  rw [hL] at h23 h31 hC1
  exact ⟨hJ, h22, h23, h25, h31, hti, hC1⟩

end Admissible

end APosteriori

/-! ### The exact discrete reference -/

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace HVecTuple
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
  [MeasurableSpace.CountablyGenerated E] {N : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 ν))} {lam T : ℝ}

variable (Θ : HVecTuple D 1 1) (lam)

/-- The offset recursion of the benchmark with nonlinear mean dependence along a tuple, with the
state means `mᵢ = 𝔼Xᵢ` of the tuple: `C_N = 0.2 m_N`,
`Cᵢ = ((0.2 A_{i+1} + 0.2) mᵢ τ + λ τ tanh(mᵢ / 0.5) + C_{i+1}) / (1 + A_{i+1} τ)`. -/
noncomputable def nonlinOffset (A : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  Fin.reverseInduction (1 / 5 * ∫ ω, (Θ.fwd 0).X (Fin.last N) ω ∂μ) fun i c =>
    ((1 / 5 * A i.succ + 1 / 5) * (∫ ω, (Θ.fwd 0).X i.castSucc ω ∂μ) * D.τ
      + lam * D.τ * Real.tanh ((∫ ω, (Θ.fwd 0).X i.castSucc ω ∂μ) / (1 / 2)) + c)
      / (1 + A i.succ * D.τ)

variable {lam}

omit [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] in
theorem nonlinOffset_last (A : Fin (N + 1) → ℝ) :
    Θ.nonlinOffset lam A (Fin.last N) = 1 / 5 * ∫ ω, (Θ.fwd 0).X (Fin.last N) ω ∂μ :=
  Fin.reverseInduction_last

omit [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] in
theorem nonlinOffset_castSucc (A : Fin (N + 1) → ℝ) (i : Fin N) :
    Θ.nonlinOffset lam A i.castSucc
      = ((1 / 5 * A i.succ + 1 / 5) * (∫ ω, (Θ.fwd 0).X i.castSucc ω ∂μ) * D.τ
        + lam * D.τ * Real.tanh ((∫ ω, (Θ.fwd 0).X i.castSucc ω ∂μ) / (1 / 2))
        + Θ.nonlinOffset lam A i.succ) / (1 + A i.succ * D.τ) :=
  Fin.reverseInduction_castSucc i

/-! #### The coefficients along the node states -/

/-- The drift along the node state: `bᵢ = 0.2 mᵢ − Yᵢ`. -/
theorem evalB_nonlinMean (i : Fin N) (ω : Ω) :
    Θ.evalB (nonlinMeanCoeffs ν lam) T i 0 ω
      = 1 / 5 * ∫ ω, (Θ.fwd 0).X i.castSucc ω ∂μ - (Θ.bwd 0).Y i.castSucc ω := by
  have h := Θ.evalB_benchCoeffs (ν := ν) (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (abar := 1 / 5)
    (cbar := 1 / 5) (Gbar := 1 / 5) (β₁ := 1) (β₂ := 1)
    (σ₀ := EuclideanSpace.single (0, 0) (1 / 2))
    (h₀ := Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2))) (T := T) i 0 ω
  rw [kerPerpProj_one, ContinuousLinearMap.id_apply, fst_tupleMean_nodeState_apply,
    Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, one_mul] at h
  exact h

/-- The driver along the node state: `fᵢ = Xᵢ + 0.2 mᵢ + λ tanh(mᵢ / 0.5)`. -/
theorem evalF_nonlinMean (i : Fin N) (ω : Ω) :
    Θ.evalF (nonlinMeanCoeffs ν lam) T i 0 ω
      = (Θ.fwd 0).X i.castSucc ω + 1 / 5 * ∫ ω, (Θ.fwd 0).X i.castSucc ω ∂μ
        + lam * Real.tanh ((∫ ω, (Θ.fwd 0).X i.castSucc ω ∂μ) / (1 / 2)) := by
  have h := Θ.evalF_benchCoeffs (ν := ν) (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (abar := 1 / 5)
    (cbar := 1 / 5) (Gbar := 1 / 5) (β₁ := 1) (β₂ := 1)
    (σ₀ := EuclideanSpace.single (0, 0) (1 / 2))
    (h₀ := Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2))) (T := T) i 0 ω
  rw [GX_one, ContinuousLinearMap.id_apply, fst_tupleMean_nodeState_apply, Fin.sum_univ_one,
    Matrix.one_apply_eq, one_mul, one_mul] at h
  have e : Θ.evalF (nonlinMeanCoeffs ν lam) T i 0 ω
      = Θ.evalF (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1
          (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2)))) T i 0 ω
        + nonlinMeanDriver lam (tupleMean (lawP2 μ (Θ.nodeState i))).1 0 := by
    simp only [evalF, nonlinMeanCoeffs, benchMeanCoeffs, Coeffs.addMeanDriver, PiLp.add_apply]
  rw [e, h, nonlinMeanDriver_apply, fst_tupleMean_nodeState_apply]

omit [MeasurableSpace.CountablyGenerated E] in
/-- The terminal value along the terminal state: `g = X_N + 0.2 m_N`. -/
theorem evalG_nonlinMean (ω : Ω) :
    Θ.evalG (nonlinMeanCoeffs ν lam) 0 ω
      = (Θ.fwd 0).X (Fin.last N) ω + 1 / 5 * ∫ ω, (Θ.fwd 0).X (Fin.last N) ω ∂μ := by
  have h := Θ.evalG_benchCoeffs (ν := ν) (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (abar := 1 / 5)
    (cbar := 1 / 5) (Gbar := 1 / 5) (β₁ := 1) (β₂ := 1)
    (σ₀ := EuclideanSpace.single (0, 0) (1 / 2))
    (h₀ := Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2))) 0 ω
  rw [GX_one, ContinuousLinearMap.id_apply, barycentre_xAt, Fin.sum_univ_one,
    Matrix.one_apply_eq, one_mul] at h
  exact h

/-- The forward integrand along the node state: `sᵢ = s₀ − Zᵢ`, with `s₀ = (σ₀, h₀)` the floors
read as an integrand of the coordinate. -/
theorem evalS_nonlinMean (i : Fin N) (ω : Ω) :
    Θ.evalS (nonlinMeanCoeffs ν lam) T i 0 ω
      = integrandCoordEquiv ν (Fin 1) (Fin 1)
          (toLp 2 (EuclideanSpace.single (0, 0) (1 / 2),
            Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2)))) 0
        - (Θ.bwd 0).Z i ω := by
  have e : (toLp 2 (EuclideanSpace.single (0, 0) (1 / 2)
        - (1 : ℝ) • ContinuousLinearMap.adjoint (GZ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (Θ.nodeState i ω).2.2.1,
      Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2))
        - (1 : ℝ) • ContinuousLinearMap.adjoint (GU (1 : Matrix (Fin 1) (Fin 1) ℝ) ν)
          (Θ.nodeState i ω).2.2.2)
      : WithLp 2 (EuclideanSpace ℝ (Fin 1 × Fin 1) × Lp (EuclideanSpace ℝ (Fin 1)) 2 ν))
      = toLp 2 (EuclideanSpace.single (0, 0) (1 / 2),
          Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2))) - Θ.zuAt i ω := by
    rw [GZ_one, GU_one, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, one_smul, one_smul]
    rfl
  simp only [evalS, nonlinMeanCoeffs, benchMeanCoeffs, Coeffs.addMeanDriver, benchCoeffs]
  rw [e, map_sub, PiLp.sub_apply, integrandCoordEquiv_zuAt]

/-! #### The affine decoupling -/

variable {Θ} {A : Fin (N + 1) → ℝ}

/-- The scalar Riccati recursion `A_N = 1`, `Aᵢ = (A_{i+1} + τ) / (1 + τ A_{i+1})` is `1` at
every node. -/
theorem riccati_eq_one {τ : ℝ} (hτ : 0 ≤ τ) (hlast : A (Fin.last N) = 1)
    (hrec : ∀ i : Fin N, A i.castSucc = (A i.succ + τ) / (1 + τ * A i.succ)) (k : Fin (N + 1)) :
    A k = 1 := by
  induction k using Fin.reverseInduction with
  | last => exact hlast
  | cast i ih =>
    rw [hrec i, ih, mul_one, add_comm, div_self (by linarith)]

/-- **The affine decoupling of an exact solution of the benchmark with nonlinear mean
dependence**: with the scalar Riccati recursion `A`, every exact solution has
`Yₖ = Aₖ Xₖ + Cₖ` almost everywhere at every node, with the offset recursion `C`. -/
theorem Y_ae_eq_nonlinMean (hs : Θ.IsScheme) (hf : Θ.Follows (nonlinMeanCoeffs ν lam) T)
    (hlast : A (Fin.last N) = 1)
    (hrec : ∀ i : Fin N, A i.castSucc = (A i.succ + D.τ) / (1 + D.τ * A i.succ))
    (k : Fin (N + 1)) :
    (Θ.bwd 0).Y k =ᵐ[μ] fun ω => A k * (Θ.fwd 0).X k ω + Θ.nonlinOffset lam A k := by
  induction k using Fin.reverseInduction with
  | last =>
    filter_upwards [(hs.bwd 0).terminal] with ω hω
    rw [hω, hf.g 0, evalG_nonlinMean, hlast, nonlinOffset_last]
    ring
  | cast i ih =>
    have hA := riccati_eq_one D.τ_pos.le hlast hrec i.succ
    have hden : 0 < 1 + D.τ * A i.succ := by rw [hA]; linarith [D.τ_pos]
    have h := (hs.dM_ae_eq_zero_of_affine i (Matrix.of fun _ _ => A i.succ)
      (fun _ => Θ.nonlinOffset lam A i.succ) 0 (by
        filter_upwards [ih] with ω hω
        rw [hω, Fin.sum_univ_one, Matrix.of_apply])).2
    filter_upwards [h] with ω hω
    rw [Fin.sum_univ_one, Matrix.of_apply, hf.f i 0, evalF_nonlinMean, hf.b i 0,
      evalB_nonlinMean] at hω
    rw [nonlinOffset_castSucc, hrec i, mul_comm (A i.succ) D.τ, div_mul_eq_mul_div, ← add_div,
      eq_div_iff hden.ne']
    linear_combination hω

/-- **The orthogonal martingale of an exact solution vanishes**: `M ≡ 0` almost everywhere. -/
theorem M_ae_eq_zero_nonlinMean (hs : Θ.IsScheme) (hf : Θ.Follows (nonlinMeanCoeffs ν lam) T)
    (hlast : A (Fin.last N) = 1)
    (hrec : ∀ i : Fin N, A i.castSucc = (A i.succ + D.τ) / (1 + D.τ * A i.succ))
    (k : Fin (N + 1)) : (Θ.bwd 0).M k =ᵐ[μ] 0 := by
  have hΔ : ∀ i : Fin N,
      (fun ω => (Θ.bwd 0).M i.succ ω - (Θ.bwd 0).M i.castSucc ω) =ᵐ[μ] 0 := fun i =>
    (hs.dM_ae_eq_zero_of_affine i (Matrix.of fun _ _ => A i.succ)
      (fun _ => Θ.nonlinOffset lam A i.succ) 0 (by
        filter_upwards [Y_ae_eq_nonlinMean hs hf hlast hrec i.succ] with ω hω
        rw [hω, Fin.sum_univ_one, Matrix.of_apply])).1
  filter_upwards [(Θ.bwd 0).M_zero, ae_all_iff.mpr hΔ] with ω h0 hω
  have e := cum_telescope (fun k => (Θ.bwd 0).M k ω) k
  have hz : cum (fun j : Fin N => (Θ.bwd 0).M j.succ ω - (Θ.bwd 0).M j.castSucc ω) k = 0 := by
    unfold cum
    exact Finset.sum_eq_zero fun j _ => hω _
  rw [hz] at e
  simp only [Pi.zero_apply] at h0 ⊢
  linarith

/-! #### The feedback -/

/-- **The integrand of an exact solution is deterministic**:
`(Zᵢ, Uᵢ) = A_{i+1} / (1 + A_{i+1}) (σ₀, h₀)` almost surely. -/
theorem Z_ae_eq_nonlinMean (hs : Θ.IsScheme) (hf : Θ.Follows (nonlinMeanCoeffs ν lam) T)
    (hlast : A (Fin.last N) = 1)
    (hrec : ∀ i : Fin N, A i.castSucc = (A i.succ + D.τ) / (1 + D.τ * A i.succ))
    (i : Fin N) :
    (Θ.bwd 0).Z i =ᵐ[μ] fun _ => (A i.succ / (1 + A i.succ))
      • integrandCoordEquiv ν (Fin 1) (Fin 1)
          (toLp 2 (EuclideanSpace.single (0, 0) (1 / 2),
            Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2)))) 0 := by
  have hA := riccati_eq_one D.τ_pos.le hlast hrec i.succ
  have hden : 0 < 1 + A i.succ := by rw [hA]; norm_num
  set a := A i.succ with ha
  set C' := Θ.nonlinOffset lam A i.succ
  have hY := Y_ae_eq_nonlinMean hs hf hlast hrec i.succ
  have hsum : MemLp (fun ω => ∑ b : Fin 1, (fun _ => a) b • (Θ.fwd b).s i ω) 2 μ :=
    memLp_finsetSum _ fun b _ => ((Θ.fwd b).memLp_s i).const_smul a
  have hsumm : StronglyMeasurable[D.ℱ i.castSucc]
      (fun ω => ∑ b : Fin 1, (fun _ => a) b • (Θ.fwd b).s i ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun b _ => ((Θ.fwd b).adapted_s i).const_smul a
  have hZ := (Θ.bwd 0).Zv_eq_of_Y_succ i ((hs.bwd 0).backward i)
    (A := fun ω => ∑ b : Fin 1, a * ((Θ.fwd b).X i.castSucc ω + D.τ * (Θ.fwd b).b i ω) + C')
    ((memLp_finsetSum _ fun b _ => (((Θ.fwd b).memLp_X i.castSucc).add
      (((Θ.fwd b).memLp_b i).const_mul D.τ)).const_mul a).add (memLp_const C'))
    ((Finset.stronglyMeasurable_fun_sum _ fun b _ => (((Θ.fwd b).adapted_X i.castSucc).add
      (((Θ.fwd b).adapted_b i).const_mul D.τ)).const_mul a).add stronglyMeasurable_const)
    (∑ b : Fin 1, (fun _ => a) b • (Θ.fwd b).sv i) (by
      filter_upwards [hY, ae_all_iff.mpr fun b => hs.fwd b i,
        (D.step i).incrFun_sum_smul (fun _ => a) fun b => (Θ.fwd b).sv i]
        with ω h1 h2 h3
      rw [h1, h3]
      simp only [h2, Fin.sum_univ_one]
      ring)
  simp only [HForwardData.sv, HBackwardData.Zv] at hZ
  rw [← toLpMeas_sum_smul _ (fun _ => a) (fun b => (Θ.fwd b).s i)
    (fun b => (Θ.fwd b).memLp_s i) (fun b => (Θ.fwd b).adapted_s i) hsum hsumm] at hZ
  have h2 := congrArg Subtype.val hZ
  simp only [coe_toLpMeas] at h2
  filter_upwards [(MemLp.toLp_eq_toLp_iff _ _).mp h2] with ω hω
  rw [Fin.sum_univ_one, hf.s i 0, evalS_nonlinMean] at hω
  set s₀ := integrandCoordEquiv ν (Fin 1) (Fin 1)
    (toLp 2 (EuclideanSpace.single (0, 0) (1 / 2),
      Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2)))) 0
  set w := (Θ.bwd 0).Z i ω
  have h1 : (1 + a) • w = a • s₀ := by
    calc (1 + a) • w = w + a • w := by rw [add_smul, one_smul]
      _ = a • (s₀ - w) + a • w := by nth_rewrite 1 [hω]; rfl
      _ = a • s₀ := by rw [smul_sub, sub_add_cancel]
  calc w = (1 + a)⁻¹ • ((1 + a) • w) := by
        rw [smul_smul, inv_mul_cancel₀ hden.ne', one_smul]
    _ = (a / (1 + a)) • s₀ := by rw [h1, smul_smul, div_eq_inv_mul]

/-! #### The means -/

/-- **The mean recursion**: `m_{i+1} = mᵢ + τ (0.2 mᵢ − (Aᵢ mᵢ + Cᵢ))`, `mᵢ = 𝔼Xᵢ`. -/
theorem integral_X_succ_nonlinMean (hs : Θ.IsScheme) (hf : Θ.Follows (nonlinMeanCoeffs ν lam) T)
    (hlast : A (Fin.last N) = 1)
    (hrec : ∀ i : Fin N, A i.castSucc = (A i.succ + D.τ) / (1 + D.τ * A i.succ))
    (i : Fin N) :
    ∫ ω, (Θ.fwd 0).X i.succ ω ∂μ = ∫ ω, (Θ.fwd 0).X i.castSucc ω ∂μ
      + D.τ * (1 / 5 * ∫ ω, (Θ.fwd 0).X i.castSucc ω ∂μ
        - (A i.castSucc * ∫ ω, (Θ.fwd 0).X i.castSucc ω ∂μ + Θ.nonlinOffset lam A i.castSucc)) := by
  have hX : Integrable ((Θ.fwd 0).X i.castSucc) μ :=
    ((Θ.fwd 0).memLp_X _).integrable one_le_two
  rw [HForwardData.integral_X_succ (hs.fwd 0) i, hf.b i 0]
  congr 2
  set m := ∫ ω, (Θ.fwd 0).X i.castSucc ω ∂μ
  calc ∫ ω, Θ.evalB (nonlinMeanCoeffs ν lam) T i 0 ω ∂μ
      = ∫ ω, (1 / 5 * m - (A i.castSucc * (Θ.fwd 0).X i.castSucc ω
          + Θ.nonlinOffset lam A i.castSucc)) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Y_ae_eq_nonlinMean hs hf hlast hrec i.castSucc] with ω hω
        rw [evalB_nonlinMean, hω]
    _ = _ := by
        have h1 : Integrable (fun ω => A i.castSucc * (Θ.fwd 0).X i.castSucc ω
            + Θ.nonlinOffset lam A i.castSucc) μ :=
          (hX.const_mul _).add (integrable_const _)
        rw [integral_sub (integrable_const _) h1, integral_const,
          integral_add (hX.const_mul _) (integrable_const _), integral_const_mul, integral_const]
        simp only [probReal_univ, one_smul]
        rfl

end HVecTuple

end APosteriori.CoupledFBSDEJ
