/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecStatPlugIn
import APosteriori.Benchmark
import APosteriori.NonlinearMean
import APosteriori.BenchmarkInventory

/-!
# The solver benchmarks read the law through the nodewise means

The linear benchmark of §6.1.1, the benchmark with nonlinear mean dependence of §6.2.2 and the
scalar inventory benchmark of §6.2.4 read the law at the nodes only through the mean of the state,
and, in the inventory driver, the mean of the value; the terminal function reads the terminal law
through its barycentre. The maps `b̃, f̃, g̃` are globally Lipschitz in these statistics, and the
diffusion and jump coefficients do not read the law.

## Main definitions

* `benchStatB`, `benchStatF`, `benchStatG` — `b̃, f̃, g̃` of the linear benchmark.
* `inventoryStat`, `inventoryStatB`, `inventoryStatF`, `inventoryStatG` — the statistic
  `(m_X, m_Y) ∈ ℝ²` and `b̃, f̃, g̃` of the scalar inventory benchmark.

## Main statements

* `statFactor_bench`, `statFactor_addMeanDriver`, `statFactor_nonlinMean`,
  `statFactor_inventory` — the factorisation and the Lipschitz bounds in the statistic.
-/

open MeasureTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

namespace APosteriori
open MVFBSDEJ APosteriori APosteriori.CoupledFBSDEJ

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-! ### The linear benchmark -/

section Linear

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
  (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)

/-- The drift of the linear benchmark at a state statistic `s`, `ā G⁺G s − β₁ Gᵀ y`. -/
noncomputable def benchStatB (_ : ℝ) (θ : TupleH ν n m d)
    (s : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  abar • kerPerpProj G s - β₁ • ContinuousLinearMap.adjoint (GX G) θ.2.1

/-- The driver of the linear benchmark at a state statistic `s`, `β₂ G x + c̄ G s`. -/
noncomputable def benchStatF (_ : ℝ) (θ : TupleH ν n m d)
    (s : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  β₂ • GX G θ.1 + cbar • GX G s

/-- The terminal function of the linear benchmark at a terminal statistic `s`, `G x + Ḡ G s`. -/
noncomputable def benchStatG (x s : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  GX G x + Gbar • GX G s

variable {G abar cbar Gbar β₁ β₂ σ₀ h₀}

/-- **The linear benchmark reads the law through the means**: with the statistic `m_X(μ)` at
every node and the barycentre at the terminal time, `b̃, f̃, g̃` are Lipschitz in the statistic
with the constants `|ā|`, `|c̄| ‖G‖` and `|Ḡ| ‖G‖`. -/
theorem statFactor_bench (T : ℝ) (N : ℕ) :
    StatFactor (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T N
      (fun _ μ => (tupleMean μ).1) barycentre (benchStatB (ν := ν) (d := d) G abar β₁)
      (benchStatF (ν := ν) (d := d) G cbar β₂) (benchStatG G Gbar) |abar|
      (|cbar| * ‖GX G‖) (|Gbar| * ‖GX G‖) where
  b_eq _ _ _ := rfl
  f_eq _ _ _ := rfl
  g_eq _ _ := rfl
  b_lip i θ x y := by
    have e : benchStatB (ν := ν) (d := d) G abar β₁ (gridPt T N i) θ x
        - benchStatB G abar β₁ (gridPt T N i) θ y = abar • kerPerpProj G (x - y) := by
      simp only [benchStatB, map_sub, smul_sub]
      abel
    rw [e, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_kerPerpProj_le G _) (abs_nonneg _)
  f_lip i θ x y := by
    have e : benchStatF (ν := ν) (d := d) G cbar β₂ (gridPt T N i) θ x
        - benchStatF G cbar β₂ (gridPt T N i) θ y = cbar • GX G (x - y) := by
      simp only [benchStatF, map_sub, smul_sub]
      abel
    rw [e, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((GX G).le_opNorm _) (abs_nonneg _)
  g_lip x y z := by
    have e : benchStatG G Gbar x y - benchStatG G Gbar x z = Gbar • GX G (y - z) := by
      simp only [benchStatG, map_sub, smul_sub]
      abel
    rw [e, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((GX G).le_opNorm _) (abs_nonneg _)
  b_meas i x := by
    unfold benchStatB
    exact (continuous_const.sub (((ContinuousLinearMap.adjoint (GX G)).continuous.comp
      (continuous_fst.comp continuous_snd)).const_smul β₁)).measurable
  f_meas i x := by
    unfold benchStatF
    exact ((((GX G).continuous.comp continuous_fst).const_smul β₂).add
      continuous_const).measurable
  g_meas y := by
    unfold benchStatG
    exact ((GX G).continuous.add continuous_const).measurable

end Linear

/-! ### A driver term in the state mean -/

section MeanDriver

variable {W : Type*} [NormedAddCommGroup W]
  {C : Coeffs ν n m d} {T : ℝ} {N : ℕ}
  {SN : P2 (EuclideanSpace ℝ (Fin n)) → W}
  {bt : ℝ → TupleH ν n m d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {ft : ℝ → TupleH ν n m d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {gt : EuclideanSpace ℝ (Fin n) → W → EuclideanSpace ℝ (Fin m)} {Kb Kf Kg : ℝ}

/-- A driver term `φ(m_X(μ))`, `K`-Lipschitz, keeps the factorisation through the state mean
and adds `K` to the Lipschitz constant of the driver. -/
theorem statFactor_addMeanDriver
    (hS : StatFactor C T N (fun _ μ => (tupleMean μ).1) SN bt ft gt Kb Kf Kg)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : ℝ}
    (hφ : ∀ x y, ‖φ x - φ y‖ ≤ K * ‖x - y‖) :
    StatFactor (C.addMeanDriver φ) T N (fun _ μ => (tupleMean μ).1) SN bt
      (fun t θ s => ft t θ s + φ s) gt Kb (Kf + K) Kg where
  b_eq := hS.b_eq
  f_eq i θ μ := by
    simp only [Coeffs.addMeanDriver]
    rw [hS.f_eq]
  g_eq := hS.g_eq
  b_lip := hS.b_lip
  f_lip i θ x y := by
    have e : ft (gridPt T N i) θ x + φ x - (ft (gridPt T N i) θ y + φ y)
        = (ft (gridPt T N i) θ x - ft (gridPt T N i) θ y) + (φ x - φ y) := by abel
    rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hS.f_lip i θ x y) (hφ x y))
  g_lip := hS.g_lip
  b_meas := hS.b_meas
  f_meas i x := (hS.f_meas i x).add_const _
  g_meas := hS.g_meas

end MeanDriver

/-! ### The benchmark with nonlinear mean dependence -/

section NonlinearMean

/-- The driver term `λ tanh(m / 0.5)` is `2 |λ|`-Lipschitz. -/
theorem norm_nonlinMeanDriver_sub_le (lam : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖nonlinMeanDriver lam x - nonlinMeanDriver lam y‖ ≤ 2 * |lam| * ‖x - y‖ := by
  rw [norm_fin_one, norm_fin_one, PiLp.sub_apply, PiLp.sub_apply, nonlinMeanDriver_apply,
    nonlinMeanDriver_apply, ← mul_sub, abs_mul]
  have h := lipschitzWith_tanh.dist_le_mul (x 0 / (1 / 2)) (y 0 / (1 / 2))
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    show x 0 / (1 / 2) - y 0 / (1 / 2) = 2 * (x 0 - y 0) by ring, abs_mul, abs_two] at h
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg lam)]

variable [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]

/-- **The benchmark with nonlinear mean dependence reads the law through the means**: the
constants are `0.2`, `0.2 + 2 |λ|` and `0.2`. -/
theorem statFactor_nonlinMean (lam T : ℝ) (N : ℕ) :
    StatFactor (nonlinMeanCoeffs ν lam) T N (fun _ μ => (tupleMean μ).1) barycentre
      (benchStatB (ν := ν) (d := 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) 1)
      (fun t θ s => benchStatF (ν := ν) (d := 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) 1 t θ s
        + nonlinMeanDriver lam s)
      (benchStatG (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5)) |1 / 5|
      (|1 / 5| * ‖GX (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ + 2 * |lam|)
      (|1 / 5| * ‖GX (1 : Matrix (Fin 1) (Fin 1) ℝ)‖) :=
  statFactor_addMeanDriver (statFactor_bench T N) (norm_nonlinMeanDriver_sub_le lam)

end NonlinearMean

/-! ### The scalar inventory benchmark -/

section Inventory

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] (κ abar R Q Qbar QT QbarT : ℝ)

/-- The statistic `(m_X(μ), m_Y(μ)) ∈ ℝ²` of the scalar inventory benchmark. -/
noncomputable def inventoryStat (μ : P2 (TupleH ν 1 1 d)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(tupleMean μ).1 0, (tupleMean μ).2.1 0]

/-- The drift of the inventory benchmark at a statistic `s = (s_X, s_Y)`,
`−κ x − ā s_X − R⁻¹ y`. -/
noncomputable def inventoryStatB (_ : ℝ) (θ : TupleH ν 1 1 d) (s : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  -(κ • θ.1) - abar • EuclideanSpace.single 0 (s 0) - R⁻¹ • θ.2.1

/-- The driver of the inventory benchmark at a statistic `s = (s_X, s_Y)`,
`−κ y − ā s_Y + Q (x − s_X) + Q̄ s_X`. -/
noncomputable def inventoryStatF (_ : ℝ) (θ : TupleH ν 1 1 d) (s : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  -(κ • θ.2.1) - abar • EuclideanSpace.single 0 (s 1)
    + Q • (θ.1 - EuclideanSpace.single 0 (s 0)) + Qbar • EuclideanSpace.single 0 (s 0)

/-- The terminal function of the inventory benchmark at a terminal statistic `s`,
`Q_T (x − s) + Q̄_T s`. -/
noncomputable def inventoryStatG (x s : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  QT • (x - s) + QbarT • s

theorem eq_single_zero (x : EuclideanSpace ℝ (Fin 1)) : x = EuclideanSpace.single 0 (x 0) := by
  ext i
  fin_cases i
  simp

theorem norm_single_zero_sub (a b : ℝ) :
    ‖EuclideanSpace.single (0 : Fin 1) a - EuclideanSpace.single 0 b‖ = |a - b| := by
  have e : EuclideanSpace.single (0 : Fin 1) a - EuclideanSpace.single 0 b
      = EuclideanSpace.single 0 (a - b) := by
    ext i
    fin_cases i
    simp
  rw [e]
  simp

theorem abs_apply_le_norm_two (s : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) : |s k| ≤ ‖s‖ := by
  have h := PiLp.norm_apply_le s k
  rwa [Real.norm_eq_abs] at h

variable {κ abar R Q Qbar QT QbarT}
variable {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}

/-- **The scalar inventory benchmark reads the law through the means**: with the statistic
`(m_X(μ), m_Y(μ)) ∈ ℝ²` at every node and the barycentre at the terminal time, `b̃, f̃, g̃` are
Lipschitz in the statistic with the constants `|ā|`, `|ā| + |Q̄ − Q|` and `|Q̄_T − Q_T|`. -/
theorem statFactor_inventory (T : ℝ) (N : ℕ) :
    StatFactor (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T N
      (fun _ μ => inventoryStat μ) barycentre (inventoryStatB (ν := ν) (d := d) κ abar R)
      (inventoryStatF (ν := ν) (d := d) κ abar Q Qbar) (inventoryStatG QT QbarT) |abar|
      (|abar| + |Qbar - Q|) |QbarT - QT| where
  b_eq i θ μ := by
    simp only [inventoryCoeffs, inventoryStatB, inventoryStat, Matrix.cons_val_zero]
    rw [← eq_single_zero]
  f_eq i θ μ := by
    simp only [inventoryCoeffs, inventoryStatF, inventoryStat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← eq_single_zero, ← eq_single_zero]
  g_eq _ _ := rfl
  b_lip i θ x y := by
    have e : inventoryStatB (ν := ν) (d := d) κ abar R (gridPt T N i) θ x
        - inventoryStatB κ abar R (gridPt T N i) θ y
        = -(abar • (EuclideanSpace.single 0 (x 0) - EuclideanSpace.single 0 (y 0))) := by
      simp only [inventoryStatB, smul_sub]
      abel
    rw [e, norm_neg, norm_smul, Real.norm_eq_abs, norm_single_zero_sub, ← PiLp.sub_apply]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_norm_two _ 0) (abs_nonneg _)
  f_lip i θ x y := by
    have e : inventoryStatF (ν := ν) (d := d) κ abar Q Qbar (gridPt T N i) θ x
        - inventoryStatF κ abar Q Qbar (gridPt T N i) θ y
        = -(abar • (EuclideanSpace.single 0 (x 1) - EuclideanSpace.single 0 (y 1)))
          + (Qbar - Q) • (EuclideanSpace.single 0 (x 0) - EuclideanSpace.single 0 (y 0)) := by
      simp only [inventoryStatF, smul_sub, sub_smul]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_single_zero_sub,
      norm_single_zero_sub, ← PiLp.sub_apply, ← PiLp.sub_apply, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_apply_le_norm_two _ 1) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (abs_apply_le_norm_two _ 0) (abs_nonneg _))
  g_lip x y z := by
    have e : inventoryStatG QT QbarT x y - inventoryStatG QT QbarT x z
        = (QbarT - QT) • (y - z) := by
      simp only [inventoryStatG, smul_sub, sub_smul]
      abel
    rw [e, norm_smul, Real.norm_eq_abs]
  b_meas i x := by
    unfold inventoryStatB
    exact (((continuous_fst.const_smul κ).neg.sub continuous_const).sub
      ((continuous_fst.comp continuous_snd).const_smul R⁻¹)).measurable
  f_meas i x := by
    unfold inventoryStatF
    exact ((((continuous_fst.comp continuous_snd).const_smul κ).neg.sub continuous_const).add
      ((continuous_fst.sub continuous_const).const_smul Q) |>.add continuous_const).measurable
  g_meas y := by
    unfold inventoryStatG
    exact (((continuous_id.sub continuous_const).const_smul QT).add continuous_const).measurable

end Inventory

end APosteriori
