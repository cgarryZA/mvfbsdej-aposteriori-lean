/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Uniform.MatchingCells
import APosteriori.Uniform.MatchingCoords
import APosteriori.Uniform.MatchingEnergy
import APosteriori.Uniform.MatchingFlow

/-!
# Path regularity along matching data with an explicit constant

For admissible matching data, `Reg(τ) ≤ C τ` along every solution with `C` an explicit function of
the dimensions, `T, L, κ, G`, a bound `A` of the stability constants, a bound `S` of `|σ₀|²` and
`‖H₀‖²` and a bound `F` of the energies of the drift and of the driver.

## Main definitions

* `matchingFlowConst`, `matchingCellConst`, `matchingRegConst` — the constants.

## Main statements

* `MatchingData.Admissible.regState_add_cellDefect_le` — the estimate.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc Topology
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.BrownianPoisson
open MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.Existence
open LevyStochCalc.BSDEJ.HilbertCell LevyStochCalc.Poisson.Compensated LevyStochCalc.Probability

universe u v w

/-- The Lipschitz constant `max √A L` of the decoupling flow. -/
noncomputable def matchingFlowConst (A L : ℝ) : ℝ≥0 := max (Real.toNNReal √A) (Real.toNNReal L)

/-- The constant `K² + 2 c T` of the energy of the shifted differences of the flow, `K` the
Lipschitz constant of the flow. -/
noncomputable def matchingCellConst {n m : ℕ} (T L κ A : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  matchingFlowConst A L ^ 2 + 2 * (matchingFlowConst A L * (matchingFlowConst A L * (n * ((1
    + κ * ‖GX Gᵀ‖) * L * (2 * (√A * (1 + κ * ‖GX Gᵀ‖ * matchingFlowConst A L)))))
    + m * (L * (2 * (√A * (1 + κ * ‖GX Gᵀ‖ * matchingFlowConst A L)))))) * T

/-- The constant of the path regularity along matching data. -/
noncomputable def matchingRegConst {n m : ℕ} (d : ℕ) (T L κ A : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (S F : ℝ≥0∞) : ℝ≥0∞ :=
  (2 * ∑ _i : Fin n, 3 * ((2 + 2 * n * ‖κ • GX Gᵀ‖ₑ ^ 2) * F + d * ∑ _j : Fin d, S + S)
    + (2 * ‖κ • GX Gᵀ‖ₑ ^ 2 + 1) * ∑ _k : Fin m, 3 * (F
      + d * ∑ _j : Fin d, 2 * (ENNReal.ofReal (matchingCellConst T L κ A G) * S)
      + 2 * ((ENNReal.ofReal (matchingCellConst T L κ A G) + matchingFlowConst A L ^ 2) * S)))
  + (∑ _q : Fin m × Fin d, 2 * (ENNReal.ofReal (matchingCellConst T L κ A G) * S)
    + ∑ _k : Fin m,
      2 * ((ENNReal.ofReal (matchingCellConst T L κ A G) + matchingFlowConst A L ^ 2) * S))

/-- The constant of the path regularity along matching data is finite. -/
theorem matchingRegConst_ne_top {n m : ℕ} (d : ℕ) (T L κ A : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    {S F : ℝ≥0∞} (hS : S ≠ ⊤) (hF : F ≠ ⊤) : matchingRegConst d T L κ A G S F ≠ ⊤ := by
  simp only [matchingRegConst, Finset.sum_const, nsmul_eq_mul]
  finiteness

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {T L α β₁ β₂ : ℝ}
  {M : MatchingData ν n m d}

/-- **Path regularity along matching data**: for a solution of the system of admissible matching
data, the increments of the state and the cell defects of the integrands on the uniform grid of step
`τ` are at most `C τ` with the constant `matchingRegConst`. -/
theorem MatchingData.Admissible.regState_add_cellDefect_le {h𝒢₀ : 𝒢₀ ≤ mΩ}
    {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {ξ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ}
    {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}
    {γ : Fin n → ℝ → Ω → E → ℝ} (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ)
    (hZ2 : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖zMat Z ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hU2 : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖uFib ν U ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) {A : ℝ}
    (hA : ∀ s ∈ Set.Icc 0 T, Admissible.stabConst M s L α β₁ β₂ ≤ A) {S F : ℝ≥0∞}
    (hσS : ‖M.σ₀‖ₑ ^ 2 ≤ S) (hHS : ‖M.H₀‖ₑ ^ 2 ≤ S)
    (hF : ∑ i, Brownian.Ito.energy P T (driftProc P T M.coeffs X Y Z U i)
      + ∑ k, Brownian.Ito.energy P T (driverProc P T M.coeffs X Y Z U k) ≤ F) (N : ℕ) :
    regState P T N X Y + (cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (zMat Z)
        + cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (uFib ν U))
      ≤ matchingRegConst d T L M.κ A M.G S F * ENNReal.ofReal (T / N) := by
  obtain ⟨u, v, hflow⟩ := h.exists_isFlow_of_le hT D hA
  set K : ℝ≥0 := max (Real.toNNReal √A) (Real.toNNReal L) with hK
  set c : ℝ≥0∞ := ‖M.κ • GX M.Gᵀ‖ₑ ^ 2 with hc
  set cZ : ℝ≥0∞ := 2 * (ENNReal.ofReal (K ^ 2 + 2 * M.shiftConst L A K * T) * S) with hcZ
  set cU : ℝ≥0∞ := 2 * ((ENNReal.ofReal (K ^ 2 + 2 * M.shiftConst L A K * T) + K ^ 2) * S)
    with hcU
  have hHe : ∫⁻ e, ‖M.H₀ e‖ₑ ^ 2 ∂ν ≤ S := by
    refine le_trans (le_of_eq ?_) hHS
    rw [Lp.enorm_def, System.eLpNorm_two_sq]
  have hcol : ∀ j, ‖M.noiseCol j‖ₑ ^ 2 ≤ S := fun j => by
    refine le_trans ?_ hσS
    have h1 := enorm_toLp_sq fun i => M.σ₀ (i, j)
    have h2 := enorm_toLp_sq fun p => M.σ₀ p
    change ‖(WithLp.toLp 2 fun i => M.σ₀ (i, j) : EuclideanSpace ℝ (Fin n))‖ₑ ^ 2
      ≤ ‖(WithLp.toLp 2 fun p => M.σ₀ p : EuclideanSpace ℝ (Fin n × Fin d))‖ₑ ^ 2
    rw [h1, h2, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
      (f := fun j => (‖M.σ₀ (i, j)‖₊ : ℝ≥0∞) ^ 2) (fun _ _ => zero_le) (Finset.mem_univ j)
  have hZ : ∀ k j, ∀ N : ℕ,
      cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (fun ω s => Z k s ω j) ≤ cZ * ENNReal.ofReal (T / N)
      ∧ ∀ i < N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖Z k s ω j‖ₑ ^ 2
        ∂volume ∂P ≤ cZ * ENNReal.ofReal (T / N) := fun k j N => by
    have key := hflow.cellDefect_brownian_le (hind₀ := hind₀) h hT hsol hA k j N
    have hle : 2 * (ENNReal.ofReal (K ^ 2 + 2 * M.shiftConst L A K * T) * ‖M.noiseCol j‖ₑ ^ 2)
        ≤ cZ := mul_le_mul_right (mul_le_mul_right (hcol j) _) _
    exact ⟨key.1.trans (mul_le_mul_left hle _), fun i hi =>
      (key.2 i hi).trans (mul_le_mul_left hle _)⟩
  have hU : ∀ k, ∀ N : ℕ,
      cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (fun ω s => l2Class ν (U k s ω))
        ≤ cU * ENNReal.ofReal (T / N)
      ∧ ∀ i < N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ‖l2Class ν (U k s ω)‖ₑ ^ 2 ∂volume ∂P ≤ cU * ENNReal.ofReal (T / N) := fun k N => by
    have key := hflow.cellDefect_jump_le (hind₀ := hind₀) h hT hsol hA k N
    have hle : 2 * ((ENNReal.ofReal (K ^ 2 + 2 * M.shiftConst L A K * T) + K ^ 2)
        * ∫⁻ e, ‖M.H₀ e‖ₑ ^ 2 ∂ν) ≤ cU := mul_le_mul_right (mul_le_mul_right hHe _) _
    exact ⟨key.1.trans (mul_le_mul_left hle _), fun i hi =>
      (key.2 i hi).trans (mul_le_mul_left hle _)⟩
  have hEB : ∀ i, ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖M.stateDrift T X Y i ω s‖ₑ ^ 2 ∂volume ∂P
      ≤ (2 + 2 * n * c) * F := fun i =>
    (Finset.single_le_sum (f := fun i => ∫⁻ ω, ∫⁻ s in Set.Icc 0 T,
      ‖M.stateDrift T X Y i ω s‖ₑ ^ 2 ∂volume ∂P) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans ((MatchingData.sum_energy_stateDrift_le hsol).trans
        (mul_le_mul_right hF _))
  have hEF : ∀ k, ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖driverProc P T M.coeffs X Y Z U k ω s‖ₑ ^ 2
      ∂volume ∂P ≤ F := fun k =>
    (Finset.single_le_sum (f := fun k => Brownian.Ito.energy P T
      (driverProc P T M.coeffs X Y Z U k)) (fun _ _ => zero_le)
      (Finset.mem_univ k)).trans (le_add_self.trans hF)
  have h1 := MatchingData.SolvesEnl.regState_le_of_coords (hind₀ := hind₀) hT hsol
    (CZ := fun _ _ => cZ) (CU := fun _ => cU) hZ hU N
  have h2 := MatchingData.SolvesEnl.cellDefect_le_of_coords (hind₀ := hind₀) hT hsol
    hZ2 hU2 (CZ := fun _ _ => cZ) (CU := fun _ => cU) hZ hU N
  have e : matchingRegConst d T L M.κ A M.G S F
      = (2 * ∑ _i : Fin n, 3 * ((2 + 2 * n * c) * F + d * ∑ _j : Fin d, S + S)
        + (2 * c + 1) * ∑ _k : Fin m, 3 * (F + d * ∑ _j : Fin d, cZ + cU))
        + (∑ _q : Fin m × Fin d, cZ + ∑ _k : Fin m, cU) := rfl
  rw [e, add_mul]
  refine add_le_add (h1.trans (mul_le_mul_left ?_ _)) h2
  have hσe : ∀ i j, ‖M.σ₀ (i, j)‖ₑ ^ 2 ≤ S := fun i j =>
    (pow_le_pow_left' (PiLp.enorm_apply_le M.σ₀ (i, j)) 2).trans hσS
  have hHi : ∀ i, ∫⁻ e, ‖M.H₀ e i‖ₑ ^ 2 ∂ν ≤ S := fun i =>
    (lintegral_mono fun e => pow_le_pow_left' (PiLp.enorm_apply_le (M.H₀ e) i) 2).trans hHe
  refine add_le_add (mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _)
    (mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) _)
  · gcongr with j
    · exact hEB i
    · exact hσe i j
    · exact hHi i
  · gcongr
    exact hEF k

end APosteriori
