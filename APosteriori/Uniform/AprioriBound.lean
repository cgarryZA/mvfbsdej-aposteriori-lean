/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkFeedbackLinear
import APosteriori.Interpolation.LinearComparison
import APosteriori.StateIncrement

/-!
# The size of a solution in terms of the data

Under Assumptions 2.2–2.5 the `𝒮`-size of a solution `(X, Y, Z, U)` is at most the stability
constant times `𝔼|ξ₀|² + |g(0, δ₀)|² + 2 ∫₀ᵀ ∑_ψ |ψ(s, 0, δ₀)|² ds`: compare the solution with the
zero solution of the linear equations with zero data.

## Main statements

* `SolutionSEnl.supSize_le_data` — the bound.
* `SolutionSEnl.sup_lintegral_le_supSize` — the second moments are below the size.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Spec
open APosteriori.WellPosedness.System
open MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.Law
open MVFBSDEJ.WellPosedness.BrownianPoisson
open LevyStochCalc LevyStochCalc.Driver.LevyDriver LevyStochCalc.Probability

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T L α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **The a priori bound of a solution by the data**: under Assumptions 2.2–2.5 the size
`𝔼 sup_t |X_t|² + 𝔼 sup_t |Y_t|² + 𝔼 ∫₀ᵀ (|Z|²_F + ‖U‖²) dt` of a solution in `𝒮` is at most the
stability constant times `𝔼|ξ₀|² + |g(0, δ₀)|² + 2 ∫₀ᵀ ∑_ψ |ψ(s, 0, δ₀)|² ds`. -/
theorem SolutionSEnl.supSize_le_data (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ)
    (hT : 0 < T) (hJ : JointBorel T C) (horig : OriginValues T C)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C) :
    supSize P ν T X Y Z U
      ≤ ENNReal.ofReal (aprioriConst T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖
          (sMin G ^ 2)⁻¹ α β₁ β₂ 1)
        * (∫⁻ ω, esq (fun i => ξ₀ i ω) ∂P + ‖C.g 0 (P2.dirac 0)‖ₑ ^ 2
          + 2 * ∫⁻ s in Set.Icc (0 : ℝ) T, originSq C s) := by
  obtain ⟨X₁, Y₁, hX₁, hY₁, h₁⟩ := h.toPaperWeakSolution.exists_solves hT
  have hYz : ∀ _ : Fin m, LinearBSDEJ D (enlJoint 𝒢₀ D h𝒢₀)
      (isBrownianFiltration_enlJoint D h𝒢₀ hind₀) (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) T
      (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) := fun _ =>
    LinearBSDEJ.zero hT.le
  have hXz : ∀ _ : Fin n, LinearFSDEJ D (enlJoint 𝒢₀ D h𝒢₀)
      (isBrownianFiltration_enlJoint D h𝒢₀ hind₀) (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) T
      (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) := fun _ => by
    simpa using (LinearBSDEJ.zero (D := D) (ℱ := enlJoint 𝒢₀ D h𝒢₀)
      (hℱW := isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
      (hℱN := isPoissonFiltration_enlJoint D h𝒢₀ hind₀) hT.le).linearFSDEJ
      (ξ₀ := fun _ => 0) (ae_eq_refl _) hT.le
  have hC : CoeffBorel T C := (jointBorel_iff.mp hJ).1.toCoeffBorel
  have hL := h23.interior.diagonalLipschitz_two_mul
  have hO : ∫⁻ s in Set.Icc (0 : ℝ) T, originSq C s ≠ ⊤ :=
    (lintegral_originSq_lt_top (originValues_iff_coeffOrigin.mp horig)).ne
  have hterm : ∀ k (ω : Ω), terminalVal P T C (fun (_ : Fin n) (_ : ℝ) (_ : Ω) => (0 : ℝ)) k ω
      = C.g 0 (P2.dirac 0) k := fun k ω => by
    have h0 : (WithLp.toLp 2 fun _ : Fin n => (0 : ℝ)) = 0 := rfl
    rw [terminalVal, h0, lawP2_const_zero]
  have hcmp := h₁.supSize_sub_linear_le hXz hYz hC hJ.measurable_g_section
    (crossWitnessEnl D h𝒢₀ hind₀) (hF0_enlJoint D h𝒢₀)
    (fun _ hs h0 => measurableSet_enlJoint_of_null D h𝒢₀ hs h0) hT hL hO
    (fun _ => stronglyMeasurable_const) (fun k => by
      simp only [hterm]
      exact memLp_const _)
    (lipTerminal_iff_terminalLipschitz.mp h23.terminal).two_mul
    (inv_nonneg.mpr (sq_nonneg (sMin G))) (gCoerciveForward_of_rank hG)
    (gCoerciveBackward_of_rank hG) h25.constants h25.diagonalMonotone h25.terminalMonotone
  simp only [sub_zero, Pi.zero_apply] at hcmp
  rw [supSize_eq_of_eqOn (P := P) (ν := ν) hX₁ hY₁ Z U] at hcmp
  refine hcmp.trans (mul_le_mul_right ?_ _)
  have hΘ := ProgTuple.of_legs hXz hYz
  have hE := hΘ.coeffEnergy_le (by simp [Brownian.Ito.energy]) (by simp [Brownian.Ito.energy])
    (hC.crossEval hΘ) hL
  have hg : ∫⁻ ω, esq (fun k => terminalVal P T C
      (fun (_ : Fin n) (_ : ℝ) (_ : Ω) => (0 : ℝ)) k ω) ∂P = ‖C.g 0 (P2.dirac 0)‖ₑ ^ 2 := by
    simp only [hterm, lintegral_const, measure_univ, mul_one]
    exact esq_eq_enorm_sq _
  unfold dataSize
  rw [hg]
  simp only [Brownian.Ito.energy, Poisson.Compensated.markedEnergy, Pi.zero_apply, nnnorm_zero,
    ENNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, lintegral_zero,
    Finset.sum_const_zero, add_zero, mul_zero, zero_add] at hE
  simp only [add_assoc] at hE ⊢
  gcongr
  exact hE

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] [IsProbabilityMeasure P] in
/-- The second moments `sup_t 𝔼|X_t|² + sup_t 𝔼|Y_t|²` are at most the size of the tuple. -/
theorem sup_lintegral_le_supSize :
    (⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P)
        + ⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P
      ≤ supSize P ν T X Y Z U := by
  refine (add_le_add (iSup_lintegral_stateVec_le X) (iSup_lintegral_stateVec_le Y)).trans ?_
  rw [supSize, add_assoc]
  exact le_self_add

end APosteriori
