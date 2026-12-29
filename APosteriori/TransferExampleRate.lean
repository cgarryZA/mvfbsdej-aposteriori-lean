/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Channels
import APosteriori.Spec.Preamble6
import APosteriori.TransferExampleSolution
import LevyStochCalc.BSDEJ.HilbertCellAffine
import MVFBSDEJ.WellPosedness.Remarks.CouplingFormIntegrable
import MVFBSDEJ.WellPosedness.Remarks.UniformVariable

/-!
# Transfer of a Brownian integrand to the jump integrand: the cell errors

The enlarged system satisfies the assumptions of the well-posedness theorem when the system without
jumps does, so its solution is the one constructed from `(X¹, Y¹, Z¹)`. Its jump integrand is
`(0, (c/2) Z¹)`, and its cell-projection error is `c²/4` times that of `Z¹`.

## Main statements

* `assumptions_transfer` — the assumptions pass to the enlarged system.
* `exists_ae_eq_transfer` — every solution of the enlarged system is the constructed one.
* `cellDefect_uFib_transfer` — `Reg_U = (c²/4) Reg_Z`.
* `exists_cellDefect_zMat_le_of_transfer` — a first-order bound for `Reg_U` gives one for `Reg_Z`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace APosteriori

open MVFBSDEJ.Law MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System
  MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.BrownianPoisson
  APosteriori.WellPosedness APosteriori.WellPosedness.System APosteriori.WellPosedness.Enlarged
  APosteriori.WellPosedness.Spec LevyStochCalc LevyStochCalc.Driver
  LevyStochCalc.Probability LevyStochCalc.BSDEJ.HilbertCell

universe u v w

/-- The isometry `z ↦ (e ↦ (0, z))` of `ℝ` into `L²(ν; ℝ²)`, for a probability measure `ν`. -/
noncomputable def constUIsometry {E : Type v} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] :
    EuclideanSpace ℝ (Fin 1 × Fin 1) →ₗᵢ[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 ν where
  toFun z := constU ν (z (0, 0))
  map_add' z z' := by
    rw [constU, constU, constU, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  map_smul' r z := by
    change Lp.constₗ 2 ν ℝ _ = r • Lp.constₗ 2 ν ℝ _
    rw [← map_smul]
    congr 1
    ext i
    fin_cases i <;> simp
  norm_map' z := by
    change ‖constU ν (z (0, 0))‖ = ‖z‖
    rw [norm_constU]
    simp [EuclideanSpace.norm_eq, Fintype.sum_prod_type, Real.sqrt_sq_eq_abs]

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [IsProbabilityMeasure ν]
  {T c L α β₁ β₂ : ℝ} {C₁ : Coeffs (0 : Measure E) 1 1 1} {ξ₁ : Ω → EuclideanSpace ℝ (Fin 1)}

/-- **The assumptions pass to the enlarged system.** If the scalar system without jumps satisfies
Assumptions 2.2, 2.3 and 2.5 with `G = 1` and constants `L`, `α, β₁, β₂` for the Brownian part of
`D`, and `0 < c < min {1, β₁}`, then the enlarged system satisfies them for `D`, with `G = I₂`,
initial value `(X¹_0, 0)` and constants `L + |c| + 1`, `min {α, 1}`, `min {β₁, 1} − c/2`,
`min {β₂, 1}`. -/
theorem assumptions_transfer (D : LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ) (hT : 0 < T)
    (hJ : JointBorel T C₁) (h22 : Assumption22 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T C₁ ξ₁)
    (h23 : Assumption23 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T L C₁)
    (h25 : Assumption25 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T (1 : Matrix (Fin 1) (Fin 1) ℝ)
      α β₁ β₂ C₁) (hc0 : 0 < c) (hc : c < min 1 β₁) :
    JointBorel T (transferCoeffs ν c C₁)
      ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T (transferCoeffs ν c C₁) (fun ω => snocX (ξ₁ ω) 0)
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T (L + |c| + 1) (transferCoeffs ν c C₁)
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (min α 1) (min β₁ 1 - c / 2) (min β₂ 1) (transferCoeffs ν c C₁) := by
  have hU := supportsUniform_enlJoint (brownianPart D) h𝒢₀ one_pos
  have hU' := supportsUniform_enlJoint D h𝒢₀ one_pos
  obtain ⟨hL, hI, hLT⟩ := assumption23_iff.mp h23
  have hI' := (diagonalLipschitzH_congr_basis (jointBorel_iff.mp hJ).1.toCoeffBorel hU hU').mp hI
  have hLT' := (terminalLipschitz_congr_basis hJ.measurable_g_section hU hU' hT).mp hLT
  have h25' := (assumption25_congr_basis hJ hU hU' hT).mp h25
  have hJ' : JointBorel T (transferCoeffs ν c C₁) := jointBorel_transfer hJ
  have h23' : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T (L + |c| + 1) (transferCoeffs ν c C₁) :=
    assumption23_iff.mpr ⟨by positivity,
      hI'.mono fun t ht => diagonalLipschitzHAt_transfer hL ht,
      terminalLipschitz_transfer hL hLT'⟩
  have hs : Continuous fun a : EuclideanSpace ℝ (Fin 1) => snocX a 0 := by fun_prop
  refine ⟨hJ', ⟨?_, ?_, originValues_transfer h22.origin⟩, h23',
    Assumption25.of_monotone hJ' h23' (constants_transfer h25.constants hc hc0)
      (diagonalMonotone_transfer hc0.le hJ hL hI' h25'.diagonalMonotone)
      (terminalMonotone_transfer hJ hLT' h25'.terminalMonotone)⟩
  · exact (hs.comp_stronglyMeasurable h22.initial_meas).mono (enlJoint_brownianPart_le D h𝒢₀ 0)
  · exact h22.initial_memLp.of_le (hs.comp_aestronglyMeasurable
      h22.initial_memLp.aestronglyMeasurable)
      (ae_of_all _ fun ω => (norm_snocX_le _ 0).trans (by simp))

section Identification

variable {X₁ Y₁ : Fin 1 → ℝ → Ω → ℝ} {Z₁ : Fin 1 → ℝ → Ω → Fin 1 → ℝ}
  {U₁ γ₁ : Fin 1 → ℝ → Ω → E → ℝ} {X Y : Fin 2 → ℝ → Ω → ℝ} {Z : Fin 2 → ℝ → Ω → Fin 1 → ℝ}
  {U γ : Fin 2 → ℝ → Ω → E → ℝ}

/-- **Every solution of the enlarged system is the constructed one**: with `(X¹, Y¹, Z¹)` the
solution of the system without jumps and `R` the solution of
`dR_t = −R_t dt + ∫_E (c/2) Z¹_t Ñ(dt, de)`, `R_0 = 0`, it is `X = (X¹, R)`, `Y = (Y¹, R)`,
`Z = (Z¹, 0)`, `U = (0, (c/2) Z¹)`. -/
theorem exists_ae_eq_transfer (D : LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hT : 0 < T)
    (hJ : JointBorel T C₁) (h22 : Assumption22 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T C₁ ξ₁)
    (h23 : Assumption23 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T L C₁)
    (h25 : Assumption25 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T (1 : Matrix (Fin 1) (Fin 1) ℝ)
      α β₁ β₂ C₁) (hc0 : 0 < c) (hc : c < min 1 β₁)
    (h₁ : SolutionSEnl (brownianPart D) h𝒢₀ (indep_brownianPart D hind₀) T C₁
      (fun i ω => ξ₁ ω i) X₁ Y₁ Z₁ U₁ γ₁)
    (h : SolutionSEnl D h𝒢₀ hind₀ T (transferCoeffs ν c C₁) (fun i ω => snocX (ξ₁ ω) 0 i)
      X Y Z U γ) :
    ∃ R : ℝ → Ω → ℝ, LinearFSDEJ D (enlJoint 𝒢₀ D h𝒢₀)
        (isBrownianFiltration_enlJoint D h𝒢₀ hind₀) (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) T
        (fun _ => 0) (fun ω s => (Set.Icc 0 T).indicator (fun s => -R s ω) s) R (fun _ _ _ => 0)
        (fun s ω _ => c / 2 * Z₁ 0 s ω 0)
      ∧ (∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, X 0 t ω = X₁ 0 t ω ∧ X 1 t ω = R t ω
          ∧ Y 0 t ω = Y₁ 0 t ω ∧ Y 1 t ω = R t ω)
      ∧ (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
          Z 0 s ω 0 = Z₁ 0 s ω 0 ∧ Z 1 s ω 0 = 0
            ∧ ∀ᵐ e ∂ν, U 0 s ω e = 0 ∧ U 1 s ω e = c / 2 * Z₁ 0 s ω 0) := by
  obtain ⟨hJ', h22', h23', h25'⟩ := assumptions_transfer D h𝒢₀ hT hJ h22 h23 h25 hc0 hc
  obtain ⟨R, X', Y', Z', U', hR, hX', hY', hZ', hU', h'⟩ :=
    exists_solutionSEnl_transfer (c := c) D h𝒢₀ hind₀ hT hJ h₁
  have hG : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = min 2 2 := by simp [Matrix.rank_one]
  obtain ⟨hX, hY, hZ, hU⟩ := (APosteriori.Spec.exists_solutionSEnl_unique_of_assumptions D h𝒢₀
    hind₀ one_pos hT hJ' h22' h23' hG h25').2 X _ Y _ Z Z' U U' γ _ h h'
  have hw := h.toPaperWeakSolution.toPaperWeakTuple
  have hw' := h'.toPaperWeakSolution.toPaperWeakTuple
  refine ⟨R, hR, ?_, ?_⟩
  · filter_upwards [hX 0, hX 1, hY 0, hY 1] with ω h0 h1 h2 h3 t ht
    refine ⟨(h0 t ht).trans ?_, h1 t ht, (h2 t ht).trans ?_, h3 t ht⟩
    · exact congrFun (hX' 0 t ht) ω
    · exact congrFun (hY' 0 t ht) ω
  · have eZ : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
        Z k s ω 0 = transferZ Z₁ k s ω 0 := fun k => by
      have h1 := ae_ae_eq_of_energy_sub_eq_zero (measurable_Z_of_tuple hw k 0)
        (measurable_Z_of_tuple hw' k 0) (hZ k 0)
      have h2 := Measure.ae_ae_of_ae_prod (hZ' k 0)
      filter_upwards [h1, h2] with ω h1 h2
      filter_upwards [h1, h2] with s h1 h2
      exact h1.trans h2.symm
    have eU : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), ∀ᵐ e ∂ν,
        U k s ω e = transferU E c Z₁ k s ω e := fun k => by
      have h1 := ae_eq_of_markedEnergy_sub_eq_zero (measurable_U_of_tuple hw k)
        (measurable_U_of_tuple hw' k) (hU k)
      have h3 : ∀ᵐ q ∂(Poisson.Compensated.markedEnergyMeasure P ν T),
          U k q.2.1 q.1 q.2.2 = transferU E c Z₁ k q.2.1 q.1 q.2.2 := by
        filter_upwards [h1, hU' k] with q h1 h2
        exact h1.trans h2.symm
      filter_upwards [Measure.ae_ae_of_ae_prod h3] with ω h4
      exact Measure.ae_ae_of_ae_prod h4
    filter_upwards [eZ 0, eZ 1, eU 0, eU 1] with ω h0 h1 h2 h3
    filter_upwards [h0, h1, h2, h3] with s h0 h1 h2 h3
    refine ⟨h0, h1, ?_⟩
    filter_upwards [h2, h3] with e h2 h3
    exact ⟨h2, h3⟩

/-- **`Reg_U(τ) = (c²/4) Reg_Z(τ)`**: on every uniform grid the cell-projection error of the jump
integrand of the enlarged system is `c²/4` times the cell-projection error of the Brownian integrand
of the system without jumps, each over its own filtration. -/
theorem cellDefect_uFib_transfer (D : LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hT : 0 < T)
    (hJ : JointBorel T C₁) (h22 : Assumption22 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T C₁ ξ₁)
    (h23 : Assumption23 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T L C₁)
    (h25 : Assumption25 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T (1 : Matrix (Fin 1) (Fin 1) ℝ)
      α β₁ β₂ C₁) (hc0 : 0 < c) (hc : c < min 1 β₁)
    (h₁ : SolutionSEnl (brownianPart D) h𝒢₀ (indep_brownianPart D hind₀) T C₁
      (fun i ω => ξ₁ ω i) X₁ Y₁ Z₁ U₁ γ₁)
    (h : SolutionSEnl D h𝒢₀ hind₀ T (transferCoeffs ν c C₁) (fun i ω => snocX (ξ₁ ω) 0 i)
      X Y Z U γ) (N : ℕ) :
    cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (uFib ν U)
      = ENNReal.ofReal (c ^ 2 / 4)
        * cellDefect (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T N (zMat Z₁) := by
  obtain ⟨-, -, -, hae⟩ := exists_ae_eq_transfer D h𝒢₀ hind₀ hT hJ h22 h23 h25 hc0 hc h₁ h
  have hw := h₁.toPaperWeakSolution.toPaperWeakTuple
  have hm := stronglyMeasurable_zMat_of_tuple hw
  have hq := zMat_energy_lt_top hw
  set S := constUIsometry ν
  have hS : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      uFib ν U ω s = (c / 2) • S (zMat Z₁ ω s) + 0 := by
    filter_upwards [hae] with ω h0
    filter_upwards [h0] with s h1
    have h2 : (fun e k => U k s ω e) =ᵐ[ν] fun e k => transferU E c Z₁ k s ω e := by
      filter_upwards [h1.2.2] with e he
      funext k
      fin_cases k
      · exact he.1
      · exact he.2
    rw [uFib, uLift_congr_ae h2, uLift_transferU, add_zero, ← map_smul]
    rfl
  have hSm : StronglyMeasurable (Function.uncurry fun ω s => S (zMat Z₁ ω s)) :=
    S.continuous.comp_stronglyMeasurable hm
  have hSq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖S (zMat Z₁ ω s)‖ₑ ^ 2 ∂volume ∂P < ⊤ := by
    simpa only [LinearIsometry.enorm_map] using hq
  rw [cellDefect_congr_ae hT.le hS, cellDefect_smul_add_const hT hSm hSq,
    cellDefect_linearIsometry_comp hT.le hm hq,
    cellDefect_enlJoint_brownianPart D h𝒢₀ hind₀ one_pos hT hm
      (progressivelyMeasurable_zMat_of_tuple hw) hq]
  congr 2
  ring

/-- **A first-order bound for `Reg_U` of the enlarged system gives one for `Reg_Z`** of the system
without jumps, with the constant multiplied by `4/c²`. -/
theorem exists_cellDefect_zMat_le_of_transfer (D : LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hT : 0 < T)
    (hJ : JointBorel T C₁) (h22 : Assumption22 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T C₁ ξ₁)
    (h23 : Assumption23 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T L C₁)
    (h25 : Assumption25 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T (1 : Matrix (Fin 1) (Fin 1) ℝ)
      α β₁ β₂ C₁) (hc0 : 0 < c) (hc : c < min 1 β₁)
    (h₁ : SolutionSEnl (brownianPart D) h𝒢₀ (indep_brownianPart D hind₀) T C₁
      (fun i ω => ξ₁ ω i) X₁ Y₁ Z₁ U₁ γ₁)
    (h : SolutionSEnl D h𝒢₀ hind₀ T (transferCoeffs ν c C₁) (fun i ω => snocX (ξ₁ ω) 0 i)
      X Y Z U γ) {K : ℝ}
    (hK : ∀ N : ℕ, cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (uFib ν U)
      ≤ ENNReal.ofReal (K * (T / N))) (N : ℕ) :
    cellDefect (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T N (zMat Z₁)
      ≤ ENNReal.ofReal (4 / c ^ 2 * K * (T / N)) := by
  have hr : 0 < 4 / c ^ 2 := by positivity
  have h1 := hK N
  rw [cellDefect_uFib_transfer D h𝒢₀ hind₀ hT hJ h22 h23 h25 hc0 hc h₁ h N] at h1
  have h2 := mul_le_mul_right h1 (ENNReal.ofReal (4 / c ^ 2))
  rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul hr.le] at h2
  have h3 : 4 / c ^ 2 * (c ^ 2 / 4) = 1 := by
    field_simp
  rwa [h3, ENNReal.ofReal_one, one_mul, ← mul_assoc] at h2

end Identification

end APosteriori
