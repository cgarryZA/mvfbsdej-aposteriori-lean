/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Tactic.Finiteness
import APosteriori.BenchmarkRegDensity

/-!
# The path-regularity modulus of the linear benchmark is `O(τ)`

First clause of Proposition 8.2 of the a-posteriori paper: for the linear benchmark of §8.1.1
with `β₁, β₂ ≥ 0` and every solution `(X, Y, Z, U)` in the class `𝒮`, on the uniform grid
`τ = T / N`,

`Reg(τ) ≤ (C₀ + C₁ (sup_{t ≤ T} 𝔼|X_t|² + sup_{t ≤ T} 𝔼|Y_t|²)) τ`,

with constants `C₀, C₁ < ∞` that depend only on the data of the benchmark and on the horizon, not
on the solution or on `N`. In particular `Reg(τ) = O(τ)` for every solution in `𝒮`, with a
constant that depends on the solution only through its second moments.

The integrands of a solution are the deterministic feedbacks `Z_s = A(s) σ₀`, `U_s = A(s) h₀`
with `A = (I + β₁ S)⁻¹ P` (`SolutionS.bench_feedback`), which are Lipschitz on `[0, T]`; this
gives the integrand part. For the state part the expected energy density along the solution is
bounded on the horizon by the second moments of the states, the coefficients being affine in the
tuple and in the state mean. The jump channel is measured in `L²(ν)`, as in the compensated
isometry, so the intensity `ν` is only σ-finite. The affine form `Y = P X + p` of the backward
state is not used.

## Main statements

* `SolutionS.ae_lintegral_coeffDensity_bench_le` — the expected energy density of a solution of
  the benchmark is bounded on the horizon by its second moments.
* `exists_reg_bench_le` — `Reg(T / N) ≤ (C₀ + C₁ (sup 𝔼|X|² + sup 𝔼|Y|²)) T / N` for every
  solution in `𝒮`, with `C₀, C₁` independent of the solution.
* `SolutionS.reg_bench_le`, `SolutionSEnl.reg_bench_le` — `Reg(T / N) ≤ C T / N`.
-/

open MeasureTheory Filter ProbabilityTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.Stability APosteriori.WellPosedness.Stability
    MVFBSDEJ.WellPosedness.Enlarged

universe u v w

section Density

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T : ℝ}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **The expected energy density of a solution of the benchmark is bounded by its second
moments.** For `β₁, β₂ ≥ 0`, `T > 0`, a filtration with a cross witness, a solution in `𝒮`, and
bounds `|A(s) σ₀|_F ≤ B_Z`, `‖A(s) h₀‖_{L²(ν)} ≤ B_U` of the feedbacks on `[0, T]`, at almost
every `s ∈ [0, T]`,
`𝔼 g(s) ≤ K₀ + K₁ (sup_{t ≤ T} 𝔼|X_t|² + sup_{t ≤ T} 𝔼|Y_t|²)` with
`K₀ = 2 |σ₀|² + 2 ‖h₀‖² + (2 β₁² ‖G_Zᵀ‖² + 1) B_Z² + (2 β₁² ‖G_Uᵀ‖² + 1) B_U²` and
`K₁ = 2 β₂² ‖G‖² + 2 β₁² ‖Gᵀ‖² + 2 (ā² + c̄² ‖G‖²)`, `g` the energy density. -/
theorem SolutionS.ae_lintegral_coeffDensity_bench_le (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hsol : SolutionS D ℱ hℱW hℱN T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀ X Y Z U γ)
    (𝒲 : D.CrossWitness ℱ) (hT : 0 < T) {BZ BU : ℝ≥0∞}
    (hBZ : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖GZ (benchGain G β₁ β₂ T s) σ₀‖ₑ ≤ BZ)
    (hBU : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖GU (benchGain G β₁ β₂ T s) ν h₀‖ₑ ≤ BU) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∫⁻ ω, coeffDensity ν P T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) X Y Z U γ ω s ∂P
        ≤ 2 * ‖σ₀‖ₑ ^ 2 + 2 * ‖h₀‖ₑ ^ 2
            + (2 * ‖β₁‖ₑ ^ 2 * ‖ContinuousLinearMap.adjoint (GZ (d := d) G)‖ₑ ^ 2 + 1) * BZ ^ 2
            + (2 * ‖β₁‖ₑ ^ 2 * ‖ContinuousLinearMap.adjoint (GU G ν)‖ₑ ^ 2 + 1) * BU ^ 2
          + (2 * ‖β₂‖ₑ ^ 2 * ‖GX G‖ₑ ^ 2
              + 2 * ‖β₁‖ₑ ^ 2 * ‖ContinuousLinearMap.adjoint (GX G)‖ₑ ^ 2
              + 2 * (‖abar‖ₑ ^ 2 + ‖cbar‖ₑ ^ 2 * ‖GX G‖ₑ ^ 2))
            * ((⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P)
              + ⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P) := by
  obtain ⟨hZ, hU⟩ := hsol.bench_feedback hβ₁ hβ₂ 𝒲 hT
  set SX := ⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P with hSX
  set SY := ⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P with hSY
  set KX := 2 * ‖β₂‖ₑ ^ 2 * ‖GX G‖ₑ ^ 2 with hKX
  set KY := 2 * ‖β₁‖ₑ ^ 2 * ‖ContinuousLinearMap.adjoint (GX G)‖ₑ ^ 2 with hKY
  set Km := 2 * (‖abar‖ₑ ^ 2 + ‖cbar‖ₑ ^ 2 * ‖GX G‖ₑ ^ 2) with hKm
  set K0 := 2 * ‖σ₀‖ₑ ^ 2 + 2 * ‖h₀‖ₑ ^ 2
    + (2 * ‖β₁‖ₑ ^ 2 * ‖ContinuousLinearMap.adjoint (GZ (d := d) G)‖ₑ ^ 2 + 1) * BZ ^ 2
    + (2 * ‖β₁‖ₑ ^ 2 * ‖ContinuousLinearMap.adjoint (GU G ν)‖ₑ ^ 2 + 1) * BU ^ 2 with hK0
  have hKXt : KX ≠ ⊤ := by rw [hKX]; finiteness
  have hKYt : KY ≠ ⊤ := by rw [hKY]; finiteness
  have hUm := ae_all_iff.2 fun k => ae_ae_memLp_of_markedEnergy_ne_top (ν := ν)
    (measurable_U_of_tuple hsol.toPaperWeakTuple k) (hsol.U_sq k)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hsol.jump_rep, ae_ae_swap_of_ae_prod hZ,
    ae_ae_swap_of_ae_prod hU, hUm] with s hs hrep hZs hUs hUms
  have hpt : ∀ᵐ ω ∂P,
      coeffDensity ν P T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) X Y Z U γ ω s
        ≤ KX * ‖stateVec X s ω‖ₑ ^ 2 + KY * ‖stateVec Y s ω‖ₑ ^ 2
          + Km * ‖(tupleMean (lawP2 P (tupleAt ν X Y Z U s))).1‖ₑ ^ 2 + K0 := by
    filter_upwards [hrep, hZs, hUs, ae_all_iff.2 hUms] with ω hω hz hu hUmω
    refine coeffDensity_bench_le hs hω hUmω ?_ ?_
    · rw [hz]
      exact hBZ s hs
    · rw [hu]
      exact hBU s hs
  have hXm : AEMeasurable (fun ω => ‖stateVec X s ω‖ₑ ^ 2) P :=
    ((stronglyMeasurable_stateVec fun k => hsol.X_adapted k s hs).mono
      (ℱ.le s)).aestronglyMeasurable.enorm.pow_const 2
  have hXs : ∫⁻ ω, ‖stateVec X s ω‖ₑ ^ 2 ∂P ≤ SX :=
    le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) => ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P) s hs
  have hYs : ∫⁻ ω, ‖stateVec Y s ω‖ₑ ^ 2 ∂P ≤ SY :=
    le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) => ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P) s hs
  have hms := (enorm_tupleMean_fst_sq_le (ν := ν) (P := P) (Z := Z) (U := U) (Y := Y) s).trans
    hXs
  calc ∫⁻ ω, coeffDensity ν P T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) X Y Z U γ ω s ∂P
      ≤ ∫⁻ ω, (KX * ‖stateVec X s ω‖ₑ ^ 2 + KY * ‖stateVec Y s ω‖ₑ ^ 2
          + Km * ‖(tupleMean (lawP2 P (tupleAt ν X Y Z U s))).1‖ₑ ^ 2 + K0) ∂P :=
        lintegral_mono_ae hpt
    _ = KX * ∫⁻ ω, ‖stateVec X s ω‖ₑ ^ 2 ∂P + KY * ∫⁻ ω, ‖stateVec Y s ω‖ₑ ^ 2 ∂P
          + Km * ‖(tupleMean (lawP2 P (tupleAt ν X Y Z U s))).1‖ₑ ^ 2 + K0 := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
          lintegral_add_left' (hXm.const_mul KX), lintegral_const_mul' _ _ hKXt,
          lintegral_const_mul' _ _ hKYt, lintegral_const, lintegral_const, measure_univ,
          mul_one, mul_one]
    _ ≤ KX * SX + KY * SY + Km * SX + K0 := by gcongr
    _ = K0 + ((KX + Km) * SX + KY * SY) := by ring
    _ ≤ K0 + ((KX + KY + Km) * SX + (KX + KY + Km) * SY) := by
        gcongr
        · exact le_self_add
        · exact le_add_right le_add_self
    _ = K0 + (KX + KY + Km) * (SX + SY) := by ring

end Density

/-! ### The first clause of Proposition 8.2 -/

section Constants

variable {E : Type v} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {T : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
  {abar cbar Gbar β₁ β₂ : ℝ} {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

/-- **The path-regularity modulus of the linear benchmark is `O(τ)`, with the dependence on the
solution** (first clause of Proposition 8.2 of the a-posteriori paper). For `β₁, β₂ ≥ 0` and
`T > 0` there are constants `C₀, C₁ < ∞`, depending only on the data of the benchmark and on `T`,
such that every solution `(X, Y, Z, U)` of the benchmark in the class `𝒮`, over a filtration with
a cross witness, satisfies for every `N`

`Reg(T / N) ≤ (C₀ + C₁ (sup_{t ≤ T} 𝔼|X_t|² + sup_{t ≤ T} 𝔼|Y_t|²)) T / N`. -/
theorem exists_reg_bench_le (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hT : 0 < T) :
    ∃ C₀ C₁ : ℝ≥0∞, C₀ ≠ ⊤ ∧ C₁ ≠ ⊤ ∧
      ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
        {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
        {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {ξ₀ : Fin n → Ω → ℝ}
        {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
        {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ},
        SolutionS D ℱ hℱW hℱN T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀ X Y Z U γ →
        D.CrossWitness ℱ → ∀ N : ℕ,
          reg ℱ P ν T N X Y Z U
            ≤ (C₀ + C₁ * ((⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P)
              + ⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P))
              * ENNReal.ofReal (T / N) := by
  obtain ⟨KZ, hKZ⟩ := exists_lipschitzOnWith_GZ_benchGain (G := G) (T := T) hβ₁ hβ₂ σ₀
  obtain ⟨KU, hKU⟩ := exists_lipschitzOnWith_GU_benchGain (G := G) (T := T) hβ₁ hβ₂ h₀
  obtain ⟨BZ, hBZt, hBZ⟩ := exists_enorm_le_of_lipschitzOnWith hKZ
  obtain ⟨BU, hBUt, hBU⟩ := exists_enorm_le_of_lipschitzOnWith hKU
  refine ⟨((n + m : ℕ) : ℝ≥0∞) * (3 * (ENNReal.ofReal T + d * d + 1))
      * (2 * ‖σ₀‖ₑ ^ 2 + 2 * ‖h₀‖ₑ ^ 2
        + (2 * ‖β₁‖ₑ ^ 2 * ‖ContinuousLinearMap.adjoint (GZ (d := d) G)‖ₑ ^ 2 + 1) * BZ ^ 2
        + (2 * ‖β₁‖ₑ ^ 2 * ‖ContinuousLinearMap.adjoint (GU G ν)‖ₑ ^ 2 + 1) * BU ^ 2)
      + ((KZ : ℝ≥0∞) * ENNReal.ofReal T) ^ 2 + ((KU : ℝ≥0∞) * ENNReal.ofReal T) ^ 2,
    ((n + m : ℕ) : ℝ≥0∞) * (3 * (ENNReal.ofReal T + d * d + 1))
      * (2 * ‖β₂‖ₑ ^ 2 * ‖GX G‖ₑ ^ 2
        + 2 * ‖β₁‖ₑ ^ 2 * ‖ContinuousLinearMap.adjoint (GX G)‖ₑ ^ 2
        + 2 * (‖abar‖ₑ ^ 2 + ‖cbar‖ₑ ^ 2 * ‖GX G‖ₑ ^ 2)), by finiteness, by finiteness, ?_⟩
  intro Ω mΩ P _ D ℱ hℱW hℱN ξ₀ X Y Z U γ hsol 𝒲 N
  obtain ⟨hZ, hU⟩ := hsol.bench_feedback hβ₁ hβ₂ 𝒲 hT
  have hS := regState_le_of_ae_lintegral_coeffDensity_le hsol.toPaperWeakSolution hT.le
    (hsol.ae_lintegral_coeffDensity_bench_le hβ₁ hβ₂ 𝒲 hT hBZ hBU) N
  have hIZ := cellDefect_le_of_lipschitzOnWith (ℱ := ℱ) (N := N) hT.le
    (stronglyMeasurable_zMat_of_tuple hsol.toPaperWeakTuple)
    (zMat_energy_lt_top hsol.toPaperWeakTuple) hKZ hZ
  have hIU := cellDefect_le_of_lipschitzOnWith (ℱ := ℱ) (N := N) hT.le
    (stronglyMeasurable_uFib_of_tuple hsol.toPaperWeakTuple)
    (uFib_energy_lt_top hsol.toPaperWeakTuple) hKU hU
  rw [reg, regIntegrand_eq hsol.toPaperWeakTuple]
  refine (add_le_add hS (add_le_add hIZ hIU)).trans (le_of_eq ?_)
  ring

end Constants

section Solution

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T : ℝ}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **The path-regularity modulus of the linear benchmark is `O(τ)`** (first clause of
Proposition 8.2 of the a-posteriori paper). For `β₁, β₂ ≥ 0`, `T > 0`, a filtration with a cross
witness and a solution `(X, Y, Z, U)` of the benchmark in the class `𝒮`, there is `C < ∞` with

`Reg(T / N) ≤ C T / N` for every `N`.

By `exists_reg_bench_le` the constant can be taken of the form
`C₀ + C₁ (sup_{t ≤ T} 𝔼|X_t|² + sup_{t ≤ T} 𝔼|Y_t|²)`, with `C₀, C₁` depending only on the data
of the benchmark and on `T`. -/
theorem SolutionS.reg_bench_le (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hsol : SolutionS D ℱ hℱW hℱN T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀ X Y Z U γ)
    (𝒲 : D.CrossWitness ℱ) (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℕ, reg ℱ P ν T N X Y Z U ≤ C * ENNReal.ofReal (T / N) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hle⟩ := exists_reg_bench_le.{u, v, w} (ν := ν) (G := G)
    (abar := abar) (cbar := cbar) (Gbar := Gbar) (σ₀ := σ₀) (h₀ := h₀) hβ₁ hβ₂ hT
  have hX := hsol.X_supE.ne
  have hY := hsol.Y_supE.ne
  exact ⟨_, by finiteness, fun N => hle hsol 𝒲 N⟩

/-- **The path-regularity modulus of the linear benchmark over the initially enlarged
filtration is `O(τ)`**: for `β₁, β₂ ≥ 0`, `T > 0` and a solution in `𝒮` over
`enlJoint 𝒢₀ D h𝒢₀`, there is `C < ∞` with `Reg(T / N) ≤ C T / N` for every `N`. -/
theorem SolutionSEnl.reg_bench_le {h𝒢₀ : 𝒢₀ ≤ mΩ}
    {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hsol : SolutionSEnl D h𝒢₀ hind₀ T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀ X Y Z U γ)
    (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℕ,
      reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U ≤ C * ENNReal.ofReal (T / N) :=
  SolutionS.reg_bench_le hβ₁ hβ₂ hsol (crossWitnessEnl D h𝒢₀ hind₀) hT

end Solution

end APosteriori
