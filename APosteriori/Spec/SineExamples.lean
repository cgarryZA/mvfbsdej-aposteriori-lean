/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.DiscreteTheorems
import APosteriori.Spec.AssumptionC1Benchmarks
import APosteriori.BenchmarkSineLip
import APosteriori.BenchmarkSineMonotone

/-!
# The sine-terminal benchmark under the printed assumptions of the a-posteriori paper

The sine-terminal benchmark of §6.1.3 of the a-posteriori paper, on
`H = ℝ × ℝ × ℝ^{1×1} × L²(ν; ℝ)`,

`b = 0`, `σ = σ₀`, `h = h₀`, `f = β₂ x`, `g(x, ρ) = a x + ε sin(k x)`,

satisfies the printed assumptions of the paper together, over any filtered probability space,
for a horizon `T > 0` and any initial datum `ξ₀ ∈ L²(ℱ₀)`, under `α = a − |ε| |k| > 0` and
`β₂ > 0`, for every diffusion floor `σ₀` and every jump floor `h₀`. With
`L = max(|β₂|, |a| + |ε| |k|)`:

* the joint Borel measurability of §2.2 and Assumption 2.2;
* Assumption 2.3 with `L`;
* Assumption 2.5 with `G = 1`, `α = a − |ε| |k|`, `β₁ = 0` and `β₂`, admissible at `n = m = 1`;
* Convention 3.1 on every grid with the same `G`, `L` and constants;
* Assumption 5.4, with `ω ≡ 0`;
* Assumption C.1 with `L_μ = L`, since no coefficient depends on its law argument.

For `ε, k ≥ 0` the constant `α` is the `a − ε k` of the paper, and the benchmark lies in the
square-case `β₁ = 0` branch of Assumption 2.5. Theorems 3.6 and 4.1 therefore hold for the
sine-terminal benchmark over the paper's filtration, for every grid below
`τ₀ = apostMesh 1 L T α 0 β₂ > 0`.

## Main statements

* `jointBorel_sine` — the joint Borel measurability of §2.2 for the sine-terminal benchmark.
* `sine_assumptionsB` — the printed assumptions of the a-posteriori paper hold together for the
  sine-terminal benchmark.
* `sine_assumption25_of_nonneg` — Assumption 2.5 with the constant `α = a − ε k` of the paper,
  for `ε, k ≥ 0`.
* `apostMesh_sine_pos` — the threshold `τ₀` of the sine-terminal benchmark is positive.
* `wellPosed_two_sided_sine` — Theorems 3.6 and 4.1 for the sine-terminal benchmark.
-/

open MeasureTheory Filter ProbabilityTheory LevyStochCalc LevyStochCalc.Driver MVFBSDEJ.Law
    APosteriori.Law
  Matrix

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
        APosteriori.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori.CoupledFBSDEJ

section Assumptions

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {β₂ a ε k : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
  {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- **The joint Borel measurability of §2.2 for the sine-terminal benchmark**: the interior
coefficients are continuous on `[0, T] × H × P₂(H)`, and `g(x, ρ) = a x + ε sin(k x)` is continuous
on `ℝ × P₂(ℝ)`. -/
theorem jointBorel_sine (T : ℝ) : JointBorel T (sineCoeffs ν β₂ a ε k σ₀ h₀) :=
  jointBorel_iff.mpr ⟨APosteriori.coeffBorelW2_sine T,
    APosteriori.continuous_sine_g.borel_measurable⟩

/-- **The sine-terminal benchmark satisfies the printed assumptions of the a-posteriori paper
together, with one set of data.** Over any filtered probability space, for a horizon `T > 0` and
an initial datum `ξ₀ ∈ L²(ℱ₀)`, with `a − |ε| |k| > 0` and `β₂ > 0`, and with the one constant
`L = max(|β₂|, |a| + |ε| |k|)`: the joint Borel measurability of §2.2, Assumption 2.2, Assumption
2.3 with `L`, Assumption 2.5 with `G = 1`, `α = a − |ε| |k|`, `β₁ = 0` and `β₂`, Convention 3.1 on
every grid with `G = 1`, `L`, `β₁ = 0` and `β₂`, Assumption 5.4, and Assumption C.1 with `L_μ = L`.
-/
theorem sine_assumptionsB (hT : 0 < T) (hα : 0 < a - |ε| * |k|) (hβ₂ : 0 < β₂)
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)} (hξm : StronglyMeasurable[ℱ 0] ξ₀) (hξ : MemLp ξ₀ 2 P) :
    JointBorel T (sineCoeffs ν β₂ a ε k σ₀ h₀)
      ∧ Assumption22 ℱ P T (sineCoeffs ν β₂ a ε k σ₀ h₀) ξ₀
      ∧ Assumption23 ℱ P T (max |β₂| (sineLipT a ε k)) (sineCoeffs ν β₂ a ε k σ₀ h₀)
      ∧ Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) (a - |ε| * |k|) 0 β₂
          (sineCoeffs ν β₂ a ε k σ₀ h₀)
      ∧ (∀ N, Convention31 ℱ P T N (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (max |β₂| (sineLipT a ε k)) 0 β₂ (sineCoeffs ν β₂ a ε k σ₀ h₀))
      ∧ CoeffTimeRegular T (sineCoeffs ν β₂ a ε k σ₀ h₀)
      ∧ AssumptionC1 T (max |β₂| (sineLipT a ε k)) (sineCoeffs ν β₂ a ε k σ₀ h₀) := by
  have hJ := jointBorel_sine (ν := ν) (β₂ := β₂) (a := a) (ε := ε) (k := k) (σ₀ := σ₀)
    (h₀ := h₀) T
  have hL0 : 0 ≤ max |β₂| (sineLipT a ε k) := (abs_nonneg β₂).trans (le_max_left _ _)
  have h23 : Assumption23 ℱ P T (max |β₂| (sineLipT a ε k)) (sineCoeffs ν β₂ a ε k σ₀ h₀) :=
    assumption23_iff.mpr ⟨hL0, APosteriori.diagonalLipschitzH_sine (le_max_left _ _),
      APosteriori.terminalLipschitz_sine (le_max_right _ _)⟩
  obtain ⟨hconst, hM, hMT⟩ := APosteriori.assumption25_sine (ℱ := ℱ) (P := P) (T := T)
    (ν := ν) (σ₀ := σ₀) (h₀ := h₀) hα hβ₂
  have h25 := Assumption25.of_monotone hJ h23 hconst hM hMT
  have hreg := APosteriori.coeffTimeRegular_sine (ν := ν) (β₂ := β₂) (a := a) (ε := ε) (k := k)
    (σ₀ := σ₀) (h₀ := h₀) T
  exact ⟨hJ, ⟨hξm, hξ, originValues_iff_coeffOrigin.mpr (APosteriori.coeffOrigin_sine T)⟩, h23,
    h25, convention31_of_assumptions hT hJ h23 h25 hreg, hreg, assumptionC1_sine.mono hL0⟩

/-- **Assumption 2.5 for the sine-terminal benchmark with the constant of the paper**, in the
printed form. For `ε, k ≥ 0`, `α = a − ε k > 0` and `β₂ > 0`, Assumption 2.5 holds with `G = 1`,
`α`, `β₁ = 0` and `β₂`. -/
theorem sine_assumption25_of_nonneg (hε : 0 ≤ ε) (hk : 0 ≤ k) (hα : 0 < a - ε * k)
    (hβ₂ : 0 < β₂) :
    Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) (a - ε * k) 0 β₂
      (sineCoeffs ν β₂ a ε k σ₀ h₀) := by
  obtain ⟨hconst, hM, hMT⟩ := APosteriori.assumption25_sine_of_nonneg (ℱ := ℱ) (P := P)
    (T := T) (ν := ν) (σ₀ := σ₀) (h₀ := h₀) hε hk hα hβ₂
  exact Assumption25.of_monotone (jointBorel_sine T)
    (assumption23_iff.mpr ⟨(abs_nonneg β₂).trans (le_max_left _ (sineLipT a ε k)),
      APosteriori.diagonalLipschitzH_sine (le_max_left _ _),
      APosteriori.terminalLipschitz_sine (le_max_right _ _)⟩) hconst hM hMT

end Assumptions

/-! ### Theorems 3.6 and 4.1 -/

section Discrete

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {T : ℝ} {N : ℕ} {β₂ a ε k : ℝ}

/-- **The threshold `τ₀` of the sine-terminal benchmark is positive**: for `T ≥ 0`,
`a − |ε| |k| > 0` and `β₂ > 0`, `apostMesh 1 L T (a − |ε| |k|) 0 β₂ > 0` for every `L`. -/
theorem apostMesh_sine_pos (hT : 0 ≤ T) (hα : 0 < a - |ε| * |k|) (hβ₂ : 0 < β₂) (L : ℝ) :
    0 < apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ) L T (a - |ε| * |k|) 0 β₂ :=
  apostMesh_pos MVFBSDEJ.WellPosedness.System.rank_one_eq_min one_ne_zero one_ne_zero hT
    (APosteriori.constants_sine hα hβ₂)

/-- **Theorems 3.6 and 4.1 for the sine-terminal benchmark** of §6.1.3, over
`enlJoint 𝒢₀ D h𝒢₀`, for `a − |ε| |k| > 0`, `β₂ > 0` and an initial datum `ξ₀ ∈ L²(ℱ₀)`: with
`L = max(|β₂|, |a| + |ε| |k|)` and `α = a − |ε| |k|`, for `τ ≤ τ₀ = apostMesh 1 L T α 0 β₂` the
discrete scheme has an exact solution `Θπ` following the sine-terminal coefficients with initial
value `ξ₀`, unique up to almost everywhere agreement among exact solutions following them, and
every candidate `Θ ∈ 𝒮_π` satisfies `C_eff⁻¹ Eπ ≤ Dπ ≤ C_rel Eπ` against it, with
`C_eff = effConst (10 L²) T` and `C_rel = constRelOfRank 1 (10 L²) T α 0 β₂`. -/
theorem wellPosed_two_sided_sine
    (D : LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) [NeZero N] (hτ : 0 < T / N)
    (hα : 0 < a - |ε| * |k|) (hβ₂ : 0 < β₂)
    {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)} (hξm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀)
    (hξ : MemLp ξ₀ 2 P) :
    let I : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C := sineCoeffs ν β₂ a ε k σ₀ h₀
    let L := max |β₂| (sineLipT a ε k)
    T / N ≤ apostMesh I L T (a - |ε| * |k|) 0 β₂ →
    ∃ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
      Θπ.IsScheme ∧ Θπ.Follows C T ∧ (∀ j, (Θπ.fwd j).X 0 = fun ω => ξ₀ ω j)
      ∧ (∀ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1, Θ'.IsScheme →
        Θ'.Follows C T → (∀ j, (Θ'.fwd j).X 0 =ᵐ[P] fun ω => ξ₀ ω j) →
        (∀ j i, (Θ'.fwd j).X i =ᵐ[P] (Θπ.fwd j).X i)
          ∧ (∀ c i, (Θ'.bwd c).Y i =ᵐ[P] (Θπ.bwd c).Y i)
          ∧ (∀ c i, (Θ'.bwd c).M i =ᵐ[P] (Θπ.bwd c).M i)
          ∧ ∀ c i, (Θ'.bwd c).Z i =ᵐ[P] (Θπ.bwd c).Z i)
      ∧ ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
        (GridTuple.effConst (10 * L ^ 2) T)⁻¹ * Θ.Epi C T (fun j ω => ξ₀ ω j) ≤ Θ.Dpi Θπ.cand
          ∧ Θ.Dpi Θπ.cand
            ≤ constRelOfRank I (10 * L ^ 2) T (a - |ε| * |k|) 0 β₂
              * Θ.Epi C T fun j ω => ξ₀ ω j := by
  intro I C L hτs
  obtain ⟨hJ, h22, h23, h25, h31, -, -⟩ := sine_assumptionsB (ℱ := enlJoint 𝒢₀ D h𝒢₀)
    (P := P) (ν := ν) (σ₀ := σ₀) (h₀ := h₀) (gridStep_pos_iff.mp hτ) hα hβ₂ hξm hξ
  obtain ⟨Θπ, hs, hf, h0, h1, h2⟩ := wellPosed_two_sided_of_assumptions D h𝒢₀ hind₀ one_pos
    one_pos hτ hJ h22 h23 MVFBSDEJ.WellPosedness.System.rank_one_eq_min h25 (h31 N) hτs
  exact ⟨Θπ, hs, hf, h0, h1, h2⟩

end Discrete

end APosteriori.Spec
