/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.Remark32
import APosteriori.Spec.AssumptionC1
import APosteriori.BenchmarkMonotone

/-!
# The linear benchmark under the printed assumptions of the a-posteriori paper

The linear benchmark of §8.1.1 of the a-posteriori paper,

`b = ā G⁺G 𝔼X − β₁ Gᵀ Y`, `σ = σ₀ − β₁ Gᵀ Z`, `h = h₀ − β₁ Gᵀ U`,
`f = β₂ G X + c̄ G 𝔼X`, `g = G X + Ḡ G 𝔼X`,

satisfies the printed assumptions of the paper together, over any filtered probability space, for
a horizon `T > 0` and any deterministic initial datum, under the hypotheses of Remark D.2: `G` of
full rank, `β₁ > 0`, `β₂ ≥ 0` with `β₂ > 0` when `m > n`, `Ḡ ≥ 0` and the determinant condition
`ā² c_G / 4 < (β₂ + c̄) β₁`, `c_G = s_min(G)⁻²`. With `λ = benchFloor > 0`:

* the joint Borel measurability of §2.3 and Assumption 2.2;
* Assumption 2.3 with `L = max(benchLip, benchLipT)`;
* Assumption 2.5 with `G`, `α = 1` and the constants `min(β₁, λ), min(β₂, λ)`;
* Convention 3.1 on every grid with the same `G`, `L` and constants;
* Assumption 6.4, with `ω ≡ 0`;
* Assumption C.1 with `L_μ = L`, since `|ā| + |c̄| ‖G‖ ≤ benchLip` and `|Ḡ| ‖G‖ ≤ benchLipT`.

One constant `L` serves Assumption 2.3, Convention 3.1 and Assumption C.1, and one set
`G, α, β₁', β₂'` serves Assumption 2.5 and Convention 3.1.

## Main statements

* `lipschitzWith_barycentre` — the barycentre is `1`-Lipschitz for `W₂` on `P₂(ℝⁿ)`.
* `jointBorel_bench` — the joint Borel measurability of §2.3 for the benchmark.
* `benchLawLip_le` — the law constants are at most the Lipschitz constants.
* `bench_assumptionsB` — the printed assumptions of the a-posteriori paper hold together for the
  benchmark.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law Matrix

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
        APosteriori.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec

/-- The barycentre is `1`-Lipschitz for the 2-Wasserstein distance on `P₂(ℝⁿ)`. -/
theorem lipschitzWith_barycentre {n : ℕ} :
    LipschitzWith 1 fun ρ : P2W (EuclideanSpace ℝ (Fin n)) => barycentre ρ.toP2 :=
  LipschitzWith.of_dist_le_mul fun ρ ρ' => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    exact norm_barycentre_sub_le _ _

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- **The joint Borel measurability of §2.3 for the benchmark**: the interior coefficients are
continuous on `[0, T] × H × P₂(H)`, and `g(x, ρ) = G x + Ḡ G 𝔟(ρ)` is continuous on `ℝⁿ × P₂(ℝⁿ)`.
-/
theorem jointBorel_bench (T : ℝ) : JointBorel T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) :=
  jointBorel_iff.mpr ⟨APosteriori.coeffBorelW2_bench T,
    (((GX G).continuous.comp continuous_fst).add
      (((GX G).continuous.comp (lipschitzWith_barycentre.continuous.comp continuous_snd)).const_smul
        Gbar)).borel_measurable⟩

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The law constants of the benchmark are at most its Lipschitz constants:
`|ā| + |c̄| ‖G‖ ≤ benchLip` and `|Ḡ| ‖G‖ ≤ ‖G‖ (1 + |Ḡ|)`. -/
theorem benchLawLip_le :
    max (benchLawLip G abar cbar) (benchLawLipT G Gbar)
      ≤ max (benchLip (d := d) ν G abar cbar β₁ β₂) (benchLipT G Gbar) := by
  refine max_le_max ?_ ?_
  · unfold benchLawLip benchLip
    have := mul_nonneg (abs_nonneg β₁)
      (add_nonneg (add_nonneg (norm_nonneg (GX G)) (norm_nonneg (GZ (d := d) G)))
        (norm_nonneg (GU G ν)))
    have := mul_nonneg (abs_nonneg β₂) (norm_nonneg (GX G))
    linarith
  · unfold benchLawLipT benchLipT
    nlinarith [norm_nonneg (GX G)]

/-- **The linear benchmark satisfies the printed assumptions of the a-posteriori paper together,
with one set of data.** Over any filtered probability space, for a horizon `T > 0` and a
deterministic initial datum `x₀`, under the hypotheses of Remark D.2 (`G` of full rank, `β₁ > 0`,
`β₂ ≥ 0` with `β₂ > 0` when `m > n`, `Ḡ ≥ 0`, `ā² c_G / 4 < (β₂ + c̄) β₁`), with
`λ = benchFloor` and the one constant `L = max(benchLip, benchLipT)`, the maximum of the interior
and terminal Lipschitz constants: the joint Borel measurability of §2.3, Assumption 2.2, Assumption
2.3 with `L`, Assumption 2.5 with `G`, `α = 1` and `min(β₁, λ), min(β₂, λ)`, Convention 3.1 on every
grid with `G`, `L` and `min(β₁, λ), min(β₂, λ)`, Assumption 6.4, and Assumption C.1 with `L_μ = L`.
-/
theorem bench_assumptionsB (hT : 0 < T) (hG : G.rank = min m n) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (hβ₂m : n < m → 0 < β₂) (hGbar : 0 ≤ Gbar)
    (hdet : abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁) (x₀ : EuclideanSpace ℝ (Fin n)) :
    JointBorel T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ Assumption22 ℱ P T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) (fun _ => x₀)
      ∧ Assumption23 ℱ P T (max (benchLip (d := d) ν G abar cbar β₁ β₂) (benchLipT G Gbar))
          (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ Assumption25 ℱ P T G 1 (min β₁ (benchFloor G abar cbar β₁ β₂))
          (min β₂ (benchFloor G abar cbar β₁ β₂)) (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ (∀ N, Convention31 ℱ P T N G
          (max (benchLip (d := d) ν G abar cbar β₁ β₂) (benchLipT G Gbar))
          (min β₁ (benchFloor G abar cbar β₁ β₂)) (min β₂ (benchFloor G abar cbar β₁ β₂))
          (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀))
      ∧ CoeffTimeRegular T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ AssumptionC1 T (max (benchLip (d := d) ν G abar cbar β₁ β₂) (benchLipT G Gbar))
          (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) := by
  have hJ := jointBorel_bench (ν := ν) (G := G) (abar := abar) (cbar := cbar) (Gbar := Gbar)
    (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) T
  have h23 : Assumption23 ℱ P T (max (benchLip (d := d) ν G abar cbar β₁ β₂) (benchLipT G Gbar))
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) :=
    assumption23_iff.mpr ⟨APosteriori.benchLip_nonneg.trans (le_max_left _ _),
      APosteriori.diagonalLipschitzH_bench (le_max_left _ _),
      APosteriori.terminalLipschitz_bench (le_max_right _ _)⟩
  obtain ⟨-, hconst, hM, hMT⟩ := APosteriori.assumption25_bench (ℱ := ℱ) (P := P) (T := T)
    (ν := ν) (σ₀ := σ₀) (h₀ := h₀) hG hβ₁ hβ₂ hβ₂m hGbar hdet
  have h25 := Assumption25.of_monotone hJ h23 hconst hM hMT
  have hreg := APosteriori.coeffTimeRegular_bench (ν := ν) (G := G) (abar := abar)
    (cbar := cbar) (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) T
  exact ⟨hJ, ⟨stronglyMeasurable_const, memLp_const x₀,
      originValues_iff_coeffOrigin.mpr (APosteriori.coeffOrigin_bench T)⟩, h23, h25,
    convention31_of_assumptions hT hJ h23 h25 hreg, hreg,
    (assumptionC1_bench T).mono benchLawLip_le⟩

end APosteriori.Spec
