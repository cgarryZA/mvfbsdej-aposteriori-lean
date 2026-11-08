/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec4
import APosteriori.Spec.DiscreteTheorems
import APosteriori.BenchmarkInstances

/-!
# Section 4 of the a-posteriori paper: proofs of the discrete two-sided estimate

The constants are `C_eff(L, T) = effConst (10 L²) T ≤ 240 (1 + T)² (1 + L)²`, the threshold
`τ₀ = meshBothOfData (10 L²) T ‖G‖ c_G α β₁ β₂` of Proposition 3.4, the smaller of the
thresholds of the two branches, and the reliability constant
`constRelBothOfData (10 L²) T ‖G‖ c_G α β₁ β₂`, the larger of the constants of the two
branches.

## Main statements

* `APosteriori.Acceptance.thm_eff` — Theorem 4.1(i).
* `APosteriori.Acceptance.thm_rel` — Theorem 4.1(ii).
* `APosteriori.Acceptance.thm_discrete` — Theorem 4.1.
* `APosteriori.Acceptance.sec4_hypotheses` — the hypotheses of Theorem 4.1 hold for the
  linear benchmark of §6.1.1 at the reported parameters with a Gaussian initial datum, with an
  exact discrete solution on every fine enough grid.
-/

open MeasureTheory ProbabilityTheory MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori APosteriori.Spec
  LevyStochCalc.Driver

universe u v w

/-- Theorem 4.1(i) (efficiency). -/
theorem thm_eff : APosteriori.PaperSpec.thm_eff.{u, v, w} := by
  refine ⟨fun L T => GridTuple.effConst (10 * L ^ 2) T, 240,
    fun L T hL hT => GridTuple.effConst_ten_sq_le hL hT, ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ T L C ξ₀ N _ hτ hJ h23 h31 Θπ hπs hπ hξ Θ
  exact efficiency_of_assumptions D h𝒢₀ hind₀ hτ hJ h23 h31 hπs hπ hξ Θ

/-- Theorem 4.1(ii) (reliability). -/
theorem thm_rel : APosteriori.PaperSpec.thm_rel.{u, v, w} := by
  refine ⟨fun L T g cG α β₁ β₂ => meshBothOfData (10 * L ^ 2) T g cG α β₁ β₂,
    fun L T g cG α β₁ β₂ => constRelBothOfData (10 * L ^ 2) T g cG α β₁ β₂, ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
  dsimp only
  refine ⟨meshBothOfData_pos (by positivity) hT.le
    (inv_pos.mpr (pow_pos (sMin_pos G hG hn.ne' hm.ne') 2)) h25.constants.α_nonneg
    h25.constants.β₂_nonneg, ?_⟩
  intro N _ hτ h31 hτs Θπ hπs hπ hξ Θ
  have hτr := hτs.trans_le (meshBothOfData_le (decide (m ≤ n)))
  rw [← meshOfRank_eq_ofData] at hτr
  have h := reliability_of_assumptions D h𝒢₀ hind₀ hn hm hτ hJ h22 h23 hG h25 h31 hπs hπ hξ
    hτr.le Θ
  rw [constRelOfRank_eq_ofData] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (constRelOfData_le_constRelBothOfData (decide (m ≤ n))) (Θ.Epi_nonneg C T _))

/-- Theorem 4.1 (discrete two-sided a-posteriori estimate). -/
theorem thm_discrete : APosteriori.PaperSpec.thm_discrete.{u, v, w} := by
  refine ⟨fun L T => GridTuple.effConst (10 * L ^ 2) T, 240,
    fun L T hL hT => ⟨GridTuple.effConst_pos (by positivity) hT,
      GridTuple.effConst_ten_sq_le hL hT⟩,
    fun L T g cG α β₁ β₂ => meshBothOfData (10 * L ^ 2) T g cG α β₁ β₂,
    fun L T g cG α β₁ β₂ => constRelBothOfData (10 * L ^ 2) T g cG α β₁ β₂, ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
  dsimp only
  refine ⟨meshBothOfData_pos (by positivity) hT.le
    (inv_pos.mpr (pow_pos (sMin_pos G hG hn.ne' hm.ne') 2)) h25.constants.α_nonneg
    h25.constants.β₂_nonneg, ?_⟩
  intro N _ hτ h31 hτs Θπ hπs hπ hξ Θ
  have hτr := hτs.trans_le (meshBothOfData_le (decide (m ≤ n)))
  rw [← meshOfRank_eq_ofData] at hτr
  obtain ⟨hlo, hup⟩ := two_sided_of_assumptions D h𝒢₀ hind₀ hn hm hτ hJ h22 h23 hG h25 h31 hπs
    hπ hξ hτr.le Θ
  rw [constRelOfRank_eq_ofData] at hup
  exact ⟨hlo, hup.trans (mul_le_mul_of_nonneg_right
    (constRelOfData_le_constRelBothOfData (decide (m ≤ n))) (Θ.Epi_nonneg C T _))⟩

/-- **The hypotheses of Theorem 4.1 hold for the linear benchmark of §6.1.1 at the reported
parameters.** Over a probability space carrying a Lévy driver with `d = 1` and `ν = δ₀` on `ℝ`
(one mark, `ν(E) = 1`) and a standard Gaussian `ξ` independent of the driver, with `𝒢₀ = σ(ξ)`
and `T = 1`: the benchmark at `n = m = 1`, `G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`,
`σ₀ = h₀ = 1/2` (Table 1 and Remark D.1) with the initial datum `X₀ = ξ` of
law `𝒩(0, 1)` satisfies the joint Borel measurability of §2.2 and (A1)–(A4) with some
constants `L, α, β₁, β₂`, and there is `N₀` such that on every grid of `N ≥ N₀` steps it satisfies
Convention 3.1 and has an exact discrete solution with initial value `ξ`, which solves the scheme
perturbed by zero data. -/
theorem sec4_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)) (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1)
      (L α β₁ β₂ : ℝ) (N₀ : ℕ),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ HasLaw (fun ω => ξ₀ ω 0) (gaussianReal 0 1) P
      ∧ JointBorel 1 C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P 1 C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 L C ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P 1 1 α β₁ β₂ C
      ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < (1 : ℝ) / N), N₀ ≤ N →
        Convention31 (enlJoint 𝒢₀ D h𝒢₀) P 1 N 1 L β₁ β₂ C
        ∧ ∃ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
          Θπ.IsScheme ∧ Θπ.Follows C 1 ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a)
          ∧ Θπ.IsPerturbedScheme HVecPert.zero :=
  exists_bench_instance

end APosteriori.Acceptance
