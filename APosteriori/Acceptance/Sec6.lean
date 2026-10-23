/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec6
import APosteriori.PaperSpec.Sec2
import APosteriori.Lemma63
import APosteriori.Spec.Preamble6
import APosteriori.Thm67
import APosteriori.Rem68
import APosteriori.Acceptance.Sec4
import APosteriori.BenchmarkReg

/-!
# The continuous-time estimate, §5 of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.sec6_continuous_wellposed` — under Assumptions 2.2–2.5 the system
  has a solution in `𝒮`, unique up to the identifications of `𝒮`.
* `APosteriori.Acceptance.lem_regvanish` — Lemma 5.3: `Reg(T/N) → 0` for every solution in `𝒮`.
* `APosteriori.Acceptance.prop_discerr` — Proposition 5.5: the discretisation error of every
  exact discrete solution is at most `K (ω(τ)² + Reg(τ))` on fine grids.
* `APosteriori.Acceptance.thm_cont` — Theorem 5.6: the two-sided continuous-time estimate with a
  vanishing remainder.
* `APosteriori.Acceptance.rem_cont_rate` — Theorem 5.6: the `O(τ)` remainder under the rate
  conditions on `ω` and `Reg`.
* `APosteriori.Acceptance.sec6_hypotheses` — the linear benchmark satisfies the hypotheses.
* `APosteriori.Acceptance.rem_cont_rate_hypotheses` — it also satisfies the rate conditions.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori APosteriori.Spec MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged
        APosteriori.CoupledFBSDEJ LevyStochCalc.Driver

universe u v w

/-- §5, the continuous comparator exists in `𝒮` and is unique. -/
theorem sec6_continuous_wellposed : APosteriori.PaperSpec.sec6_continuous_wellposed.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ _ T hT hd L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
  obtain ⟨⟨X, Y, Z, U, γ, h⟩, huniq⟩ :=
    exists_solutionSEnl_unique_of_assumptions D h𝒢₀ hind₀ hd hT hJ h22 h23 hG h25
  exact ⟨⟨X, Y, Z, U, γ, h⟩, fun X₁ X₂ Y₁ Y₂ Z₁ Z₂ U₁ U₂ ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ =>
    huniq X₁ X₂ Y₁ Y₂ Z₁ Z₂ U₁ U₂ γ₁ γ₂ h₁ h₂⟩

/-- Lemma 5.3, the path-regularity modulus of every solution in `𝒮` vanishes. -/
theorem lem_regvanish : APosteriori.PaperSpec.lem_regvanish.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ _ T hT L C ξ₀ _ _ _ X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  exact (SolutionS.tendsto_reg (h := h) (hT := hT)).1

/-- Theorem 5.6 (continuous-time two-sided a-posteriori estimate). -/
theorem thm_cont : APosteriori.PaperSpec.thm_cont.{u, v, w} := by
  refine ⟨fun L T g cG α β₁ β₂ o => apostMeshOfData L T g cG α β₁ β₂ (decide (o ≠ .gt)),
    fun L T _ _ _ _ _ _ _ => thm67LowConst L T,
    fun L T g cG α β₁ β₂ o M =>
      max (6 * ENNReal.ofReal (constRelOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt))))
        (6 * (ENNReal.ofReal (constRelOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt)))
          * discGapConst L T M) + 2), ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
    h64 X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  dsimp only
  rw [decide_compare_ne_gt, ← apostMesh_eq_ofData, ← constRelOfRank_eq_ofData]
  change 0 < apostMesh G L T α β₁ β₂ ∧ 0 < thm67LowConst L T
    ∧ thm67LowConst L T ≤ thm67Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U)
    ∧ thm67Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U) < ⊤ ∧ _
  refine ⟨apostMesh_pos hG hm.ne' hn.ne' hT.le h25.constants, thm67LowConst_pos L hT.le,
    thm67LowConst_le_thm67Const G L α β₁ β₂ hT.le _,
    thm67Const_lt_top G L T α β₁ β₂ (freezeMoment_lt_top h), ?_, ?_⟩
  · simpa using tendsto_remainder hT h64 (SolutionS.tendsto_reg h hT).1 (K := 1)
      ENNReal.one_lt_top
  · intro N _ hτ hτs Θ
    exact (thm67 D h𝒢₀ hind₀ hm.ne' hn.ne' hτ hJ h22 h23 hG h25 h64 h hτs.le).2.2.2.2 Θ

/-- Proposition 5.5 (discretisation error). -/
theorem prop_discerr : APosteriori.PaperSpec.prop_discerr.{u, v, w} := by
  refine ⟨fun L T g cG α β₁ β₂ o => apostMeshOfData L T g cG α β₁ β₂ (decide (o ≠ .gt)),
    fun L T g cG α β₁ β₂ o M =>
      ENNReal.ofReal (constRelOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt)))
        * discGapConst L T M, ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
    h64 X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  dsimp only
  rw [decide_compare_ne_gt, ← apostMesh_eq_ofData, ← constRelOfRank_eq_ofData]
  change 0 < apostMesh G L T α β₁ β₂
    ∧ prop66Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U) < ⊤ ∧ ∀ (N : ℕ) [NeZero N]
      (hτ : 0 < T / N), T / N < apostMesh G L T α β₁ β₂ →
      ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θπ.IsScheme →
      Θπ.Follows C T →
      (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
      ENNReal.ofReal (discErr (enlJoint 𝒢₀ D h𝒢₀) T X Y Z U Θπ)
        ≤ prop66Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U)
          * (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U)
  refine ⟨apostMesh_pos hG hm.ne' hn.ne' hT.le h25.constants,
    prop66Const_lt_top G L T α β₁ β₂ (freezeMoment_lt_top h), ?_⟩
  intro N _ hτ hτs Θπ hs hf hξ
  exact discErr_le h hτ hG hm.ne' hn.ne' h25.constants (nodeHyps_of_assumptions hT hJ h23 h25 h64 N)
    hJ (lipInterior_iff_diagonalLipschitzH.mp h23.interior)
    (hτs.le.trans apostMesh_le_meshOfRank) hs hf hξ

/-- Theorem 5.6, the first-order remainder. -/
theorem rem_cont_rate : APosteriori.PaperSpec.rem_cont_rate.{u, v, w} := by
  refine ⟨fun L T g cG α β₁ β₂ o => apostMeshOfData L T g cG α β₁ β₂ (decide (o ≠ .gt)),
    fun L T _ _ _ _ _ _ _ => thm67LowConst L T,
    fun L T g cG α β₁ β₂ o M =>
      max (6 * ENNReal.ofReal (constRelOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt))))
        (6 * (ENNReal.ofReal (constRelOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt)))
          * discGapConst L T M) + 2),
    fun L T g cG α β₁ β₂ o M Kω KR => rem68Const
      (max (6 * ENNReal.ofReal (constRelOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt))))
        (6 * (ENNReal.ofReal (constRelOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt)))
          * discGapConst L T M) + 2)) Kω KR, ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
    h64 X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  dsimp only
  rw [decide_compare_ne_gt, ← apostMesh_eq_ofData, ← constRelOfRank_eq_ofData]
  have hτ0 := apostMesh_pos (L := L) hG hm.ne' hn.ne' hT.le h25.constants
  have hC := thm67Const_lt_top G L T α β₁ β₂ (freezeMoment_lt_top h)
  refine ⟨⟨hτ0, thm67LowConst_pos L hT.le, thm67LowConst_le_thm67Const G L α β₁ β₂ hT.le _, hC,
    fun N _ hτ hτs Θ =>
      (thm67 D h𝒢₀ hind₀ hm.ne' hn.ne' hτ hJ h22 h23 hG h25 h64 h hτs.le).2.2.2.2 Θ⟩, ?_⟩
  intro Kω KR δ hKω hKR _ hω hreg
  refine ⟨(thm67LowConst_le_thm67Const G L α β₁ β₂ hT.le _).trans (le_rem68Const _ hKR),
    rem68Const_lt_top hC Kω KR, fun N hN hτ hτs Θ => ?_⟩
  obtain ⟨hτ₀, hτδ⟩ := lt_min_iff.mp hτs
  exact (rem68 D h𝒢₀ hind₀ hm.ne' hn.ne' hτ hJ h22 h23 hG h25 h64 h hτ₀.le hKω hKR
    (hω _ hτ hτδ) (hreg N (Nat.pos_of_ne_zero hN.ne) hτδ)).2.2 Θ

/-- **The hypotheses of §5 hold for the linear benchmark of §6.1.1.** On the instance of
`sec4_hypotheses`, the benchmark at `G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2`,
which meets the determinant condition of Remark D.1, satisfies the joint Borel measurability of
§2.2, Assumptions 2.2–2.5 and Assumption 5.4 and has a solution in `𝒮` with initial datum `ξ₀`. -/
theorem sec6_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)) (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1)
      (L α β₁ β₂ : ℝ) (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ)
      (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ) (U : Fin 1 → ℝ → Ω → ℝ → ℝ),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ (1 / 5 : ℝ) ^ 2 * (sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2)⁻¹ / 4 < (1 + 1 / 5) * 1
      ∧ JointBorel 1 C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P 1 C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 L C ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P 1 1 α β₁ β₂ C ∧ CoeffTimeRegular 1 C
      ∧ APosteriori.PaperSpec.ContinuousSolution D h𝒢₀ hind₀ 1 C ξ₀ X Y Z U := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, -, hC, -, hJ, h22, h23, hI, h25, -⟩ :=
    sec4_hypotheses
  have h64 : CoeffTimeRegular 1 C := by
    rw [hC]
    exact coeffTimeRegular_bench 1
  obtain ⟨⟨X, Y, Z, U, hsol⟩, -⟩ := sec6_continuous_wellposed.{0, 0, 0} 𝒢₀ (Measure.dirac (0 : ℝ))
    1 1 1 P D h𝒢₀ hind₀ one_pos one_pos 1 one_pos one_pos L α β₁ β₂ 1 C ξ₀ hJ h22 h23 hI h25
  have hdet : (1 / 5 : ℝ) ^ 2 * (sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2)⁻¹ / 4
      < (1 + 1 / 5) * 1 := by
    rw [sMin_one]
    norm_num
  exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, X, Y, Z, U,
    hC, hdet, hJ, h22, h23, hI, h25, h64, hsol⟩

/-- **The rate conditions of Theorem 5.6 hold for the linear benchmark.** On an instance as in
`sec6_hypotheses`, the benchmark at `G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`,
`σ₀ = h₀ = 1/2`, with `T = 1`, the hypotheses of Theorem 5.6 hold, and with `K_ω = 0`, some
`K_R ≥ 0` and `δ = 1`: `ω(τ) ≤ K_ω τ^{1/2}` for `0 < τ < δ`, the coefficients being time
independent, and `Reg(T/N) ≤ K_R T/N` on every grid with `T/N < δ` (Proposition 6.2). -/
theorem rem_cont_rate_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)) (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1)
      (L α β₁ β₂ : ℝ) (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ)
      (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ) (U : Fin 1 → ℝ → Ω → ℝ → ℝ) (KR : ℝ),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ JointBorel 1 C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P 1 C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 L C ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P 1 1 α β₁ β₂ C ∧ CoeffTimeRegular 1 C
      ∧ APosteriori.PaperSpec.ContinuousSolution D h𝒢₀ hind₀ 1 C ξ₀ X Y Z U
      ∧ 0 ≤ KR
      ∧ (∀ τ : ℝ, 0 < τ → τ < 1 → timeModulus 1 C τ ≤ ENNReal.ofReal (0 * τ ^ (1 / 2 : ℝ)))
      ∧ ∀ N : ℕ, 0 < N → 1 / (N : ℝ) < 1 →
        reg (enlJoint 𝒢₀ D h𝒢₀) P (Measure.dirac (0 : ℝ)) 1 N X Y Z U
          ≤ ENNReal.ofReal (KR * (1 / N)) := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, X, Y, Z, U, hC, -, hJ, h22, h23, hI,
    h25, h64, hsol⟩ := sec6_hypotheses
  obtain ⟨γ, h⟩ := hsol
  rw [hC] at h
  obtain ⟨CR, hCR, hreg⟩ := SolutionSEnl.reg_bench_le zero_le_one zero_le_one h one_pos
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, X, Y, Z, U,
    CR.toReal, hC, hJ, h22, h23, hI, h25, h64, ⟨γ, hC ▸ h⟩, ENNReal.toReal_nonneg,
    fun τ _ _ => ?_, fun N _ _ => ?_⟩
  · rw [hC, timeModulus_eq_zero_of_timeIndependent (timeIndependent_bench 1) τ]
    exact zero_le
  · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCR]
    exact hreg N

end APosteriori.Acceptance
