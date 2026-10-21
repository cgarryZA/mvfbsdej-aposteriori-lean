/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.DiscreteTheorems
import APosteriori.Spec.AssumptionC1Benchmarks
import APosteriori.BenchmarkInventoryLip
import APosteriori.BenchmarkInventoryMonotone

/-!
# The mean-field inventory benchmark under the printed assumptions of the a-posteriori paper

The mean-field inventory benchmark of §8.2.4 of the a-posteriori paper, on
`H = ℝⁿ × ℝⁿ × ℝ^{n×d} × L²(ν; ℝⁿ)`,

`b = −κ x − ā m_X(μ) − R⁻¹ y`, `σ = σ₀`, `h = h₀`,
`f = −κ y − ā m_Y(μ) + Q (x − m_X(μ)) + Q̄ m_X(μ)`,
`g(x, ρ) = Q_T (x − 𝔟(ρ)) + Q̄_T 𝔟(ρ)`,

satisfies the printed assumptions of the paper together (Appendix D.2), over any filtered
probability space, for a horizon `T > 0` and any initial datum `ξ₀ ∈ L²(ℱ₀)`, under the cost
positivity `R ≥ 0` (`R⁻¹ ≥ 0`) and `Q, Q̄, Q_T, Q̄_T > 0`, for all `κ, ā`, every diffusion floor
`σ₀` and every jump floor `h₀`. With `L = max(inventoryLip, inventoryLipT)`:

* the joint Borel measurability of §2.3 and Assumption 2.2;
* Assumption 2.3 with `L`;
* Assumption 2.5 with `G = 1`, `α = min(Q_T, Q̄_T)`, `β₁ = 0` and `β₂ = min(Q, Q̄)`, admissible at
  `n = m` by the `G`-injective branch;
* Convention 3.1 on every grid with the same `G`, `L` and constants;
* Assumption 6.4, with `ω ≡ 0`;
* Assumption C.1 with `L_μ = L`, since `|ā| + |Q̄ − Q| ≤ inventoryLip` and
  `|Q̄_T − Q_T| ≤ inventoryLipT`.

Theorems 3.8 and 4.3 therefore hold for the inventory benchmark over the paper's filtration, for
`n ≥ 1` and every grid below `τ₀ = apostMesh 1 L T α 0 β₂ > 0`. At the reported costs `Q = 1`,
`Q̄ = 4/5`, `Q_T = 9/10`, `Q̄_T = 7/10` the constants are `α = 7/10` and `β₂ = 4/5`.

Without the mean-field adjoint term `−ā m_Y(μ)` in the driver, Assumption 2.5 with `G = 1` fails
for every choice of constants when `T > 0`, `n ≥ 1`, `R, Q̄ > 0` and `ā² ≥ 4 Q̄ R⁻¹`.

## Main statements

* `jointBorel_inventory` — the joint Borel measurability of §2.3 for the inventory benchmark.
* `inventoryLawLip_le` — the law constants are at most the Lipschitz constants.
* `inventory_assumptionsB` — the printed assumptions of the a-posteriori paper hold together for
  the inventory benchmark.
* `not_assumption25_inventoryNoAdjoint` — without the adjoint term Assumption 2.5 fails.
* `apostMesh_inventory_pos` — the threshold `τ₀` of the inventory benchmark is positive.
* `wellPosed_two_sided_inventory` — Theorems 3.8 and 4.3 for the inventory benchmark.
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
  [MeasurableSpace.CountablyGenerated E] {n d : ℕ} {κ abar R Q Qbar QT QbarT : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- **The joint Borel measurability of §2.3 for the inventory benchmark**: the interior coefficients
are continuous on `[0, T] × H × P₂(H)`, and `g(x, ρ) = Q_T (x − 𝔟(ρ)) + Q̄_T 𝔟(ρ)` is continuous on
`ℝⁿ × P₂(ℝⁿ)`. -/
theorem jointBorel_inventory (T : ℝ) :
    JointBorel T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) :=
  jointBorel_iff.mpr ⟨APosteriori.coeffBorelW2_inventory T,
    (((continuous_fst.sub (lipschitzWith_barycentre.continuous.comp continuous_snd)).const_smul
      QT).add ((lipschitzWith_barycentre.continuous.comp continuous_snd).const_smul
        QbarT)).borel_measurable⟩

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The law constants of the inventory benchmark are at most its Lipschitz constants:
`|ā| + |Q̄ − Q| ≤ inventoryLip` and `|Q̄_T − Q_T| ≤ |Q_T| + |Q̄_T − Q_T|`. -/
theorem inventoryLawLip_le :
    max (inventoryLawLip abar Q Qbar) (inventoryLawLipT QT QbarT)
      ≤ max (inventoryLip κ abar R Q Qbar) (inventoryLipT QT QbarT) := by
  refine max_le_max ?_ ?_
  · unfold inventoryLawLip inventoryLip
    have := abs_nonneg κ
    have := inv_nonneg.mpr (abs_nonneg R)
    have := abs_nonneg Q
    have := abs_nonneg abar
    linarith
  · unfold inventoryLawLipT inventoryLipT
    linarith [abs_nonneg QT]

/-- **Appendix D.2: the inventory benchmark satisfies the printed assumptions of the
a-posteriori paper together, with one set of data.** Over any filtered probability space, for a
horizon `T > 0` and an initial datum `ξ₀ ∈ L²(ℱ₀)`, with `R ≥ 0` and `Q, Q̄, Q_T, Q̄_T > 0`,
and with the one constant `L = max(inventoryLip, inventoryLipT)`: the joint Borel measurability of
§2.3, Assumption 2.2, Assumption 2.3 with `L`, Assumption 2.5 with `G = 1`, `α = min(Q_T, Q̄_T)`,
`β₁ = 0` and `β₂ = min(Q, Q̄)`, Convention 3.1 on every grid with `G = 1`, `L`, `β₁ = 0` and `β₂`,
Assumption 6.4, and Assumption C.1 with `L_μ = L`. -/
theorem inventory_assumptionsB (hT : 0 < T) (hR : 0 ≤ R) (hQ : 0 < Q) (hQbar : 0 < Qbar)
    (hQT : 0 < QT) (hQbarT : 0 < QbarT) {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hξm : StronglyMeasurable[ℱ 0] ξ₀) (hξ : MemLp ξ₀ 2 P) :
    JointBorel T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀)
      ∧ Assumption22 ℱ P T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) ξ₀
      ∧ Assumption23 ℱ P T (max (inventoryLip κ abar R Q Qbar) (inventoryLipT QT QbarT))
          (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀)
      ∧ Assumption25 ℱ P T (1 : Matrix (Fin n) (Fin n) ℝ) (min QT QbarT) 0 (min Q Qbar)
          (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀)
      ∧ (∀ N, Convention31 ℱ P T N (1 : Matrix (Fin n) (Fin n) ℝ)
          (max (inventoryLip κ abar R Q Qbar) (inventoryLipT QT QbarT)) 0 (min Q Qbar)
          (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀))
      ∧ CoeffTimeRegular T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀)
      ∧ AssumptionC1 T (max (inventoryLip κ abar R Q Qbar) (inventoryLipT QT QbarT))
          (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) := by
  have hJ := jointBorel_inventory (ν := ν) (κ := κ) (abar := abar) (R := R) (Q := Q)
    (Qbar := Qbar) (QT := QT) (QbarT := QbarT) (σ₀ := σ₀) (h₀ := h₀) T
  have h23 : Assumption23 ℱ P T (max (inventoryLip κ abar R Q Qbar) (inventoryLipT QT QbarT))
      (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) :=
    assumption23_iff.mpr ⟨APosteriori.inventoryLip_nonneg.trans (le_max_left _ _),
      APosteriori.diagonalLipschitzH_inventory (le_max_left _ _),
      APosteriori.terminalLipschitz_inventory (le_max_right _ _)⟩
  obtain ⟨hconst, hM, hMT⟩ := APosteriori.assumption25_inventory (ℱ := ℱ) (P := P) (T := T)
    (ν := ν) (κ := κ) (abar := abar) (σ₀ := σ₀) (h₀ := h₀) hR hQ hQbar hQT hQbarT
  have h25 := Assumption25.of_monotone hJ h23 hconst hM hMT
  have hreg := APosteriori.coeffTimeRegular_inventory (ν := ν) (κ := κ) (abar := abar) (R := R)
    (Q := Q) (Qbar := Qbar) (QT := QT) (QbarT := QbarT) (σ₀ := σ₀) (h₀ := h₀) T
  exact ⟨hJ, ⟨hξm, hξ,
      originValues_iff_coeffOrigin.mpr (APosteriori.coeffOrigin_inventory T)⟩, h23, h25,
    convention31_of_assumptions hT hJ h23 h25 hreg, hreg,
    (assumptionC1_inventory T).mono inventoryLawLip_le⟩

/-- **Without the mean-field adjoint term, Assumption 2.5 with `G = 1` fails.** For a horizon
`T > 0`, `n ≥ 1`, `R > 0`, `Q̄ > 0` and `ā² ≥ 4 Q̄ R⁻¹`, the inventory benchmark without the term
`−ā m_Y(μ)` in its driver satisfies Assumption 2.5 with `G = 1` for no constants `α, β₁, β₂`. -/
theorem not_assumption25_inventoryNoAdjoint (hT : 0 < T) (hn : 0 < n) (hR : 0 < R)
    (hQbar : 0 < Qbar) (habar : 4 * Qbar * R⁻¹ ≤ abar ^ 2) (α β₁ β₂ : ℝ) :
    ¬ Assumption25 ℱ P T (1 : Matrix (Fin n) (Fin n) ℝ) α β₁ β₂
      (inventoryCoeffsNoAdjoint ν κ abar R Q Qbar QT QbarT σ₀ h₀) := fun h =>
  APosteriori.not_diagonalMonotone_inventoryNoAdjoint hT hn hR hQbar habar
    h.constants.β₁_nonneg h.constants.β₂_nonneg h.constants.backward_or_forward
    h.diagonalMonotone

end Assumptions

/-! ### Theorems 3.8 and 4.3 -/

section Discrete

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n : ℕ} {T : ℝ} {N : ℕ}
  {κ abar R Q Qbar QT QbarT : ℝ}

/-- **The threshold `τ₀` of the inventory benchmark is positive**: for `n ≥ 1`, `T ≥ 0` and
`Q, Q̄, Q_T, Q̄_T > 0`, `apostMesh 1 L T (min(Q_T, Q̄_T)) 0 (min(Q, Q̄)) > 0` for every `L`. -/
theorem apostMesh_inventory_pos (hn : 0 < n) (hT : 0 ≤ T) (hQ : 0 < Q) (hQbar : 0 < Qbar)
    (hQT : 0 < QT) (hQbarT : 0 < QbarT) (L : ℝ) :
    0 < apostMesh (1 : Matrix (Fin n) (Fin n) ℝ) L T (min QT QbarT) 0 (min Q Qbar) :=
  apostMesh_pos MVFBSDEJ.WellPosedness.System.rank_one_eq_min hn.ne' hn.ne' hT
    (APosteriori.constants_inventory hQ hQbar hQT hQbarT)

/-- **Theorems 3.8 and 4.3 for the mean-field inventory benchmark** of §8.2.4, over
`enlJoint 𝒢₀ D h𝒢₀`, for `n ≥ 1`, `R ≥ 0`, `Q, Q̄, Q_T, Q̄_T > 0` and an initial datum
`ξ₀ ∈ L²(ℱ₀)`: with `L = max(inventoryLip, inventoryLipT)`, `α = min(Q_T, Q̄_T)` and
`β₂ = min(Q, Q̄)`, for `τ ≤ τ₀ = apostMesh 1 L T α 0 β₂` the discrete scheme has an exact
solution `Θπ` following the inventory coefficients with initial value `ξ₀`, unique up to almost
everywhere agreement among exact solutions following them, and every candidate `Θ ∈ 𝒮_π`
satisfies `C_eff⁻¹ Eπ ≤ Dπ ≤ C_rel Eπ` against it, with `C_eff = effConst (10 L²) T` and
`C_rel = constRelOfRank 1 (10 L²) T α 0 β₂`. -/
theorem wellPosed_two_sided_inventory
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hn : 0 < n) [NeZero N] (hτ : 0 < T / N)
    (hR : 0 ≤ R) (hQ : 0 < Q) (hQbar : 0 < Qbar) (hQT : 0 < QT) (hQbarT : 0 < QbarT)
    {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)} (hξm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀)
    (hξ : MemLp ξ₀ 2 P) :
    let I : Matrix (Fin n) (Fin n) ℝ := 1
    let C := inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀
    let L := max (inventoryLip κ abar R Q Qbar) (inventoryLipT QT QbarT)
    T / N ≤ apostMesh I L T (min QT QbarT) 0 (min Q Qbar) →
    ∃ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n n,
      Θπ.IsScheme ∧ Θπ.Follows C T ∧ (∀ a, (Θπ.fwd a).X 0 = fun ω => ξ₀ ω a)
      ∧ (∀ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n n, Θ'.IsScheme →
        Θ'.Follows C T → (∀ a, (Θ'.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
        (∀ a i, (Θ'.fwd a).X i =ᵐ[P] (Θπ.fwd a).X i)
          ∧ (∀ c i, (Θ'.bwd c).Y i =ᵐ[P] (Θπ.bwd c).Y i)
          ∧ (∀ c i, (Θ'.bwd c).M i =ᵐ[P] (Θπ.bwd c).M i)
          ∧ ∀ c i, (Θ'.bwd c).Z i =ᵐ[P] (Θπ.bwd c).Z i)
      ∧ ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n n,
        (GridTuple.effConst (10 * L ^ 2) T)⁻¹ * Θ.Epi C T (fun a ω => ξ₀ ω a) ≤ Θ.Dpi Θπ.cand
          ∧ Θ.Dpi Θπ.cand
            ≤ constRelOfRank I (10 * L ^ 2) T (min QT QbarT) 0 (min Q Qbar)
              * Θ.Epi C T fun a ω => ξ₀ ω a := by
  intro I C L hτs
  obtain ⟨hJ, h22, h23, h25, h31, -, -⟩ := inventory_assumptionsB (ℱ := enlJoint 𝒢₀ D h𝒢₀)
    (P := P) (ν := ν) (κ := κ) (abar := abar) (σ₀ := σ₀) (h₀ := h₀)
    (gridStep_pos_iff.mp hτ) hR hQ hQbar hQT hQbarT hξm hξ
  obtain ⟨Θπ, hs, hf, h0, h1, h2⟩ := wellPosed_two_sided_of_assumptions D h𝒢₀ hind₀ hn hn hτ
    hJ h22 h23 MVFBSDEJ.WellPosedness.System.rank_one_eq_min h25 (h31 N) hτs
  exact ⟨Θπ, hs, hf, h0, h1, h2⟩

end Discrete

end APosteriori.Spec
