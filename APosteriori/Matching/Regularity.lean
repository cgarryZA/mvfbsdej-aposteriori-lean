/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Matching.Freeze
import APosteriori.Matching.Rate
import APosteriori.Reg

/-!
# First-order path regularity for matching noise feedback

For coefficients with additive law terms and matching linear noise feedback, the path-regularity
modulus of every solution is at most a constant times the mesh, infinite jump activity included.

## Main statements

* `exists_reg_matching_le` — `Reg(τ) ≤ C τ`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged APosteriori.WellPosedness.System

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The state part of the path-regularity modulus depends on the processes on `[0, T]` only. -/
theorem regState_congr {T : ℝ} (hT : 0 ≤ T) {X X' : Fin n → ℝ → Ω → ℝ} {Y Y' : Fin m → ℝ → Ω → ℝ}
    (hX : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, X' i t = X i t)
    (hY : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) T, Y' k t = Y k t) (N : ℕ) :
    regState P T N X' Y' = regState P T N X Y := by
  have eX : ∀ t ∈ Set.Icc (0 : ℝ) T, stateVec X' t = stateVec X t := fun t ht => by
    funext ω
    simp only [stateVec, hX _ t ht]
  have eY : ∀ t ∈ Set.Icc (0 : ℝ) T, stateVec Y' t = stateVec Y t := fun t ht => by
    funext ω
    simp only [stateVec, hY _ t ht]
  unfold regState
  refine iSup_congr fun i => iSup_congr fun hi => iSup_congr fun t => iSup_congr fun ht => ?_
  have hc := Icc_gridPt_subset hT (Finset.mem_range.1 hi)
  have h0 : gridPt T N i ∈ Set.Icc (0 : ℝ) T := hc ⟨le_rfl, ht.1.trans ht.2⟩
  rw [eX t (hc ht), eY t (hc ht), eX _ h0, eY _ h0]

/-- **First-order path regularity for matching noise feedback.** Let
`b = b₁(t, x, y) + b₂(t, μ)`, `f = f₁(t, x, y) + f₂(t, μ)`, `g = g₁(x) + g₂(ρ)`,
`σ = σ₀ - κ Gᵀ z` and `h(e) = H₀(e) - κ Gᵀ u(e)` satisfy Assumptions 2.3 to 2.5. Every solution
satisfies `Reg(τ) ≤ C τ` with a constant independent of the grid. -/
theorem exists_reg_matching_le {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
    {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} (hn : 0 < n) (hm : 0 < m)
    (hd : 0 < d) {T L α β₁ β₂ κ : ℝ} (hT : 0 < T) {G : Matrix (Fin m) (Fin n) ℝ}
    {b₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {b₂ : ℝ → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin n)}
    {f₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {f₂ : ℝ → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin m)}
    {g₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {g₂ : P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
    {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {H₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
    {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
    {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}
    (hJ : JointBorel T (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀))
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L
      (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀))
    (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂
      (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀))
    (h : SolutionSEnl D h𝒢₀ hind₀ T (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀)
      ξ₀ X Y Z U γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℕ,
      reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U ≤ C * ENNReal.ofReal (T / N) := by
  obtain ⟨X', Y', hX, hY, hsol⟩ := h.toPaperWeakSolution.exists_solves hT
  have hadm := admissible_frozenData hn hm hd hT hJ h23 hG h25 hsol
  have hfro := solves_frozenData hsol
  have ht := h.toPaperWeakTuple
  obtain ⟨C₁, hC₁, h1⟩ := hadm.exists_regState_le (hind₀ := hind₀) hT hfro
  obtain ⟨C₂, hC₂, h2⟩ := hadm.exists_cellDefect_le (hind₀ := hind₀) hT hfro
    (zMat_energy_lt_top ht) (uFib_energy_lt_top ht)
  refine ⟨C₁ + C₂, ENNReal.add_ne_top.2 ⟨hC₁, hC₂⟩, fun N => ?_⟩
  rw [reg, regIntegrand_eq ht, ← regState_congr hT.le hX hY, add_mul]
  exact add_le_add (h1 N) (h2 N)

end APosteriori
