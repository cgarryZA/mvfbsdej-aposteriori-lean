/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Matching.Regularity
import APosteriori.Uniform.MatchingData

/-!
# First-order path regularity for matching noise feedback, uniformly in the data

For coefficients with additive law terms and matching linear noise feedback, `Reg(τ) ≤ K τ` with a
constant `K` that depends on the dimensions, the horizon, the constants `L, α, β₁, β₂, κ`, the
matrix `G` and bounds of the origin values in `L²(0, T)` and of `𝔼|ξ₀|²` alone. The mark measure is
σ-finite and does not enter the constant.

## Main statements

* `exists_reg_matching_le_uniform` — `Reg(τ) ≤ K τ`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged APosteriori.WellPosedness.System
open MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Stability

universe u v w

/-- The constant noise coefficients are bounded by the origin values in `L²(0, T)`. -/
theorem enorm_noise_sq_le {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {T : ℝ} (hT : 0 < T)
    {G : Matrix (Fin m) (Fin n) ℝ} {κ : ℝ}
    {b₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {b₂ : ℝ → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin n)}
    {f₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {f₂ : ℝ → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin m)}
    {g₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {g₂ : P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
    {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {H₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν} {B : ℝ≥0∞}
    (hB : ∫⁻ s in Set.Icc (0 : ℝ) T,
      originSq (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀) s ≤ B) :
    ‖σ₀‖ₑ ^ 2 ≤ B / ENNReal.ofReal T ∧ ‖H₀‖ₑ ^ 2 ≤ B / ENNReal.ofReal T := by
  have h0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.2 hT).ne'
  have key : ∀ x : ℝ≥0∞, (∀ s, x ≤ originSq (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀) s) →
      x ≤ B / ENNReal.ofReal T := fun x hx => by
    rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)]
    refine le_trans (le_of_eq ?_) ((lintegral_mono hx).trans hB)
    simp
  refine ⟨key _ fun s => ?_, key _ fun s => ?_⟩
  · have e : (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀).σ s 0 (P2.dirac 0) = σ₀ := by
      simp [matchingLawCoeffs]
    rw [originSq, e]
    exact (le_add_self.trans le_self_add).trans le_self_add
  · have e : (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀).h s 0 (P2.dirac 0) = H₀ := by
      simp [matchingLawCoeffs]
    rw [originSq, e]
    exact le_add_self.trans le_self_add

/-- **First-order path regularity for matching noise feedback, uniformly in the data.** Given the
dimensions `n, m, d ≥ 1`, the horizon `T > 0`, the constants `L, α, β₁, β₂, κ`, a matrix `G` of full
rank and bounds `K₀, Kξ`, there is `K < ∞` such that `Reg(τ) ≤ K τ` on every uniform grid for every
driver, all coefficients `b = b₁(t, x, y) + b₂(t, μ)`, `f = f₁(t, x, y) + f₂(t, μ)`,
`g = g₁(x) + g₂(ρ)`, `σ = σ₀ - κ Gᵀ z`, `h(e) = H₀(e) - κ Gᵀ u(e)` under Assumptions 2.2 to 2.5 with
these constants, `∫₀ᵀ ∑_ψ |ψ(s, 0, δ₀)|² ds ≤ K₀` and `|g(0, δ₀)|² ≤ K₀`, and every solution with
`𝔼|ξ₀|² ≤ Kξ`. -/
theorem exists_reg_matching_le_uniform {n m d : ℕ} (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) {T : ℝ}
    (hT : 0 < T) (L α β₁ β₂ κ : ℝ) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G.rank = min m n)
    (K₀ Kξ : ℝ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
      {E : Type v} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
      [MeasurableSpace.CountablyGenerated E] {P : Measure Ω} [IsProbabilityMeasure P]
      {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
      {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}
      {b₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
      {b₂ : ℝ → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin n)}
      {f₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
      {f₂ : ℝ → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin m)}
      {g₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
      {g₂ : P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
      {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {H₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
      {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
      {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ},
      JointBorel T (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀) →
      OriginValues T (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀) →
      Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L
        (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀) →
      Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂
        (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀) →
      ∫⁻ s in Set.Icc (0 : ℝ) T, originSq (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀) s
        ≤ ENNReal.ofReal K₀ →
      ‖(matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀).g 0 (P2.dirac 0)‖ₑ ^ 2
        ≤ ENNReal.ofReal K₀ →
      ∫⁻ ω, esq (fun i => ξ₀ i ω) ∂P ≤ ENNReal.ofReal Kξ →
      SolutionSEnl D h𝒢₀ hind₀ T (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀) ξ₀ X Y Z U γ →
      ∀ N : ℕ, reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U ≤ K * ENNReal.ofReal (T / N) := by
  by_cases hs : 0 ≤ L ∧ 0 ≤ κ
  swap
  · refine ⟨0, by simp, ?_⟩
    intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀ ξ₀ X Y Z U γ hJ _ h23 h25
      _ _ _ h
    obtain ⟨X', Y', -, -, hsol⟩ := h.toPaperWeakSolution.exists_solves hT
    exact absurd ⟨h23.nonneg, (admissible_frozenData hn hm hd hT hJ h23 hG h25 hsol).κ_nonneg⟩ hs
  obtain ⟨hL, hκ⟩ := hs
  obtain ⟨A, -, hA⟩ := MatchingData.exists_stabConst_le_uniform.{v} d T L α β₁ β₂ κ G hL hκ
  set S : ℝ≥0∞ := ENNReal.ofReal K₀ / ENNReal.ofReal T
  have hS : S ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hT).ne'
  set Mz : ℝ≥0∞ := ENNReal.ofReal (aprioriConst T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖
    (sMin G ^ 2)⁻¹ α β₁ β₂ 1) * (ENNReal.ofReal Kξ + ENNReal.ofReal K₀ + 2 * ENNReal.ofReal K₀)
  set F : ℝ≥0∞ := ENNReal.ofReal (20 * (2 * L) ^ 2) * ((ENNReal.ofReal T + 1) * Mz)
    + 2 * ENNReal.ofReal K₀
  refine ⟨matchingRegConst d T L κ A G S F, matchingRegConst_ne_top d T L κ A G hS (by
    simp only [F, Mz]
    finiteness), ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀ ξ₀ X Y Z U γ hJ horig h23 h25 hO
    hg hξ h N
  obtain ⟨X', Y', hX, hY, hsol⟩ := h.toPaperWeakSolution.exists_solves hT
  have hadm := admissible_frozenData hn hm hd hT hJ h23 hG h25 hsol
  have hfro := solves_frozenData hsol
  have ht := h.toPaperWeakTuple
  obtain ⟨hσS, hHS⟩ := enorm_noise_sq_le hT hO
  set C := matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀
  set M := frozenData G κ C σ₀ H₀ T (fun s => lawP2 P (tupleAt ν X' Y' Z U s))
    (lawP2 P (stateVec X' T))
  -- the energies of the drift and of the driver
  have hsize : supSize P ν T X' Y' Z U ≤ Mz := by
    rw [supSize_eq_of_eqOn (P := P) (ν := ν) hX hY Z U]
    refine (h.supSize_le_data hT hJ horig h23 hG h25).trans ?_
    simp only [Mz]
    gcongr
  have hF : ∑ i, Brownian.Ito.energy P T (driftProc P T M.coeffs X' Y' Z U i)
      + ∑ k, Brownian.Ito.energy P T (driverProc P T M.coeffs X' Y' Z U k) ≤ F := by
    have e1 : ∀ i, Brownian.Ito.energy P T (driftProc P T M.coeffs X' Y' Z U i)
        = Brownian.Ito.energy P T (driftProc P T C X' Y' Z U i) := fun i =>
      lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => by
        simp only [driftProc, Set.indicator_of_mem hs, M, MatchingData.coeffs, frozenData]
        rfl
    have e2 : ∀ k, Brownian.Ito.energy P T (driverProc P T M.coeffs X' Y' Z U k)
        = Brownian.Ito.energy P T (driverProc P T C X' Y' Z U k) := fun k =>
      lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => by
        simp only [driverProc, Set.indicator_of_mem hs, M, MatchingData.coeffs, frozenData]
        rfl
    simp only [e1, e2]
    refine (energy_drift_add_driver_le hsol hT.le hJ h23).trans ?_
    simp only [F]
    gcongr
  rw [reg, regIntegrand_eq ht, ← regState_congr hT.le hX hY]
  exact hadm.regState_add_cellDefect_le (hind₀ := hind₀) hT hfro (zMat_energy_lt_top ht)
    (uFib_energy_lt_top ht) (hA M rfl rfl) hσS hHS hF N

end APosteriori
