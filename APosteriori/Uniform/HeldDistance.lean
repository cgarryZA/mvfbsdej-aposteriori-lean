/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Interpolation.Equivalence
import APosteriori.Uniform.AprioriBound

/-!
# The integrand part of the modulus with an explicit constant

The integrand part of the path-regularity modulus of a solution is at most
`K (τ + ω(τ)² + 𝔼|Mπ_N|²)` on every uniform grid, with `K` an explicit function of the stability
constant `A`, the Lipschitz constant `L`, the horizon, the number `d` of Brownian motions, a bound
`B` of the squared origin values and a bound `M` of the size of the solution. No threshold for the
step enters: where `τ + ω(τ)²` is not small, the modulus is at most `M`.

## Main statements

* `heldWeight`, `heldConst` — the smallness weight and the constant.
* `IsHeldInterp.supSize_sub_le_of_small` — the distance of a held interpolation to a solution.
* `regIntegrand_le_supSize` — the integrand part is below the size of the solution.
* `SolutionSEnl.regIntegrand_le_martingale` — the bound on every grid.
-/

open MeasureTheory ProbabilityTheory Filter Topology WithLp
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ
  MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.System
  APosteriori.WellPosedness.System APosteriori.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.Law MVFBSDEJ.WellPosedness

universe u v w

section Constants

/-- The weight `A p (2 T + 1)` of `τ + ω(τ)²` in the smallness condition of the comparison with a
held interpolation. -/
noncomputable def heldWeight (A L T : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal A * (2 * ENNReal.ofReal (20 * L ^ 2) * (3 * (ENNReal.ofReal T + d + 1))
    * (ENNReal.ofReal (20 * L ^ 2) + 1) + 48) * (2 * ENNReal.ofReal T + 1)

/-- The constant of the distance of a held interpolation to a solution of size at most `M`, for
squared origin values at most `B`. -/
noncomputable def heldConst (A L T : ℝ) (d : ℕ) (B M : ℝ≥0∞) : ℝ≥0∞ :=
  2 * (ENNReal.ofReal A * (2 + 2 * ENNReal.ofReal (20 * L ^ 2) * ENNReal.ofReal T) + 1
    + ENNReal.ofReal A * (2 * (2 * ENNReal.ofReal (20 * L ^ 2) * (3 * (ENNReal.ofReal T + d + 1))
        * (ENNReal.ofReal (20 * L ^ 2) + 1) + 48) * (2 * ENNReal.ofReal T + 1) * M
      + (4 * ENNReal.ofReal (20 * L ^ 2) * (3 * (ENNReal.ofReal T + d + 1)) * B * ENNReal.ofReal T
        + 24 * ENNReal.ofReal T)))

/-- The smallness weight is finite. -/
theorem heldWeight_ne_top (A L T : ℝ) (d : ℕ) : heldWeight A L T d ≠ ⊤ := by
  unfold heldWeight
  finiteness

/-- The constant of the distance is finite. -/
theorem heldConst_ne_top (A L T : ℝ) (d : ℕ) {B M : ℝ≥0∞} (hB : B ≠ ⊤) (hM : M ≠ ⊤) :
    heldConst A L T d B M ≠ ⊤ := by
  unfold heldConst
  finiteness

end Constants

section Held

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T : ℝ} {N : ℕ} {C : Coeffs ν n m d}
  {θ : ℕ → Ω → TupleH ν n m d} {e : ℝ≥0∞} {x₀ : Fin n → Ω → ℝ} {b : Fin n → Ω → ℝ → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {σ : Fin n → ℝ → Ω → Fin d → ℝ} {η : Fin n → ℝ → Ω → E → ℝ}
  {y₀ : Fin m → Ω → ℝ} {φ : Fin m → Ω → ℝ → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}
  {ξ₀ : Fin n → Ω → ℝ} {X' : Fin n → ℝ → Ω → ℝ} {Y' : Fin m → ℝ → Ω → ℝ}
  {Z' : Fin m → ℝ → Ω → Fin d → ℝ} {U' : Fin m → ℝ → Ω → E → ℝ} {γ' : Fin n → ℝ → Ω → E → ℝ}
  {L cG α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}

/-- **The distance of a held interpolation to a solution**, with explicit constants: if the squared
origin values are at most `B`, the size of the solution is at most `M` and
`w (τ + ω(τ)²) ≤ 1/4` for the smallness weight `w`, the distance in `𝒮` is at most
`K (τ + ω(τ)² + e)` with `K = heldConst A L T d B M` and `A` the stability constant. -/
theorem IsHeldInterp.supSize_sub_le_of_small
    (h : IsHeldInterp D ℱ hℱW hℱN T N C θ e x₀ b X σ η y₀ φ Y Z U)
    (hS : Solves D ℱ hℱW hℱN T C ξ₀ X' Y' Z' U' γ')
    (hx : ∫⁻ ω, esq (fun a => ξ₀ a ω - x₀ a ω) ∂P ≤ e)
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    (hN : 0 < N)
    (hC : CoeffBorel T C) (hg : ∀ ρ, Measurable fun x => C.g x ρ) (horig : CoeffOrigin T C)
    (hL : DiagonalLipschitzH ℱ P T L C)
    (hLn : ∀ i < N, APosteriori.DiagonalLipschitzHAt ℱ P (gridPt T N i) L C)
    (hLT : TerminalLipschitz ℱ P T L C.g) (hcG : 0 ≤ cG)
    (hGf : n ≤ m → GCoerciveForward (GX G) cG) (hGb : m ≤ n → GCoerciveBackward (GX G) cG)
    (hconst : Constants n m α β₁ β₂) (hM : DiagonalMonotone ℱ P T G β₁ β₂ C)
    (hMT : TerminalMonotone ℱ P T G α C.g) {B M : ℝ≥0∞}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, originSq C t ≤ B) (hS' : supSize P ν T X' Y' Z' U' ≤ M)
    (hsm : heldWeight (aprioriConst T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖ cG α β₁ β₂ 1)
      L T d * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2) ≤ 1 / 4) :
    supSize P ν T (fun a t ω => X' a t ω - X a t ω) (fun c t ω => Y' c t ω - Y c t ω)
        (fun c t ω j => Z' c t ω j - Z c t ω j) (fun c t ω x => U' c t ω x - U c t ω x)
      ≤ heldConst (aprioriConst T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖ cG α β₁ β₂ 1)
          L T d B M * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2 + e) := by
  obtain ⟨hSt, hle⟩ := h.supSize_sub_le hS hx 𝒲 hℱ0 hnull hT hN hC hg horig hL hLn hB hLT hcG
    hGf hGb hconst hM hMT
  have hW := h.sum_node_le hT hN hS.progTuple
  unfold heldWeight at hsm
  unfold heldConst
  set A := ENNReal.ofReal
    (aprioriConst T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖ cG α β₁ β₂ 1)
  set l := ENNReal.ofReal (20 * L ^ 2) with hl
  set TT := ENNReal.ofReal T with hTT
  set κ : ℝ≥0∞ := 3 * (TT + d + 1) with hκ
  set p := 2 * l * κ * (l + 1) + 48 with hp
  set q := 4 * l * κ * B * TT + 24 * TT with hq
  refine (absorb_distance hSt hle hW ?_ hsm).trans ?_
  · rw [two_mul]
    exact le_self_add.trans le_self_add
  · set ρ := ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2
    calc _ ≤ 2 * ((A * (2 + 2 * l * TT) + 1) * (ρ + e)
          + A * (2 * p * (2 * TT + 1) * M + q) * (ρ + e)) := by
          gcongr
          · exact le_add_self
          · exact le_self_add
      _ = _ := by ring

/-- **The integrand part of the modulus is at most the size of the solution.** -/
theorem regIntegrand_le_supSize (ht : PaperWeakTuple ℱ P ν T X Y Z U) (hT : 0 ≤ T) :
    regIntegrand ℱ P ν T N Z U ≤ supSize P ν T X Y Z U := by
  rw [regIntegrand_eq ht, supSize, add_assoc (_ + _) (∑ _, ∑ _, _)]
  refine le_trans ?_ le_add_self
  refine add_le_add
    ((cellDefect_le hT (stronglyMeasurable_zMat_of_tuple ht) (zMat_energy_lt_top ht)).trans
      (le_of_eq ?_))
    ((cellDefect_le hT (stronglyMeasurable_uFib_of_tuple ht) (uFib_energy_lt_top ht)).trans ?_)
  · exact lintegral_zMat_sq (fun k j => measurable_Z_of_tuple ht k j) (Set.Icc 0 T)
  · exact lintegral_uFib_sq_le (measurable_U_of_tuple ht) (Set.Icc 0 T)

end Held

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {D : LevyDriver.{u, v, w} P d ν}
  {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T L α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **The integrand part of the path-regularity modulus by the orthogonal martingale of the
scheme**, on every uniform grid and with an explicit constant: with `A` the stability constant,
squared origin values at most `B` and a solution of size at most `M`,
`∑_i 𝔼 ∫ (|Z − Ž_i|² + ‖U − Ǔ_i‖²) ds ≤ (K + 4 w M) (τ + ω(τ)² + 𝔼|Mπ_N|²)`, where
`K = heldConst A L T d B M` and `w = heldWeight A L T d`. -/
theorem SolutionSEnl.regIntegrand_le_martingale
    (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hT : 0 < T) (hJ : JointBorel T C)
    (horig : OriginValues T C) (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C)
    (hG : G.rank = min m n) (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C)
    (hreg : CoeffTimeRegular T C) {A : ℝ}
    (hA : A = aprioriConst T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ 1)
    {B M : ℝ≥0∞} (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, originSq C t ≤ B)
    (hM : supSize P ν T X Y Z U ≤ M) {N : ℕ} (hτ : 0 < T / N)
    (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) (hs : Θπ.IsScheme)
    (hf : Θπ.Follows C T) (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) :
    regIntegrand (enlJoint 𝒢₀ D h𝒢₀) P ν T N Z U
      ≤ (heldConst A L T d B M + 4 * heldWeight A L T d * M)
        * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2
          + ∑ c, ∫⁻ ω, ‖(Θπ.bwd c).M (Fin.last N) ω‖ₑ ^ 2 ∂P) := by
  have ht := h.toPaperWeakTuple
  have hLH := lipInterior_iff_diagonalLipschitzH.mp h23.interior
  have hLT := lipTerminal_iff_terminalLipschitz.mp h23.terminal
  obtain ⟨X₁, Y₁, hX₁, hY₁, h₁⟩ := h.toPaperWeakSolution.exists_solves hT
  have hM₁ : supSize P ν T X₁ Y₁ Z U ≤ M := by
    rwa [supSize_eq_of_eqOn (P := P) (ν := ν) hX₁ hY₁ Z U]
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hτ
  subst hA
  rw [add_mul]
  rcases le_or_gt (heldWeight (aprioriConst T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖
      (sMin G ^ 2)⁻¹ α β₁ β₂ 1) L T d
      * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2)) (1 / 4) with hsm | hsm
  · refine le_trans ?_ le_self_add
    obtain ⟨θ, b, X₂, σ, η, φ, Y₂, Z₂, U₂, -, hI⟩ := HVecTuple.exists_isHeldInterp hT hN hs hf
    have h0 : ∫⁻ ω, esq (fun a => ξ₀ a ω - (Θπ.fwd a).X 0 ω) ∂P
        ≤ ∑ c, ∫⁻ ω, ‖(Θπ.bwd c).M (Fin.last N) ω‖ₑ ^ 2 ∂P := by
      refine le_trans (le_of_eq ?_) zero_le
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_all_iff.mpr hξ] with ω hω
      simp [esq, hω]
    refine (regIntegrand_le_sum_energy hI hT hN ht).trans (le_trans ?_
      (hI.supSize_sub_le_of_small h₁ h0 (crossWitnessEnl D h𝒢₀ hind₀)
        (hF0_enlJoint D h𝒢₀) (fun _ hs h0 => measurableSet_enlJoint_of_null D h𝒢₀ hs h0) hT hN
        (jointBorel_iff.mp hJ).1.toCoeffBorel hJ.measurable_g_section
        (originValues_iff_coeffOrigin.mp horig) hLH
        (nodeHyps_of_coeffTimeRegular hT (jointBorel_iff.mp hJ).1 hreg hLH hLT
          h25.diagonalMonotone h25.terminalMonotone N).lipschitz hLT
        (inv_nonneg.mpr (sq_nonneg (sMin G))) (gCoerciveForward_of_rank hG)
        (gCoerciveBackward_of_rank hG) h25.constants h25.diagonalMonotone h25.terminalMonotone
        hB hM₁ hsm))
    unfold supSize
    rw [add_assoc (_ + _) (∑ _, ∑ _, _)]
    exact le_add_self
  · refine le_trans ?_ le_add_self
    set w := heldWeight (aprioriConst T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖
      (sMin G ^ 2)⁻¹ α β₁ β₂ 1) L T d
    set ρ := ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2
    have h1 : (1 : ℝ≥0∞) ≤ 4 * (w * ρ) := by
      calc (1 : ℝ≥0∞) = 4 * (1 / 4) := by
            rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        _ ≤ _ := by gcongr
    calc _ ≤ M := (regIntegrand_le_supSize ht hT.le).trans hM
      _ ≤ 4 * (w * ρ) * M := le_mul_of_one_le_left zero_le h1
      _ = 4 * w * M * ρ := by ring
      _ ≤ _ := by gcongr; exact le_self_add

end APosteriori
