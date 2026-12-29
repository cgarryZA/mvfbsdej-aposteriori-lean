/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Matching.Coeffs
import APosteriori.StateIncrement
import APosteriori.WellPosedness.Stability.LinearInitialWeight

/-!
# Existence and localised stability for matching noise feedback

For admissible matching data over the filtration of the driver enlarged by an independent
σ-algebra, the system is solvable from every square-integrable initial datum, and the difference of
two solutions on an event `A` known at time `0` is controlled by the difference of the initial data
on `A`.

## Main definitions

* `MatchingData.SolvesEnl` — solutions over the enlarged filtration.

## Main statements

* `MatchingData.solves_piecewise` — two solutions pasted along an event known at time `0`.
* `MatchingData.Admissible.exists_solves` — existence.
* `MatchingData.Admissible.setLIntegral_sub_sq_le` — the localised stability estimate.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc
open scoped ENNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.BrownianPoisson
open MVFBSDEJ.WellPosedness.Stability APosteriori.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Existence

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {T L α β₁ β₂ : ℝ}
  {M : MatchingData ν n m d}

namespace MatchingData

section Piecewise

variable {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {ξ ξ' : Fin n → Ω → ℝ} {X X' : Fin n → ℝ → Ω → ℝ} {Y Y' : Fin m → ℝ → Ω → ℝ}
  {Z Z' : Fin m → ℝ → Ω → Fin d → ℝ} {U U' : Fin m → ℝ → Ω → E → ℝ}
  {γ γ' : Fin n → ℝ → Ω → E → ℝ} {A : Set Ω}

/-- The value `a` on the event `A` and `b` off it. -/
noncomputable def paste (A : Set Ω) (ω : Ω) (a b : ℝ) : ℝ :=
  A.indicator (fun _ => 1) ω * a + Aᶜ.indicator (fun _ => 1) ω * b

omit mΩ in
theorem paste_of_mem {ω : Ω} (hω : ω ∈ A) (a b : ℝ) : paste A ω a b = a := by
  simp [paste, hω]

omit mΩ in
theorem paste_of_notMem {ω : Ω} (hω : ω ∉ A) (a b : ℝ) : paste A ω a b = b := by
  simp [paste, hω]

/-- **Two solutions pasted along an event known at time `0` form a solution** from the pasted
initial datum. -/
theorem solves_piecewise (h : Solves D ℱ hℱW hℱN T M.coeffs ξ X Y Z U γ)
    (h' : Solves D ℱ hℱW hℱN T M.coeffs ξ' X' Y' Z' U' γ') (hT : 0 ≤ T)
    (hA : ∀ t, MeasurableSet[ℱ t] A) :
    Solves D ℱ hℱW hℱN T M.coeffs (fun i ω => paste A ω (ξ i ω) (ξ' i ω))
      (fun i t ω => paste A ω (X i t ω) (X' i t ω)) (fun k t ω => paste A ω (Y k t ω) (Y' k t ω))
      (fun k s ω j => paste A ω (Z k s ω j) (Z' k s ω j))
      (fun k s ω e => paste A ω (U k s ω e) (U' k s ω e))
      (fun i s ω e => paste A ω (γ i s ω e) (γ' i s ω e)) := by
  have hη : ∀ t, StronglyMeasurable[ℱ t] (A.indicator fun _ => (1 : ℝ)) := fun t =>
    (@stronglyMeasurable_const _ _ (ℱ t) _ _).indicator (hA t)
  have hη' : ∀ t, StronglyMeasurable[ℱ t] (Aᶜ.indicator fun _ => (1 : ℝ)) := fun t =>
    (@stronglyMeasurable_const _ _ (ℱ t) _ _).indicator (hA t).compl
  have hb : ∀ (B : Set Ω) (ω : Ω), |B.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := fun B ω => by
    by_cases hω : ω ∈ B <;> simp [hω]
  let X₀ : Fin n → ℝ → Ω → ℝ := fun i t ω => paste A ω (X i t ω) (X' i t ω)
  let Y₀ : Fin m → ℝ → Ω → ℝ := fun k t ω => paste A ω (Y k t ω) (Y' k t ω)
  let Z₀ : Fin m → ℝ → Ω → Fin d → ℝ := fun k s ω j => paste A ω (Z k s ω j) (Z' k s ω j)
  let U₀ : Fin m → ℝ → Ω → E → ℝ := fun k s ω e => paste A ω (U k s ω e) (U' k s ω e)
  have ht : ∀ s ω, tupleAt ν X₀ Y₀ Z₀ U₀ s ω
        = open Classical in if ω ∈ A then tupleAt ν X Y Z U s ω else tupleAt ν X' Y' Z' U' s ω := by
    intro s ω
    by_cases hω : ω ∈ A
    · simp only [tupleAt, X₀, Y₀, Z₀, U₀, paste_of_mem hω, if_pos hω]
    · simp only [tupleAt, X₀, Y₀, Z₀, U₀, paste_of_notMem hω, if_neg hω]
  refine Solves.of_linear (X := X₀) (Y := Y₀) (Z := Z₀) (U := U₀) ?_ (fun i => ?_) fun k => ?_
  · filter_upwards [h.jump_rep, h'.jump_rep] with s hs hs'
    filter_upwards [hs, hs'] with ω hω hω'
    by_cases hA' : ω ∈ A
    · simp only [ht, paste_of_mem hA', if_pos hA']
      exact hω
    · simp only [ht, paste_of_notMem hA', if_neg hA']
      exact hω'
  · have key := ((h.linearFSDEJ i).mulInitial hη (hb A)).linComb
      ((h'.linearFSDEJ i).mulInitial hη' (hb Aᶜ)) 1 1 hT
    simp only [one_mul] at key
    have e1 : driftProc P T M.coeffs X₀ Y₀ Z₀ U₀ i = fun ω s => paste A ω
        (driftProc P T M.coeffs X Y Z U i ω s) (driftProc P T M.coeffs X' Y' Z' U' i ω s) := by
      funext ω s
      by_cases hω : ω ∈ A
      · simp only [driftProc, ht, paste_of_mem hω, if_pos hω]; rfl
      · simp only [driftProc, ht, paste_of_notMem hω, if_neg hω]; rfl
    have e2 : diffusionProc P T M.coeffs X₀ Y₀ Z₀ U₀ i = fun s ω j => paste A ω
        (diffusionProc P T M.coeffs X Y Z U i s ω j)
        (diffusionProc P T M.coeffs X' Y' Z' U' i s ω j) := by
      funext s ω j
      by_cases hω : ω ∈ A
      · simp only [diffusionProc, ht, paste_of_mem hω, if_pos hω]; rfl
      · simp only [diffusionProc, ht, paste_of_notMem hω, if_neg hω]; rfl
    have e3 : jumpProc T (fun i s ω e => paste A ω (γ i s ω e) (γ' i s ω e)) i
        = fun s ω e => paste A ω (jumpProc T γ i s ω e) (jumpProc T γ' i s ω e) := by
      funext s ω e
      by_cases hω : ω ∈ A
      · simp only [jumpProc, paste_of_mem hω]
      · simp only [jumpProc, paste_of_notMem hω]
    rw [e1, e2, e3]
    exact key
  · have key := ((h.linearBSDEJ k).mulInitial hT hη (hb A)).linComb
      ((h'.linearBSDEJ k).mulInitial hT hη' (hb Aᶜ)) 1 1
    simp only [one_mul] at key
    have e1 : terminalVal P T M.coeffs X₀ k = fun ω => paste A ω
        (terminalVal P T M.coeffs X k ω) (terminalVal P T M.coeffs X' k ω) := by
      funext ω
      by_cases hω : ω ∈ A
      · simp only [terminalVal, X₀, paste_of_mem hω]; rfl
      · simp only [terminalVal, X₀, paste_of_notMem hω]; rfl
    have e2 : driverProc P T M.coeffs X₀ Y₀ Z₀ U₀ k = fun ω s => paste A ω
        (driverProc P T M.coeffs X Y Z U k ω s) (driverProc P T M.coeffs X' Y' Z' U' k ω s) := by
      funext ω s
      by_cases hω : ω ∈ A
      · simp only [driverProc, ht, paste_of_mem hω, if_pos hω]; rfl
      · simp only [driverProc, ht, paste_of_notMem hω, if_neg hω]; rfl
    rw [e1, e2]
    exact key

end Piecewise

/-- `(X, Y, Z, U)` solves on `[0, T]` the system of the matching data from `ξ`, over the filtration
of the driver enlarged by `𝒢₀`. -/
abbrev SolvesEnl (M : MatchingData ν n m d) (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν)
    (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (ξ : Fin n → Ω → ℝ)
    (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ) (Z : Fin m → ℝ → Ω → Fin d → ℝ)
    (U : Fin m → ℝ → Ω → E → ℝ) (γ : Fin n → ℝ → Ω → E → ℝ) : Prop :=
  Solves D (enlJoint 𝒢₀ D h𝒢₀) (isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
    (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) T M.coeffs ξ X Y Z U γ

namespace Admissible

variable {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}

/-- **Existence for matching noise feedback** from a square-integrable initial datum known at
time `0`. -/
theorem exists_solves (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    (hξ : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ) (hξ2 : MemLp ξ 2 P) :
    ∃ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ) (Z : Fin m → ℝ → Ω → Fin d → ℝ)
      (U : Fin m → ℝ → Ω → E → ℝ) (γ : Fin n → ℝ → Ω → E → ℝ),
      M.SolvesEnl D h𝒢₀ hind₀ T (fun i ω => ξ ω i) X Y Z U γ := by
  obtain ⟨X, Y, Z, U, γ, hs, -⟩ := exists_paperSolutionEnl_unique_of_assumptions D h𝒢₀ hind₀
    h.n_pos h.m_pos h.d_pos hT h.jointBorel ⟨hξ, hξ2, h.originValues⟩ h.assumption23 h.rank
    h.assumption25
  obtain ⟨X', Y', -, -, hs'⟩ := hs.toWeak.exists_solves hT
  exact ⟨X', Y', Z, U, γ, hs'⟩

/-- The constant of the stability estimate on the horizon `T`. -/
noncomputable def stabConst (M : MatchingData ν n m d) (T L α β₁ β₂ : ℝ) : ℝ :=
  aprioriConst T (10 * (2 * lipConst M L) ^ 2) (4 * (2 * lipConst M L) ^ 2) ‖GX M.G‖
    (sMin M.G ^ 2)⁻¹ α β₁ β₂ 1

variable {ξ₁ ξ₂ : Fin n → Ω → ℝ} {X₁ X₂ : Fin n → ℝ → Ω → ℝ} {Y₁ Y₂ : Fin m → ℝ → Ω → ℝ}
  {Z₁ Z₂ : Fin m → ℝ → Ω → Fin d → ℝ} {U₁ U₂ : Fin m → ℝ → Ω → E → ℝ}
  {γ₁ γ₂ : Fin n → ℝ → Ω → E → ℝ}

/-- **Stability**: `𝔼|δX_t|² + 𝔼|δY_t|² ≤ C 𝔼|δξ|²` for two solutions. -/
theorem lintegral_sub_sq_le (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (h₁ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₁ X₁ Y₁ Z₁ U₁ γ₁)
    (h₂ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₂ X₂ Y₂ Z₂ U₂ γ₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∫⁻ ω, ‖stateVec X₁ t ω - stateVec X₂ t ω‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ‖stateVec Y₁ t ω - stateVec Y₂ t ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (stabConst M T L α β₁ β₂)
        * ∫⁻ ω, ‖(WithLp.toLp 2 fun i => ξ₁ i ω - ξ₂ i ω : EuclideanSpace ℝ (Fin n))‖ₑ ^ 2 ∂P := by
  have h23 := h.assumption23 (ℱ := enlJoint 𝒢₀ D h𝒢₀) (P := P)
  have h25 := h.assumption25 (ℱ := enlJoint 𝒢₀ D h𝒢₀) (P := P)
  have key := SolvesForced.supSize_sub_le h₁ h₂ (crossWitnessEnl D h𝒢₀ hind₀)
    (hF0_enlJoint D h𝒢₀) (fun _ hs h0 => measurableSet_enlJoint_of_null D h𝒢₀ hs h0) hT
    one_pos le_rfl le_rfl h23.interior.diagonalLipschitz_two_mul
    (lipTerminal_iff_terminalLipschitz.mp h23.terminal).two_mul
    (inv_nonneg.mpr (sq_nonneg (sMin M.G))) (gCoerciveForward_of_rank h.rank)
    (gCoerciveBackward_of_rank h.rank) h.constants h25.diagonalMonotone h25.terminalMonotone
  have hesq : ∀ {k : ℕ} (V W : Fin k → ℝ → Ω → ℝ),
      ∫⁻ ω, ‖stateVec V t ω - stateVec W t ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, esq fun i => V i t ω - W i t ω) ∂P := by
    intro k V W
    refine lintegral_mono fun ω => le_trans (le_of_eq ?_)
      (le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) => esq fun i => V i t ω - W i t ω) t ht)
    rw [stateVec, stateVec, ← WithLp.toLp_sub, enorm_toLp_sq]
    simp [esq]
  refine (add_le_add (hesq X₁ X₂) (hesq Y₁ Y₂)).trans ?_
  refine le_trans ?_ (key.trans (le_of_eq ?_))
  · rw [supSize, add_assoc (_ + _)]
    exact le_self_add
  · unfold stabConst
    congr 1
    simp only [dataSize, Pi.zero_apply, sub_self]
    have e0 : ∀ k : ℕ, esq (fun _ : Fin k => (0 : ℝ)) = 0 := fun k => by simp [esq]
    have e1 : Brownian.Ito.energy P T (fun _ _ => (0 : ℝ)) = 0 := by
      simp [Brownian.Ito.energy]
    have e2 : Poisson.Compensated.markedEnergy P ν T (fun _ _ _ => (0 : ℝ)) = 0 := by
      simp [Poisson.Compensated.markedEnergy]
    simp only [e0, e1, e2, lintegral_zero, Finset.sum_const_zero, add_zero]
    refine lintegral_congr fun ω => ?_
    rw [enorm_toLp_sq]
    simp [esq]

/-- **Localised stability**: on an event `A` known at time `0`,
`𝔼[1_A (|δX_t|² + |δY_t|²)] ≤ C 𝔼[1_A |δξ|²]` for two solutions. -/
theorem setLIntegral_sub_sq_le (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (h₁ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₁ X₁ Y₁ Z₁ U₁ γ₁)
    (h₂ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₂ X₂ Y₂ Z₂ U₂ γ₂)
    {A : Set Ω} (hA : MeasurableSet[enlJoint 𝒢₀ D h𝒢₀ 0] A) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∫⁻ ω in A, ‖stateVec X₁ t ω - stateVec X₂ t ω‖ₑ ^ 2 ∂P
        + ∫⁻ ω in A, ‖stateVec Y₁ t ω - stateVec Y₂ t ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (stabConst M T L α β₁ β₂)
        * ∫⁻ ω in A,
          ‖(WithLp.toLp 2 fun i => ξ₁ i ω - ξ₂ i ω : EuclideanSpace ℝ (Fin n))‖ₑ ^ 2 ∂P := by
  have hA' : ∀ t, MeasurableSet[enlJoint 𝒢₀ D h𝒢₀ t] A := fun t => by
    rcases le_total 0 t with ht0 | ht0
    · exact (enlJoint 𝒢₀ D h𝒢₀).mono ht0 _ hA
    · rw [enlJoint_of_nonpos h𝒢₀ hind₀ ht0]
      rwa [enlJoint_of_nonpos h𝒢₀ hind₀ le_rfl] at hA
  have hAm : MeasurableSet A := (enlJoint 𝒢₀ D h𝒢₀).le 0 _ hA
  have key := h.lintegral_sub_sq_le (hind₀ := hind₀) hT (solves_piecewise h₁ h₂ hT.le hA') h₂ ht
  have hs : ∀ {k : ℕ} (V W : Fin k → ℝ → Ω → ℝ),
      ∫⁻ ω in A, ‖stateVec V t ω - stateVec W t ω‖ₑ ^ 2 ∂P
        = ∫⁻ ω, ‖stateVec (fun i t ω => paste A ω (V i t ω) (W i t ω)) t ω
          - stateVec W t ω‖ₑ ^ 2 ∂P := by
    intro k V W
    rw [← lintegral_indicator hAm]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, stateVec, paste_of_mem hω]
    · simp only [Set.indicator_of_notMem hω, stateVec, paste_of_notMem hω, sub_self]
      simp
  rw [hs, hs]
  refine key.trans (le_of_eq ?_)
  congr 1
  rw [← lintegral_indicator hAm]
  refine lintegral_congr fun ω => ?_
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω, paste_of_mem hω]
  · simp only [Set.indicator_of_notMem hω, paste_of_notMem hω, sub_self]
    rw [enorm_toLp_sq]
    simp

end Admissible

end MatchingData

end APosteriori
