/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecEnlTheorems
import APosteriori.FreezingDefect

/-!
# The grid sampling of the solution as a bare candidate

Let `Θ = (X, Y, Z, U)` be a solution of (1.1) in the class `𝒮` over the enlarged filtration
`ℱ = enlJoint 𝒢₀ D h𝒢₀`, and let `N` steps of size `τ = T / N > 0` carry the grid drivers
`levyL2GridDriversEnl`. The grid sampling of Definition 5.2,

`X̌ᵢ = X_{tᵢ}`, `Y̌ᵢ = Y_{tᵢ}`, `Žᵢ = τ⁻¹ 𝔼[∫_{tᵢ}^{tᵢ₊₁} Z_s ds | ℱ_{tᵢ}]`,
`Ǔᵢ = τ⁻¹ 𝔼[∫_{tᵢ}^{tᵢ₊₁} U_s ds | ℱ_{tᵢ}]`, `M̌ = 0`,

is an element of `𝒮_π`: the states are square integrable and adapted to the nodes, the integrand
of the backward coordinate `c` at the step `i` is the pair `(Ž_{c·,i}, Ǔ_{c,i})` of the row `c` of
`Žᵢ` and the coordinate `c` of `Ǔᵢ`, square integrable and `ℱ_{tᵢ}`-measurable, and the zero
martingale is admissible. Its node state is the sampled tuple `Θ̌ᵢ = (X_{tᵢ}, Y_{tᵢ}, Žᵢ, Ǔᵢ)`, so
its follower carries the coefficient values `ψ(tᵢ, Θ̌ᵢ, Law Θ̌ᵢ)` along its own laws.

## Main definitions

* `sampledCand` — the grid sampling `Θ̌ = (X̌, Y̌, Ž, Ǔ, 0)` as a bare candidate.

## Main statements

* `nodeState_sampledCand` — the node state of `Θ̌` is the sampled tuple.
* `evalB_sampledCand`, `evalS_sampledCand`, `evalF_sampledCand`, `evalG_sampledCand` — the
  coefficients along `Θ̌` at its own laws.
-/

open MeasureTheory ProbabilityTheory WithLp MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
            APosteriori.CoupledFBSDEJ LevyStochCalc LevyStochCalc.Driver

namespace APosteriori
open MVFBSDEJ APosteriori

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} {D : LevyDriver.{u, v, w} P d ν}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T : ℝ} {N : ℕ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- The integrand `(Ž_{c·,i}, Ǔ_{c,i}) ∈ ℝᵈ ⊕₂ L²(ν)` of the backward coordinate `c` at the step
`i` of the grid sampling: the row `c` of `Žᵢ` and the coordinate `c` of `Ǔᵢ`. -/
noncomputable def sampledIntegrand (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (ν : Measure E)
    (T : ℝ) (N : ℕ) (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ) (c : Fin m)
    (i : ℕ) (ω : Ω) : WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν) :=
  integrandCoordEquiv ν (Fin m) (Fin d) (toLp 2 (zCell ℱ P T N Z i ω, uCell ℱ P ν T N U i ω)) c

omit [IsProbabilityMeasure P] in
/-- The pair `(Žᵢ, Ǔᵢ)` of a tuple in `ℍ²_weak` is square integrable, for `i < N`. -/
theorem memLp_zuCell {ℱ : Filtration ℝ mΩ} (h : PaperWeakTuple ℱ P ν T X Y Z U) (hT : 0 ≤ T)
    {i : ℕ} (hi : i < N) :
    MemLp (fun ω => (toLp 2 (zCell ℱ P T N Z i ω, uCell ℱ P ν T N U i ω) :
      WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν))) 2 P := by
  have hp : MemLp (fun ω => (zCell ℱ P T N Z i ω, uCell ℱ P ν T N U i ω)) 2 P :=
    MemLp.of_fst_snd ⟨memLp_zCell h hT hi, memLp_uCell h hT hi⟩
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp_memLp' hp

omit [IsProbabilityMeasure P] in
/-- The integrand of the grid sampling on the backward coordinate `c` is square integrable, for
`i < N`. -/
theorem memLp_sampledIntegrand {ℱ : Filtration ℝ mΩ} (h : PaperWeakTuple ℱ P ν T X Y Z U)
    (hT : 0 ≤ T) (c : Fin m) {i : ℕ} (hi : i < N) :
    MemLp (sampledIntegrand ℱ P ν T N Z U c i) 2 P :=
  ((PiLp.proj 2 (fun _ : Fin m => WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)) c).comp
    (integrandCoordEquiv ν (Fin m) (Fin d)).toContinuousLinearEquiv.toContinuousLinearMap
    ).comp_memLp' (memLp_zuCell h hT hi)

omit [IsProbabilityMeasure P] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The integrand of the grid sampling on the backward coordinate `c` is strongly
`ℱ_{tᵢ}`-measurable. -/
theorem stronglyMeasurable_sampledIntegrand {ℱ : Filtration ℝ mΩ} (c : Fin m) (i : ℕ) :
    StronglyMeasurable[ℱ (gridPt T N i)] (sampledIntegrand ℱ P ν T N Z U c i) := by
  have h : StronglyMeasurable[ℱ (gridPt T N i)] fun ω =>
      (toLp 2 (zCell ℱ P T N Z i ω, uCell ℱ P ν T N U i ω) :
        WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp_stronglyMeasurable
      (stronglyMeasurable_zCell.prodMk stronglyMeasurable_uCell)
  exact ((PiLp.proj 2 (fun _ : Fin m => WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)) c).comp
    (integrandCoordEquiv ν (Fin m) (Fin d)).toContinuousLinearEquiv.toContinuousLinearMap
    ).continuous.comp_stronglyMeasurable h

variable (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hτ : 0 < T / N)

include hτ in
/-- A positive step `T / N` has `T > 0`. -/
theorem pos_of_div_pos : 0 < T := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp at hτ
  · exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hN)).mp hτ

include hτ in
/-- The nodes `tᵢ`, `i ≤ N`, lie in the horizon. -/
theorem gridPt_mem_Icc_of_le {i : ℕ} (hi : i ≤ N) : gridPt T N i ∈ Set.Icc (0 : ℝ) T :=
  ⟨gridPt_nonneg (pos_of_div_pos hτ).le N i, gridPt_le (pos_of_div_pos hτ).le hi⟩

/-- **The grid sampling of a solution in `𝒮` as a bare candidate** over the grid drivers
`levyL2GridDriversEnl` with step `τ = T / N`: the states `X̌ᵢ = X_{tᵢ}`, `Y̌ᵢ = Y_{tᵢ}`, the
integrands `(Ž_{c·,i}, Ǔ_{c,i})` and the zero orthogonal martingale. -/
noncomputable def sampledCand : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m where
  X a i := X a (gridPt T N i)
  Y c i := Y c (gridPt T N i)
  Z c i := sampledIntegrand (enlJoint 𝒢₀ D h𝒢₀) P ν T N Z U c i
  M _ _ _ := 0
  memLp_X a i := memLp_X_of_solution h.toPaperWeakSolution (pos_of_div_pos hτ)
    (gridPt_mem_Icc_of_le hτ (Nat.le_of_lt_succ i.isLt)) a
  adapted_X a i := (h.X_adapted a _ (gridPt_mem_Icc_of_le hτ (Nat.le_of_lt_succ i.isLt))
    ).stronglyMeasurable
  memLp_Y c i := memLp_Y_of_solution h.toPaperWeakSolution (pos_of_div_pos hτ)
    (gridPt_mem_Icc_of_le hτ (Nat.le_of_lt_succ i.isLt)) c
  adapted_Y c i := (h.Y_adapted c _ (gridPt_mem_Icc_of_le hτ (Nat.le_of_lt_succ i.isLt))
    ).stronglyMeasurable
  memLp_Z c i := memLp_sampledIntegrand h.toPaperWeakTuple (pos_of_div_pos hτ).le c i.isLt
  adapted_Z c i := stronglyMeasurable_sampledIntegrand c i
  memLp_M _ _ := MemLp.zero
  adapted_M _ _ := stronglyMeasurable_const
  M_zero _ := Filter.EventuallyEq.rfl
  M_mart _ _ := by
    have h0 : (fun _ : Ω => (0 : ℝ) - 0) = 0 := by
      funext
      simp
    rw [h0, condExp_zero]
  M_orth _ _ _ := by simp

/-- **The node state of the grid sampling is the sampled tuple**
`Θ̌ᵢ = (X_{tᵢ}, Y_{tᵢ}, Žᵢ, Ǔᵢ)`. -/
theorem nodeState_sampledCand (i : Fin N) :
    (sampledCand h hτ).toTuple.nodeState i
      = sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U i := by
  funext ω
  have hzu : (sampledCand h hτ).toTuple.zuAt i ω
      = toLp 2 (zCell (enlJoint 𝒢₀ D h𝒢₀) P T N Z i ω, uCell (enlJoint 𝒢₀ D h𝒢₀) P ν T N U i ω) :=
    LinearIsometryEquiv.symm_apply_apply _ _
  simp only [HVecTuple.nodeState, hzu]
  rfl

/-- The drift along the grid sampling at its own laws: `b(tᵢ, Θ̌ᵢ, Law Θ̌ᵢ)_a`. -/
theorem evalB_sampledCand (i : Fin N) (a : Fin n) :
    (sampledCand h hτ).toTuple.evalB C T i a = fun ω =>
      C.b (gridPt T N i) (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U i ω)
        (lawP2 P (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U i)) a := by
  funext ω
  simp only [HVecTuple.evalB, nodeState_sampledCand]

/-- The forward integrand along the grid sampling at its own laws: the row `a` of
`σ(tᵢ, Θ̌ᵢ, Law Θ̌ᵢ)` and the coordinate `a` of `h(tᵢ, Θ̌ᵢ, Law Θ̌ᵢ)`. -/
theorem evalS_sampledCand (i : Fin N) (a : Fin n) :
    (sampledCand h hτ).toTuple.evalS C T i a = fun ω =>
      integrandCoordEquiv ν (Fin n) (Fin d)
        (toLp 2 (C.σ (gridPt T N i) (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U i ω)
            (lawP2 P (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U i)),
          C.h (gridPt T N i) (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U i ω)
            (lawP2 P (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U i)))) a := by
  funext ω
  simp only [HVecTuple.evalS, nodeState_sampledCand]

/-- The driver along the grid sampling at its own laws: `f(tᵢ, Θ̌ᵢ, Law Θ̌ᵢ)_c`. -/
theorem evalF_sampledCand (i : Fin N) (c : Fin m) :
    (sampledCand h hτ).toTuple.evalF C T i c = fun ω =>
      C.f (gridPt T N i) (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U i ω)
        (lawP2 P (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U i)) c := by
  funext ω
  simp only [HVecTuple.evalF, nodeState_sampledCand]

/-- The terminal value along the grid sampling: `g(X_T, Law X_T)_c`. -/
theorem evalG_sampledCand (c : Fin m) :
    (sampledCand h hτ).toTuple.evalG C c = terminalVal P T C X c := by
  have hN : N ≠ 0 := by
    rintro rfl
    simp at hτ
  have hx : (sampledCand h hτ).toTuple.xAt (Fin.last N) = stateVec X T := by
    funext ω
    change (toLp 2 fun a => X a (gridPt T N (Fin.last N : ℕ)) ω) = _
    rw [Fin.val_last, gridPt_self T hN]
    rfl
  funext ω
  simp only [HVecTuple.evalG, hx]
  rfl

end APosteriori
