/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.WellPosedness.Existence.GlobalEnl
import MVFBSDEJ.WellPosedness.System.PaperWeakS2
import APosteriori.Channels

/-!
# The continuous solution class of the a-posteriori paper

The a-posteriori paper measures errors against the solution `Θ = (X, Y, Z, U)` of the system
(1.1) of the well-posedness paper in the class

`𝒮 = S²(ℝⁿ) × S²(ℝᵐ) × H²_W × H²_N`, with `S²(ℝʲ)` the càdlàg adapted processes `V` with
`sup_{t ≤ T} 𝔼|V_t|² < ∞`,

under Assumptions 2.2–2.5, which are those of the well-posedness paper verbatim. `SolutionS`
states this class in the encoding of `PaperWeakSolution`: a solution in `ℍ²_weak` whose states
satisfy `sup_{t ≤ T} 𝔼|X_t|² < ∞` and `sup_{t ≤ T} 𝔼|Y_t|² < ∞`. The class lies between the
class `ℍ²` of `PaperSolution` (`𝔼 sup_{t ≤ T} |·|² < ∞`) and `ℍ²_weak`, and by Remark 3.2 of the
well-posedness paper the three solution notions coincide over the initially enlarged filtration
`enlJoint 𝒢₀ D h𝒢₀` for `T > 0`. So Theorems 3.3 and 3.5 of the well-posedness paper give the
standing existence and uniqueness of Section 6 of the a-posteriori paper in `𝒮`.

The notation for the solution classes is the same throughout. `𝒮` is the class above. `ℍ²` is the
class `𝒮` of §3 of the well-posedness paper, the tuples with `𝔼 sup_{t ≤ T} |X_t|² < ∞`,
`𝔼 sup_{t ≤ T} |Y_t|² < ∞` and integrands of finite energy (`PaperSolution`), and `ℍ²_weak` its
class `H²` of tuples with square-integrable paths (`PaperWeakSolution`). In the modules of the
well-posedness paper `S²(0, T)` is its space of processes with `𝔼 sup_{t ≤ T} |V_t|² < ∞`, and in
`𝒮` above it is that of the a-posteriori paper, with `sup_{t ≤ T} 𝔼|V_t|² < ∞`.

## Main definitions

* `SolutionS` — `(X, Y, Z, U)` is a solution of (1.1) in the class `𝒮`.
* `SolutionSEnl` — the same over `enlJoint 𝒢₀ D h𝒢₀`.

## Main statements

* `solutionS_of_paperSolution` — a solution in `ℍ²` lies in `𝒮`.
* `solutionS_of_paperWeakSolution_enl` — over `enlJoint 𝒢₀ D h𝒢₀`, a solution in `ℍ²_weak` lies
  in `𝒮`.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
        APosteriori.WellPosedness.Existence MVFBSDEJ.WellPosedness.Enlarged
            MVFBSDEJ.WellPosedness.Stability APosteriori.WellPosedness.Stability LevyStochCalc

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **A solution of (1.1) in the class `𝒮` of the a-posteriori paper**, with coefficients `C` and
initial datum `ξ₀`, over the filtration `ℱ` carrying the driver `D`, and with `γ` a
representative of the jump coefficient: a solution in `ℍ²_weak` whose states satisfy
`sup_{t ≤ T} 𝔼|X_t|² < ∞` and `sup_{t ≤ T} 𝔼|Y_t|² < ∞`. -/
structure SolutionS (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν)
    (ℱ : Filtration ℝ mΩ)
    (hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ)
    (hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ) (T : ℝ) (C : Coeffs ν n m d)
    (ξ₀ : Fin n → Ω → ℝ) (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
    (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ)
    (γ : Fin n → ℝ → Ω → E → ℝ) : Prop
    extends PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ where
  /-- `sup_{t ≤ T} 𝔼|X_t|² < ∞`. -/
  X_supE : ⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P < ⊤
  /-- `sup_{t ≤ T} 𝔼|Y_t|² < ∞`. -/
  Y_supE : ⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P < ⊤

/-- `(X, Y, Z, U)` is a solution of (1.1) in the class `𝒮` over the usual augmentation
`enlJoint 𝒢₀ D h𝒢₀` of the joint filtration of the driver enlarged at time `0` by a σ-algebra
`𝒢₀` independent of it. -/
abbrev SolutionSEnl (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (C : Coeffs ν n m d)
    (ξ₀ : Fin n → Ω → ℝ) (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
    (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ)
    (γ : Fin n → ℝ → Ω → E → ℝ) : Prop :=
  SolutionS D (enlJoint 𝒢₀ D h𝒢₀) (isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
    (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) T C ξ₀ X Y Z U γ

variable {T : ℝ} {C : Coeffs ν n m d} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {ξ₀ : Fin n → Ω → ℝ}

omit [MeasurableSpace E] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  [IsProbabilityMeasure P] in
/-- `sup_{t ≤ T} 𝔼|V_t|² ≤ 𝔼 sup_{t ≤ T} |V_t|²`. -/
theorem iSup_lintegral_stateVec_le {k : ℕ} (V : Fin k → ℝ → Ω → ℝ) :
    ⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec V t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, esq (fun i => V i t ω)) ∂P := by
  refine iSup₂_le fun t ht => lintegral_mono fun ω => ?_
  refine le_of_eq_of_le ?_ (le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) =>
    esq (fun i => V i t ω)) t ht)
  rw [enorm_stateVec_sq, esq]
  simp [enorm_eq_nnnorm]

/-- **A solution in `ℍ²` lies in `𝒮`**: `𝔼 sup_{t ≤ T} |·|² < ∞` gives `sup_{t ≤ T} 𝔼|·|² < ∞`. -/
theorem solutionS_of_paperSolution (h : PaperSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) :
    SolutionS D ℱ hℱW hℱN T C ξ₀ X Y Z U γ where
  toPaperWeakSolution := h.toWeak
  X_supE := (iSup_lintegral_stateVec_le X).trans_lt h.X_sup
  Y_supE := (iSup_lintegral_stateVec_le Y).trans_lt h.Y_sup

/-- **Remark 3.2 in the class `𝒮`**: over `enlJoint 𝒢₀ D h𝒢₀` and for `T > 0`, a solution of
(1.1) in `ℍ²_weak` lies in `𝒮`, and is a solution in the sense of the paper. -/
theorem solutionS_of_paperWeakSolution_enl {h𝒢₀ : 𝒢₀ ≤ mΩ}
    {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}
    (h : PaperWeakSolution D (enlJoint 𝒢₀ D h𝒢₀) (isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
      (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) T C ξ₀ X Y Z U γ) (hT : 0 < T) :
    SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ ∧ PaperSolutionEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ := by
  have hp : PaperSolutionEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ :=
    PaperWeakSolution.toPaperSolution h (crossWitnessEnl D h𝒢₀ hind₀) (hF0_enlJoint D h𝒢₀)
      (fun _ hs h0 => measurableSet_enlJoint_of_null D h𝒢₀ hs h0) hT
  exact ⟨solutionS_of_paperSolution hp, hp⟩

end APosteriori
