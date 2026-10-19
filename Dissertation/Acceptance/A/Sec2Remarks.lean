/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.A.Sec2Remarks
import Dissertation.Acceptance.A.Sec3
import Dissertation.Aposteriori.BenchmarkContRate
import Dissertation.Aposteriori.HVecLinearBaseUnique
import Dissertation.Aposteriori.HVecDefect
import Dissertation.WellPosedness.Spec.Examples
import Dissertation.WellPosedness.Spec.NotAssumption25
import Mathlib
import Mathlib.Analysis.Convex.Jensen
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.CompleteLattice.Finset
import LevyStochCalc.Driver.GaussianInitial
import LevyStochCalc.Driver.JointFiltration
import LevyStochCalc.Driver.TrivialAtNegative
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import LevyStochCalc.Ito.PicardWellPosed
import LevyStochCalc.Probability.ProgressiveCadlag
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import Dissertation.Acceptance.A.Witness
import Dissertation.WellPosedness.Spec.Bridge25
import Dissertation.WellPosedness.Remarks.JumpDichotomy
import Dissertation.WellPosedness.Remarks.Pointwise
import Dissertation.WellPosedness.Remarks.Margin
import Dissertation.WellPosedness.Enlarged.Filtration
import Dissertation.WellPosedness.System.DiagonalInputs
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Distributions.Gaussian.Real
import Dissertation.Law.LawP2
import Dissertation.WellPosedness.System.Tuple

/-!
# Section 2 of the well-posedness paper: proof of the `β₁` dichotomy of Remark 2.10

## Main statements

* `Dissertation.Acceptance.A.rem_beta1_dich` — Remark 2.10, the `β₁` dichotomy.
* `Dissertation.Acceptance.A.pointwise_spec_iff` — the printed pointwise form of (2.7) is
  `PointwiseGMonotone`.
* `Dissertation.Acceptance.A.rem_affine_hypotheses` — the hypotheses of Remarks 2.8, 2.10 and 2.11
  hold for Example 5.1(i) over a Lévy driver with `ν = δ₀`.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped Matrix

namespace Dissertation.Acceptance.A

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Existence
  Dissertation.WellPosedness.Enlarged Dissertation.WellPosedness.Spec Dissertation.Law

universe u v w

/-- Remark 2.10, the `β₁` dichotomy. -/
theorem rem_beta1_dich : PaperSpec.A.rem_beta1_dich.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ _ hn hm T hT hν G hG α β₁ β₂ C h
  refine ⟨?_, fun hadd => jump_dichotomy hT hν hG hn hm hadd h.diagonalMonotone h.constants,
    fun hlt => ⟨h.constants.rank_lt hlt,
      not_additive_of_lt hT hν hG hm hlt h.diagonalMonotone h.constants⟩⟩
  filter_upwards [h.interior] with t ht p hp p' hp' heq
  obtain ⟨-, hle⟩ := ht p hp p' hp'
  have e1 : ∀ ω, pairing27 G C t (p.1 ω) (p'.1 ω) p.2 p'.2
      = ∫ e, inner ℝ (C.h t (p.1 ω) p.2 e - C.h t (p'.1 ω) p'.2 e)
          (GX Gᵀ ((p.1 ω).2.2.2 e - (p'.1 ω).2.2.2 e)) ∂ν := fun ω => by
    obtain ⟨h1, h2, h3⟩ := heq ω
    simp only [pairing27, h1, h2, h3, sub_self, map_zero, inner_zero_right, zero_add]
  have e2 : ∀ ω, ‖GX Gᵀ ((p.1 ω).2.1 - (p'.1 ω).2.1)‖ ^ 2
      + ‖GZ Gᵀ ((p.1 ω).2.2.1 - (p'.1 ω).2.2.1)‖ ^ 2
      + ‖GU Gᵀ ν ((p.1 ω).2.2.2 - (p'.1 ω).2.2.2)‖ ^ 2
      = ‖GU Gᵀ ν ((p.1 ω).2.2.2 - (p'.1 ω).2.2.2)‖ ^ 2 := fun ω => by
    obtain ⟨-, h2, h3⟩ := heq ω
    simp [h2, h3]
  have e3 : ∀ ω, ‖GX G ((p.1 ω).1 - (p'.1 ω).1)‖ ^ 2 = 0 := fun ω => by
    obtain ⟨h1, -, -⟩ := heq ω
    simp [h1]
  rw [integral_congr_ae (ae_of_all _ e1), integral_congr_ae (ae_of_all _ e2),
    integral_congr_ae (ae_of_all _ e3), integral_zero, mul_zero, sub_zero] at hle
  exact hle

/-- The printed pointwise form of (2.7) is `PointwiseGMonotone`. -/
theorem pointwise_spec_iff {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {T β₁ β₂ : ℝ}
    {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d} :
    (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ (θ θ' : TupleH ν n m d)
      (μ μ' : P2 (TupleH ν n m d)),
      pairing27 G C t θ θ' μ μ'
        ≤ -β₁ * (‖GX Gᵀ (θ.2.1 - θ'.2.1)‖ ^ 2 + ‖GZ Gᵀ (θ.2.2.1 - θ'.2.2.1)‖ ^ 2
            + ‖GU Gᵀ ν (θ.2.2.2 - θ'.2.2.2)‖ ^ 2)
          - β₂ * ‖GX G (θ.1 - θ'.1)‖ ^ 2)
      ↔ PointwiseGMonotone T G β₁ β₂ C := by
  have e : ∀ (t : ℝ) (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)),
      WellPosedness.dissipation (GX G) (GZ G) (GU G ν) β₁ β₂ (diagDiff C t θ θ' μ μ')
        = -β₁ * (‖GX Gᵀ (θ.2.1 - θ'.2.1)‖ ^ 2 + ‖GZ Gᵀ (θ.2.2.1 - θ'.2.2.1)‖ ^ 2
            + ‖GU Gᵀ ν (θ.2.2.2 - θ'.2.2.2)‖ ^ 2)
          - β₂ * ‖GX G (θ.1 - θ'.1)‖ ^ 2 := fun t θ θ' μ μ' => by
    simp only [WellPosedness.dissipation, diagDiff, adjoint_GX, adjoint_GZ, adjoint_GU]
  unfold PointwiseGMonotone
  simp only [← pairing27_eq, e]

/-! ### The hypotheses at Example 5.1(i) -/

/-- **The hypotheses of Remarks 2.8, 2.10 and 2.11 hold at Example 5.1(i).** Over a probability
space carrying a Lévy driver with `d = 1` and `ν = δ₀ ≠ 0` on `ℝ`, with `𝒢₀ = ⊥` independent of the
driver and `T = 1`, the coefficients of Example 5.1(i) with `β₁ = β₂ = 1`, `σ_c = 0`, `h_c = 0`
satisfy (2.3), Assumption 2.3 with `L = 1`, the pointwise form of (2.7) and Assumption 2.5 with
`G = 1` (of full rank), `α = 1`; and `0 < 1/2 < min{1, 1}`. -/
theorem rem_affine_hypotheses :
    Measure.dirac (0 : ℝ) ≠ 0
    ∧ (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyStochCalc.Driver.LevyDriver P 1 (Measure.dirac (0 : ℝ))),
      Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P
      ∧ JointBorel 1 (affineCoeffs (ν := Measure.dirac (0 : ℝ)) 1 1
          (0 : EuclideanSpace ℝ (Fin 1 × Fin 1)) 0)
      ∧ Assumption23 (enlJoint ⊥ D bot_le) P 1 (max (max 1 1) 1)
          (affineCoeffs (ν := Measure.dirac (0 : ℝ)) 1 1 (0 : EuclideanSpace ℝ (Fin 1 × Fin 1)) 0)
      ∧ (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        ∀ (θ θ' : TupleH (Measure.dirac (0 : ℝ)) 1 1 1)
          (μ μ' : P2 (TupleH (Measure.dirac (0 : ℝ)) 1 1 1)),
        pairing27 (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (affineCoeffs 1 1 (0 : EuclideanSpace ℝ (Fin 1 × Fin 1)) 0) t θ θ' μ μ'
          ≤ -1 * (‖GX (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ (θ.2.1 - θ'.2.1)‖ ^ 2
              + ‖GZ (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ (θ.2.2.1 - θ'.2.2.1)‖ ^ 2
              + ‖GU (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ (Measure.dirac (0 : ℝ))
                (θ.2.2.2 - θ'.2.2.2)‖ ^ 2)
            - 1 * ‖GX (1 : Matrix (Fin 1) (Fin 1) ℝ) (θ.1 - θ'.1)‖ ^ 2)
      ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint ⊥ D bot_le) P 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1
          (affineCoeffs (ν := Measure.dirac (0 : ℝ)) 1 1 (0 : EuclideanSpace ℝ (Fin 1 × Fin 1)) 0))
    ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < min 1 1 := by
  refine ⟨Measure.dirac_ne_zero, ?_, by norm_num, by norm_num⟩
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyStochCalc.Driver.LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  obtain ⟨hJ, -, h23, hG, h25⟩ := affine_assumptions (ℱ := enlJoint ⊥ D bot_le) (P := P)
    (T := 1) (σc := (0 : EuclideanSpace ℝ (Fin 1 × Fin 1)))
    (hc := (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac (0 : ℝ)))) one_pos one_pos
    (0 : EuclideanSpace ℝ (Fin 1))
  exact ⟨Ω, inferInstance, P, inferInstance, D, indep_bot_left _, hJ, h23,
    pointwise_spec_iff.mpr pointwiseGMonotone_affine, hG, h25⟩

end Dissertation.Acceptance.A
