/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.OneStep.L2IncrementKW
import APosteriori.PaperSpec.Sec4
import APosteriori.PaperSpec.Sec8NIG

/-!
# Direct jump scoring depends on the feature covariance

Statement and equation numbers refer to the a-posteriori paper at `3abc637a`. The first sentence of
the third paragraph of §7.1.6 concerns direct stochastic-integral terms for a fixed predictable
integrand: through the compensated-Poisson isometry they depend only on the driver's second
moments (`sec9_second_moments`). It does not assert equality of the law of a nonlinear rollout
after Gaussian completion. The second sentence, that the covariance-completed cutoff increments
and the exactly sampled NIG increments have the required second moments, is
`sec8_infmark_completion` for the first and
`sec9_nig_second_moments` for the second.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- §7.1.6: cross moments, energies of cumulative increments, and invariance between any
two admissible drivers on the same integrand space, step and node filtration. -/
def sec9_second_moments : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {N : ℕ} (D D' : HGridDrivers P N H), D'.τ = D.τ → D'.ℱ = D.ℱ →
    ∀ (U V : ∀ i : Fin N, lpMeas H ℝ (D.ℱ i.castSucc) 2 P)
      (U' : ∀ i : Fin N, lpMeas H ℝ (D'.ℱ i.castSucc) 2 P),
    (∀ i, (U' i : Lp H 2 P) = (U i : Lp H 2 P)) →
    (∀ i, inner ℝ ((D.step i).I (U i)) ((D.step i).I (V i)) =
      D.τ * inner ℝ (U i : Lp H 2 P) (V i : Lp H 2 P)) ∧
    ∀ s : Finset (Fin N),
      ‖∑ i ∈ s, (D.step i).I (U i)‖ ^ 2 = D.τ * ∑ i ∈ s, ‖(U i : Lp H 2 P)‖ ^ 2 ∧
      ‖∑ i ∈ s, (D'.step i).I (U' i)‖ ^ 2 = ‖∑ i ∈ s, (D.step i).I (U i)‖ ^ 2

/-- §7.1.6, the exactly sampled NIG increments have the required second moments. For
`α, δ, τ > 0` and `J` mark types, the sampler draws, independently for each type, `√V ξ` with
`V` of the inverse-Gaussian law `nigMixMeasure α (δ τ)` and `ξ ~ N(0, 1)` independent of `V`.
For all type profiles `c, c'`, the sampled increments `∑ⱼ cⱼ √Vⱼ ξⱼ` have mean zero and cross
moment `τ ∫ (c ⊗ e)(c' ⊗ e) d(count ⊗ ν_NIG)`, the second moment that the compensated-Poisson
isometry gives the compensated increments of the profiles `(j, e) ↦ cⱼ e` over a cell of length
`τ`. -/
def sec9_nig_second_moments : Prop :=
  ∀ α δ τ : ℝ, 0 < α → 0 < δ → 0 < τ → ∀ (J : ℕ) (c c' : Fin J → ℝ),
    let S := Measure.pi fun _ : Fin J => (nigMixMeasure α (δ * τ)).prod (gaussianReal 0 1)
    let inc := fun (a : Fin J → ℝ) (p : Fin J → ℝ × ℝ) => ∑ j, a j * (Real.sqrt (p j).1 * (p j).2)
    (∫ p, inc c p ∂S) = 0 ∧
    (∫ p, inc c p * inc c' p ∂S) =
      τ * ∫ q : Fin J × ℝ, (c q.1 * q.2) * (c' q.1 * q.2)
        ∂((Measure.count : Measure (Fin J)).prod (nigMeasure α δ))

end APosteriori.PaperSpec
