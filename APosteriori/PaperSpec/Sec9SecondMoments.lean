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

Statement and equation numbers refer to the a-posteriori paper at `8d96ee2b`. The first sentence of
the third paragraph of §7.1.6 concerns direct stochastic-integral terms for a fixed predictable
integrand: through the compensated-Poisson isometry they depend only on the driver's second
moments (`sec9_second_moments`). It does not assert equality of the law of a nonlinear rollout
after Gaussian completion. The second sentence, that the covariance-completed cutoff increments
and the exactly sampled NIG increments have the required second moments, is
`sec8_infmark_completion` for the first and `sec9_nig_second_moments` for the second; with only the
independences §6.1.5 prints, the first is `sec9_infmark_second_moments_printed`, which fails.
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

/-- §7.1.6, the exactly sampled NIG increments have the required second moments ("Both the
covariance-completed cutoff increments and the exactly sampled NIG increments have the required
second moments", the second moments of the compensated-Poisson `L²(ν)` isometry; the sampler of
§6.1.6: "The disjoint types therefore have independent, exactly sampled `NIG(α, 0, 0, δτ)` cell
increments. We use the normal variance mixture `√V ξ`, with `V` inverse-Gaussian and `ξ` standard
normal, independent within each pair and across types"). For `α, δ, τ > 0` and `J` mark types,
let the draw `Q = (Vⱼ, ξⱼ)ⱼ` of a cell of length `τ` have the law of independent pairs, `Vⱼ` of
the inverse-Gaussian law `nigMixMeasure α (δ τ)` and `ξⱼ ~ N(0, 1)`, and be independent of the
node σ-algebra `m` jointly with the Brownian increment `W` of the cell, a square-integrable
measurable function. The sampled increment of the integrand `(j, e) ↦ cⱼ e` of the feature span
is `I(c) = ∑ⱼ cⱼ √Vⱼ ξⱼ`. Then for all `m`-measurable coefficient vectors `c`, `c'` whose
integrands are square integrable (`E ‖c e‖²_{L²(ν)} < ∞`, `ν = count ⊗ ν_NIG(α, δ)`):

`E[I(c) | m] = 0`,   `E[W I(c) | m] = 0`,   `E[I(c) I(c') | m] = τ ∫ (cⱼ e)(c'ⱼ e) dν`,

the conditional centring, the orthogonality to the Brownian increment and the compensated-Poisson
isometry of the compensated increments of these integrands over the cell. -/
def sec9_nig_second_moments : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (α δ τ : ℝ), 0 < α → 0 < δ → 0 < τ → ∀ (J : ℕ) (Q : Ω → Fin J → ℝ × ℝ) (W : Ω → ℝ),
    Measurable Q →
    P.map Q = Measure.pi (fun _ : Fin J => (nigMixMeasure α (δ * τ)).prod (gaussianReal 0 1)) →
    MemLp W 2 P → Measurable W →
    ∀ (m : MeasurableSpace Ω), m ≤ mΩ →
    Indep (MeasurableSpace.comap Q inferInstance) (m ⊔ MeasurableSpace.comap W inferInstance) P →
    ∀ (c c' : Fin J → Ω → ℝ), (∀ j, StronglyMeasurable[m] (c j)) →
    (∀ j, StronglyMeasurable[m] (c' j)) →
    Integrable (fun ω => ∫ q : Fin J × ℝ, (c q.1 ω * q.2) ^ 2
      ∂((Measure.count : Measure (Fin J)).prod (nigMeasure α δ))) P →
    Integrable (fun ω => ∫ q : Fin J × ℝ, (c' q.1 ω * q.2) ^ 2
      ∂((Measure.count : Measure (Fin J)).prod (nigMeasure α δ))) P →
      P[fun ω => ∑ j, c j ω * (Real.sqrt (Q ω j).1 * (Q ω j).2) | m] =ᵐ[P] 0
      ∧ P[fun ω => W ω * ∑ j, c j ω * (Real.sqrt (Q ω j).1 * (Q ω j).2) | m] =ᵐ[P] 0
      ∧ P[fun ω => (∑ j, c j ω * (Real.sqrt (Q ω j).1 * (Q ω j).2))
          * (∑ j, c' j ω * (Real.sqrt (Q ω j).1 * (Q ω j).2)) | m]
        =ᵐ[P] fun ω => τ * ∫ q : Fin J × ℝ, (c q.1 ω * q.2) * (c' q.1 ω * q.2)
          ∂((Measure.count : Measure (Fin J)).prod (nigMeasure α δ))

end APosteriori.PaperSpec
