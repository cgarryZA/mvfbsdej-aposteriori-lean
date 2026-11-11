/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.OneStep.L2IncrementKW
import APosteriori.PaperSpec.Sec4

/-!
# §6.1.6 of the a-posteriori paper: the second moments of the jump increments

Section and equation numbers refer to the a-posteriori paper at `aef0a71f`. "Together with the
explicitly simulated marks `e > η`, the completed increments preserve the conditional second
moments of every integrand in `V_J` with respect to the full Lévy measure" concerns the direct
stochastic-integral terms of a fixed node-adapted integrand: through the compensated-Poisson
isometry they depend only on the driver's second moments, so two admissible drivers on the same
integrand space, step and node filtration give them the same cross moments and energies
(`sec9_second_moments`). The cumulative second moments of the drive completed by the Gaussian
increments of §6.1.6 are `sec8_infmark_completion_cumulative`. The sentence does not assert
equality of the law of a nonlinear rollout after the completion.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- §6.1.6, the completed increments preserve the second moments ("the completed increments
preserve the conditional second moments of every integrand in `V_J`"): over any admissible driver
the increments of node-adapted integrands have the cross moments `τ ⟨U, V⟩` and the cumulative
increments the energies `τ ∑ ‖Uᵢ‖²`, and two admissible drivers on the same integrand space, step
and node filtration give a node-adapted integrand cumulative increments of the same energy. -/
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

end APosteriori.PaperSpec
