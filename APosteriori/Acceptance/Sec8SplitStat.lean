/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8SplitStat
import APosteriori.Acceptance.AppCStatPlugIn

/-!
# §6.2 of the a-posteriori paper: the plug-in at a frozen law and at its statistics, proofs

## Main statements

* `APosteriori.Acceptance.sec8_split_plugin_stat` — the plug-in at a law flow is the statistic
  plug-in at the statistics of the flow.
* `APosteriori.Acceptance.sec8_split_plugin_stat_hypotheses` — the linear benchmark of §6.1.1
  reads the law through the state mean and the barycentre, with `σ`, `h` free of the law.
-/

open MeasureTheory ProbabilityTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness.System

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.CoupledFBSDEJ

universe u v w

/-- §6.2, the plug-in at a law flow is the statistic plug-in at its statistics. -/
theorem sec8_split_plugin_stat : APosteriori.PaperSpec.sec8_split_plugin_stat.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ T C N _ hτ q qN S SN bt ft gt hb hf hg hσ hh Θ
    ξ₀ ϱ ρ
  exact Θ.EpiPlug_eq_EpiStat hb hf hg hσ hh _ ϱ ρ

/-- **The hypotheses of the statement hold for the linear benchmark of §6.1.1**: on the instance
of `cor_statbridge_hypotheses`, on every grid, the drift and driver factor through the state mean,
the terminal function through the barycentre, and `σ`, `h` do not depend on the law. -/
theorem sec8_split_plugin_stat_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P 1
        (Measure.dirac (0 : ℝ)))
      (_ : 𝒢₀ ≤ ‹_›) (_ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1)
      (bt : ℝ → TupleH (Measure.dirac (0 : ℝ)) 1 1 1 → EuclideanSpace ℝ (Fin 1)
        → EuclideanSpace ℝ (Fin 1))
      (ft : ℝ → TupleH (Measure.dirac (0 : ℝ)) 1 1 1 → EuclideanSpace ℝ (Fin 1)
        → EuclideanSpace ℝ (Fin 1))
      (gt : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      ∀ (T : ℝ) (N : ℕ),
        (∀ (i : Fin N) θ μ, C.b (gridPt T N i) θ μ = bt (gridPt T N i) θ (tupleMean μ).1)
        ∧ (∀ (i : Fin N) θ μ, C.f (gridPt T N i) θ μ = ft (gridPt T N i) θ (tupleMean μ).1)
        ∧ (∀ x ρ, C.g x ρ = gt x (barycentre ρ))
        ∧ (∀ (i : Fin N) θ μ μ', C.σ (gridPt T N i) θ μ = C.σ (gridPt T N i) θ μ')
        ∧ ∀ (i : Fin N) θ μ μ', C.h (gridPt T N i) θ μ = C.h (gridPt T N i) θ μ' := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, C, -, hC, -, -, -, -, -⟩ := cor_statbridge_hypotheses
  subst hC
  exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀,
    benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1
      (EuclideanSpace.single (0, 0) (1 / 2))
      (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2))),
    _, _, _, fun T N =>
    ⟨(statFactor_bench T N).b_eq, (statFactor_bench T N).f_eq, (statFactor_bench T N).g_eq,
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩

end APosteriori.Acceptance
