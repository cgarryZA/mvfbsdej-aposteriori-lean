/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8SNL
import APosteriori.BenchmarkSNLPlugIn
import APosteriori.GaussianInitial

/-!
# The state-nonlinear benchmark of §6.2.5: proofs

## Main statements

* `APosteriori.Acceptance.sec8_snl_admiss` — the printed inequalities, (A4) with the printed
  constants, and (A1)–(A3), Convention 3.1 and (A6).
* `APosteriori.Acceptance.sec8_snl_admiss_hypotheses` — the hypotheses hold at `T = 1` with a
  standard Gaussian initial datum.
* `APosteriori.Acceptance.sec8_snl_plugin` — for law-independent coefficients `Eπ^plug = Eπ`.
* `APosteriori.Acceptance.sec8_snl_plugin_hypotheses` — the benchmark at the printed data is
  law-independent.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec APosteriori
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- §6.2.5: the printed inequalities, (A4) with `G = 1`, `α = 1`, `β₁ = 0`, `β₂ = 1`, and the
hypotheses (A1)–(A3), Convention 3.1 and (A6) for the state-nonlinear benchmark. -/
theorem sec8_snl_admiss : APosteriori.PaperSpec.sec8_snl_admiss.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ T σ₀ h₀ hT ξ₀ hξm hξ
  obtain ⟨hJ, h22, h23, h25, h31, -, hC1⟩ := snl_assumptions (ℱ := ℱ) (P := P) (ν := ν)
    (σ₀ := σ₀) (h₀ := h₀) hT hξm hξ
  exact ⟨snl_pairing_le, snl_terminal_ge, h25, hJ, h22, h23, rank_one_eq_min, h31, hC1⟩

/-- **The hypotheses of `sec8_snl_admiss` hold at the printed data**: at `T = 1`, with the
initial datum of law `𝒩(0, 1)` on `(ℝ, 𝒩(0, 1))` with the constant Borel filtration. -/
theorem sec8_snl_admiss_hypotheses :
    ∃ ξ₀ : ℝ → EuclideanSpace ℝ (Fin 1),
      HasLaw (fun x => ξ₀ x 0) (gaussianReal 0 1) (gaussianReal 0 1) ∧ (0 : ℝ) < 1
      ∧ StronglyMeasurable[Filtration.const ℝ (inferInstance : MeasurableSpace ℝ) le_rfl 0] ξ₀
      ∧ MemLp ξ₀ 2 (gaussianReal 0 1) := by
  obtain ⟨hlaw, hm, h2⟩ := benchAdmiss_gaussian_initial
  exact ⟨_, hlaw, one_pos, hm, h2⟩

/-- §6.2.5: for law-independent coefficients the plug-in estimators are the estimator. -/
theorem sec8_snl_plugin : APosteriori.PaperSpec.sec8_snl_plugin.{u, v, w} := by
  intro Ω _ μ _ E _ ν _ _ N n m d _ D Θ C T ξ₀ hC hg
  refine ⟨fun ϱ ρ => Θ.EpiPlug_eq_Epi_of_law_eq hC hg ξ₀ ϱ ρ, ?_⟩
  intro V W bt ft gt hbt hft hgt s sN
  exact Θ.EpiStat_eq_Epi_of_const (fun i θ μ' => (hbt _ θ (s i) μ').symm)
    (fun i θ μ' => (hft _ θ (s i) μ').symm) (fun x ρ => (hgt x sN ρ).symm) ξ₀

/-- **The hypotheses of `sec8_snl_plugin` hold at the printed data**: the state-nonlinear
benchmark with `σ₀ = h₀ = ½` on the single-mark space (`ν(E) = 1`) does not depend on its law
argument. -/
theorem sec8_snl_plugin_hypotheses :
    let C := snlCoeffs (Measure.dirac ()) (1 / 2) (1 / 2)
    (∀ t θ (μ' ϱ : P2 (TupleH (Measure.dirac ()) 1 1 1)), C.b t θ μ' = C.b t θ ϱ
      ∧ C.σ t θ μ' = C.σ t θ ϱ ∧ C.h t θ μ' = C.h t θ ϱ ∧ C.f t θ μ' = C.f t θ ϱ)
    ∧ (∀ x (ρ ρ' : P2 (EuclideanSpace ℝ (Fin 1))), C.g x ρ = C.g x ρ')
    ∧ (Measure.dirac ()).real Set.univ = 1 :=
  ⟨snlCoeffs_law_eq.1, snlCoeffs_law_eq.2, by simp⟩

end APosteriori.Acceptance
