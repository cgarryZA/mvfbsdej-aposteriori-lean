/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppCStatBenchmarks
import APosteriori.StatPlugInBenchmarks

/-!
# The statistics of the solver benchmarks, Appendix C of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.app_statbridge_benchmarks` — the linear, nonlinear-mean and scalar
  inventory benchmarks satisfy the hypotheses of Corollary C.2, with `K_b = |ā|`,
  `K_f = |c̄| ‖G‖`, `K_g = |Ḡ| ‖G‖` (linear), `0.2`, `0.2 + 2 |λ|`, `0.2` (nonlinear mean) and
  `|ā|`, `|ā| + |Q̄ − Q|`, `|Q̄_T − Q_T|` (inventory).
* `APosteriori.Acceptance.app_statbridge_benchmarks_hypotheses` — the mark measure `δ₀` on `ℝ`
  is finite and `ℝ` is countably generated.
-/

open MeasureTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness.System

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.CoupledFBSDEJ

universe v

/-- The hypotheses of Corollary C.2 at the solver benchmarks. -/
theorem app_statbridge_benchmarks : APosteriori.PaperSpec.app_statbridge_benchmarks.{v} := by
  refine ⟨fun ν _ _ n m d G abar cbar Gbar β₁ β₂ σ₀ h₀ =>
      ⟨_, _, _, _, _, _, fun T N => statFactor_bench T N, fun _ _ _ _ => ⟨rfl, rfl⟩⟩,
    fun ν _ _ lam => ⟨_, _, _, _, _, _, fun T N => statFactor_nonlinMean lam T N,
      fun _ _ _ _ => ⟨rfl, rfl⟩⟩,
    fun ν _ _ d κ abar R Q Qbar QT QbarT σ₀ h₀ =>
      ⟨_, _, _, _, _, _, fun T N => statFactor_inventory T N, fun _ _ _ _ => ⟨rfl, rfl⟩⟩⟩

/-- **The hypotheses of the benchmark statement hold** for the mark measure `δ₀` on `ℝ`. -/
theorem app_statbridge_benchmarks_hypotheses :
    IsFiniteMeasure (Measure.dirac (0 : ℝ)) ∧ SigmaFinite (Measure.dirac (0 : ℝ))
      ∧ MeasurableSpace.CountablyGenerated ℝ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end APosteriori.Acceptance
