/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppDFloors
import APosteriori.BenchmarkFloors

/-!
# Remark D.1 of the a-posteriori paper: proofs for the computed floors

## Main statements

* `APosteriori.Acceptance.rem_direct_benchmark_mono_floors` — `0.95, 1.95, 0.25` are
  two-decimal lower bounds of `λ_min = β + (1 − √2)/10` at `β = 1, 2, 0.3`.
-/

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori APosteriori.Spec MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

/-- Remark D.1, the computed floors are two-decimal lower bounds of `λ_min`. -/
theorem rem_direct_benchmark_mono_floors : APosteriori.PaperSpec.rem_direct_benchmark_mono_floors :=
    by
  obtain ⟨hl, hu⟩ := sqrt_two_bounds
  unfold APosteriori.PaperSpec.rem_direct_benchmark_mono_floors
  dsimp only
  rw [benchLambdaMin_scalar_beta, benchLambdaMin_scalar_beta, benchLambdaMin_scalar_beta]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end APosteriori.Acceptance
