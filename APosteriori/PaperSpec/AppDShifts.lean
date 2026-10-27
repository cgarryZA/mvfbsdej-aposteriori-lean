/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Appendix D.1 of the a-posteriori paper: the energy of constant shifts

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`. The computation for
Remark 6.1 perturbs the integrands of the scalar benchmark by `Vᵢ = Ẑᵢ − Zᵢ` and
`Hᵢ = Ûᵢ − Uᵢ` and sets `A = ∑_{i<N} τ E[|Vᵢ|² + ‖Hᵢ‖²_{L²(ν)}]`, `τ = T / N`.

## Main definitions

* `APosteriori.PaperSpec.app_exact_eff_shifts` — the energy `A` of a constant Brownian shift and
  of a constant-in-mark jump shift.
-/

open MeasureTheory

namespace APosteriori.PaperSpec

universe u v

/-- Appendix D.1, the constant shifts ("In particular, for a real constant `ε`, the deterministic
Brownian shift `Vᵢ = ε` with `Hᵢ = 0` gives `A = ε²T`; for `ν(E) < ∞`, the constant-in-mark jump
shift `Hᵢ(e) = ε` with `Vᵢ = 0` gives `A = ε²ν(E)T`"): for `N ≥ 1`, `τ = T / N` and every real
`ε`, the energy `A = ∑_{i<N} τ E[|Vᵢ|² + ∫ |Hᵢ(e)|² ν(de)]` over a probability space is `ε²T` for
the Brownian shift `Vᵢ = ε`, `Hᵢ = 0`, and, for a finite mark measure `ν`, `ε²ν(E)T` for the jump
shift `Vᵢ = 0`, `Hᵢ(e) = ε`. -/
def app_exact_eff_shifts : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Type v} [MeasurableSpace E] (ν : Measure E) (T ε : ℝ) (N : ℕ), 0 < N →
    (∑ _i : Fin N, T / N * ∫ _ω, (|ε| ^ 2 + ∫ _e, |(0 : ℝ)| ^ 2 ∂ν) ∂P) = ε ^ 2 * T ∧
      (IsFiniteMeasure ν →
        ∑ _i : Fin N, T / N * ∫ _ω, (|(0 : ℝ)| ^ 2 + ∫ _e, |ε| ^ 2 ∂ν) ∂P
          = ε ^ 2 * (ν Set.univ).toReal * T)

end APosteriori.PaperSpec
