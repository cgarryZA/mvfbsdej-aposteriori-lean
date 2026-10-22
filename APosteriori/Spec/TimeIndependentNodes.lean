/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.Convention31
import APosteriori.TimeModulusExamples

/-!
# Time-independent coefficients: the interior conditions at every time

Let the coefficients not depend on time on `[0, T]`, `T > 0`, and let `ℱ` be a filtration. Over
the constant filtration equal to `ℱ_T` at every time, the inputs of `𝒟_s` are the
`ℱ_T`-measurable square-integrable tuples with their laws, for every `s`. If Assumption 2.3
(resp. 2.5) holds over that filtration, its interior condition holds at some `s ∈ [0, T]`, and
since every input of `𝒟_t` over `ℱ`, `t ∈ [0, T]`, is `ℱ_T`-measurable and the coefficients at
`s` are those at `t`, the interior condition holds over `ℱ` at every `t ∈ [0, T]`, the endpoint
`T` included. The terminal conditions see only `ℱ_T`, so the assumptions hold over `ℱ`.

## Main statements

* `exists_mem_Icc_of_ae` — a property of almost every time of `[0, T]`, `T > 0`, holds at some
  time of `[0, T]`.
* `lipInteriorAt_of_timeIndependent`, `mono27At_of_timeIndependent` — the interior conditions of
  Assumptions 2.3 and 2.5 at every `t ∈ [0, T]`.
* `Assumption23.of_const_of_timeIndependent`, `Assumption25.of_const_of_timeIndependent` —
  Assumptions 2.3 and 2.5 over `ℱ`.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
  {T L α β₁ β₂ t : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}

/-- A property of almost every time of `[0, T]`, `T > 0`, holds at some time of `[0, T]`. -/
theorem exists_mem_Icc_of_ae (hT : 0 < T) {p : ℝ → Prop}
    (h : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), p s) :
    ∃ s ∈ Set.Icc (0 : ℝ) T, p s := by
  have : (ae (volume.restrict (Set.Icc (0 : ℝ) T))).NeBot :=
    ae_restrict_neBot.2 (by simp [Real.volume_Icc, hT])
  obtain ⟨s, hp, hs⟩ := (h.and (ae_restrict_mem measurableSet_Icc)).exists
  exact ⟨s, hs, hp⟩

/-- An input of `𝒟_t` over `ℱ`, `t ≤ T`, is an input of `𝒟_s` over the constant filtration
`ℱ_T`, for every `s`. -/
theorem mem_diagonalInputs_const {p : (Ω → TupleH ν n m d) × P2 (TupleH ν n m d)}
    (ht : t ≤ T) (hp : p ∈ diagonalInputs ν n m d ℱ P t) (s : ℝ) :
    p ∈ diagonalInputs ν n m d (Filtration.const ℝ (ℱ T) (ℱ.le T)) P s :=
  ⟨hp.1.mono (ℱ.mono ht), hp.2.1, hp.2.2⟩

/-- **The interior bound of Assumption 2.3 at every time of `[0, T]`** for time-independent
coefficients, from the interior bound of Assumption 2.3 over the constant filtration `ℱ_T`. -/
theorem lipInteriorAt_of_timeIndependent (hT : 0 < T) (hti : TimeIndependent T C)
    (h : LipInterior (Filtration.const ℝ (ℱ T) (ℱ.le T)) P T L C)
    (ht : t ∈ Set.Icc (0 : ℝ) T) : LipInteriorAt ℱ P t L C := by
  obtain ⟨s, hs, hsL⟩ := exists_mem_Icc_of_ae hT h
  intro p hp p' hp'
  have hb : ∀ θ μ, C.b s θ μ = C.b t θ μ := fun θ μ => (hti s hs t ht θ μ).1
  have hσ : ∀ θ μ, C.σ s θ μ = C.σ t θ μ := fun θ μ => (hti s hs t ht θ μ).2.1
  have hh : ∀ θ μ, C.h s θ μ = C.h t θ μ := fun θ μ => (hti s hs t ht θ μ).2.2.1
  have hf : ∀ θ μ, C.f s θ μ = C.f t θ μ := fun θ μ => (hti s hs t ht θ μ).2.2.2
  simpa only [hb, hσ, hh, hf] using
    hsL p (mem_diagonalInputs_const ht.2 hp s) p' (mem_diagonalInputs_const ht.2 hp' s)

/-- **The interior inequality of Assumption 2.5 at every time of `[0, T]`** for time-independent
coefficients, from the interior inequality over the constant filtration `ℱ_T` at almost every
time. -/
theorem mono27At_of_timeIndependent (hT : 0 < T) (hti : TimeIndependent T C)
    (h : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      Mono27At (Filtration.const ℝ (ℱ T) (ℱ.le T)) P s G β₁ β₂ C)
    (ht : t ∈ Set.Icc (0 : ℝ) T) : Mono27At ℱ P t G β₁ β₂ C := by
  obtain ⟨s, hs, hsM⟩ := exists_mem_Icc_of_ae hT h
  intro p hp p' hp'
  have hb : ∀ θ μ, C.b s θ μ = C.b t θ μ := fun θ μ => (hti s hs t ht θ μ).1
  have hσ : ∀ θ μ, C.σ s θ μ = C.σ t θ μ := fun θ μ => (hti s hs t ht θ μ).2.1
  have hh : ∀ θ μ, C.h s θ μ = C.h t θ μ := fun θ μ => (hti s hs t ht θ μ).2.2.1
  have hf : ∀ θ μ, C.f s θ μ = C.f t θ μ := fun θ μ => (hti s hs t ht θ μ).2.2.2
  simpa only [pairing27, hb, hσ, hh, hf] using
    hsM p (mem_diagonalInputs_const ht.2 hp s) p' (mem_diagonalInputs_const ht.2 hp' s)

/-- **Assumption 2.3 over `ℱ`** for time-independent coefficients satisfying it over the constant
filtration `ℱ_T`, with the same constant. -/
theorem _root_.MVFBSDEJ.WellPosedness.Spec.Assumption23.of_const_of_timeIndependent
    (hT : 0 < T) (hti : TimeIndependent T C)
    (h : Assumption23 (Filtration.const ℝ (ℱ T) (ℱ.le T)) P T L C) :
    Assumption23 ℱ P T L C :=
  ⟨h.nonneg, (ae_restrict_mem measurableSet_Icc).mono fun _ ht =>
    lipInteriorAt_of_timeIndependent hT hti h.interior ht, h.terminal⟩

/-- **Assumption 2.5 over `ℱ`** for time-independent coefficients satisfying it over the constant
filtration `ℱ_T`, with the same coupling matrix and constants. -/
theorem _root_.MVFBSDEJ.WellPosedness.Spec.Assumption25.of_const_of_timeIndependent
    (hT : 0 < T) (hti : TimeIndependent T C)
    (h : Assumption25 (Filtration.const ℝ (ℱ T) (ℱ.le T)) P T G α β₁ β₂ C) :
    Assumption25 ℱ P T G α β₁ β₂ C :=
  ⟨h.terminal, (ae_restrict_mem measurableSet_Icc).mono fun _ ht =>
    mono27At_of_timeIndependent hT hti h.interior ht, h.constants⟩

end APosteriori.Spec
