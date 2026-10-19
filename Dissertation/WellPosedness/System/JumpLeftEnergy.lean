/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.System.TupleLeft
import Dissertation.WellPosedness.System.PaperSolutionSolves
import Dissertation.WellPosedness.Existence.CoeffBorel
import Dissertation.WellPosedness.System.Uniqueness

/-!
# Paths changed off the horizon

A path `g` equal to `f` on `[0, T]` has left limits at every time of `(0, T]` when `f` has, and
they are the left limits of `f`.

## Main statements

* `exists_tendsto_nhdsLT_of_eqOn` — `g` has left limits on `(0, T]` when `f` has.
* `leftLim_eq_of_eqOn` — the left limits of `g` on `(0, T]` are those of `f`.
-/

open MeasureTheory Filter Topology Dissertation.Law
open scoped ENNReal

namespace Dissertation.WellPosedness.Existence

open Dissertation.WellPosedness.System LevyStochCalc

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ} {C : Coeffs ν n m d}

/-! ### The frozen paths -/

section Frozen

variable {X : Fin n → ℝ → Ω → ℝ}

/-- A path equal to `f` on `[0, T]` has left limits at every time of `(0, T]` if `f` has. -/
theorem exists_tendsto_nhdsLT_of_eqOn {f g : ℝ → ℝ} (hfg : ∀ t ∈ Set.Icc (0 : ℝ) T, g t = f t)
    (hf : ∀ t ∈ Set.Ioc (0 : ℝ) T, ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l)) :
    ∀ t ∈ Set.Ioc (0 : ℝ) T, ∃ l : ℝ, Tendsto g (𝓝[<] t) (𝓝 l) := by
  intro t ht
  obtain ⟨l, hl⟩ := hf t ht
  refine ⟨l, hl.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr
  exact (hfg r ⟨hr.1.le, hr.2.le.trans ht.2⟩).symm

/-- A path equal to `f` on `[0, T]` has the left limits of `f` at every time of `(0, T]`. -/
theorem leftLim_eq_of_eqOn {f g : ℝ → ℝ} (hfg : ∀ t ∈ Set.Icc (0 : ℝ) T, g t = f t)
    (hf : ∀ t ∈ Set.Ioc (0 : ℝ) T, ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l)) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) T) : Function.leftLim g t = Function.leftLim f t := by
  obtain ⟨l, hl⟩ := hf t ht
  have hg : Tendsto g (𝓝[<] t) (𝓝 l) := by
    refine hl.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr
    exact (hfg r ⟨hr.1.le, hr.2.le.trans ht.2⟩).symm
  rw [leftLim_eq_of_tendsto hg, leftLim_eq_of_tendsto hl]

end Frozen

universe u v w

end Dissertation.WellPosedness.Existence
