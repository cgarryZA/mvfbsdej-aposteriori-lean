/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.CoupledFBSDEJ.HGridCoefficients
import Dissertation.CoupledFBSDEJ.HCellTemplate
import Mathlib
import Dissertation.CoupledFBSDEJ.LevyL2CellSigma
import LevyStochCalc.Driver.CellBrownianStep

/-!
# The Brownian element of degree two and the cell map of a Lévy driver

Let `D` be a Lévy driver and `(s, t]` a cell with `0 ≤ s < t`. The Brownian element of degree two
of the cell, `B_ab = ΔWᵃ ΔWᵇ − δ_ab (t − s)`, is uncorrelated with the cell map
`j (z, u) = ∑ₖ zₖ ΔWᵏ + ∫ u dÑ` of every deterministic integrand: it is orthogonal to every
Brownian increment of the cell and, by the independence of the Brownian motion and the Poisson
random measure, to every compensated integral of a square-integrable mark profile.

## Main statements

* `integral_levyCellMap_mul_levyCellBrownian` — the Brownian element is uncorrelated with the
  cell map of every deterministic integrand.
-/

universe u v w

namespace Dissertation.CoupledFBSDEJ

open MeasureTheory ProbabilityTheory LevyStochCalc LevyStochCalc.Driver Dissertation.OneStep

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}

section Cell

variable (D : LevyDriver.{u, v, w} P d ν)

/-- The Brownian element over the cell `(s, t]` is uncorrelated with the cell map
`j (z, u) = ∑ₖ zₖ ΔWᵏ + ∫ u dÑ` of every deterministic integrand. -/
theorem integral_levyCellMap_mul_levyCellBrownian {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (h : LevyL2Integrand d ν) (a b : Fin d) :
    ∫ ω, levyCellMap D s t h ω * levyCellBrownian D s t a b ω ∂P = 0 := by
  set η : Fin 1 → E → ℝ := fun _ => (h.snd : E → ℝ) with hη
  set B := levyCellBrownian D s t a b with hBdef
  set J := Poisson.compensatedProfileRepr (D.filtration t) D.N (h.snd : E → ℝ) s t with hJdef
  have hB : MemLp B 2 P := memLp_levyCellBrownian D a b hs hst.le
  have hW : ∀ j, Integrable
      (fun ω => ((D.W.W j).W t ω - (D.W.W j).W s ω) * B ω) P := fun j =>
    (memLp_brownianCellIncrement j hs hst).integrable_mul hB
  have hJ : Integrable (fun ω => J ω * B ω) P :=
    (Poisson.memLp_compensatedProfileRepr (D.filtration t) D.N _ s t).integrable_mul hB
  have e : (fun ω => levyCellMap D s t h ω * B ω)
      = fun ω => ∑ j, h.fst j * (((D.W.W j).W t ω - (D.W.W j).W s ω) * B ω) + J ω * B ω := by
    funext ω
    simp only [levyCellMap, add_mul, Finset.sum_mul, J]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∀ j, ∫ ω, ((D.W.W j).W t ω - (D.W.W j).W s ω) * B ω ∂P = 0 := fun j => by
    simpa only [levyCellProfileStep_castAdd] using
      integral_levyCellProfileStep_castAdd_mul_levyCellBrownian D (η := η) j a b hs hst.le
  have h2 : ∫ ω, J ω * B ω ∂P = 0 := by
    simpa only [levyCellProfileStep_natAdd, hη] using
      integral_levyCellProfileStep_natAdd_mul_levyCellBrownian D (η := η) 0 (Lp.memLp h.snd)
        a b hs hst.le
  rw [e, integral_add (integrable_finsetSum _ fun j _ => (hW j).const_mul _) hJ,
    integral_finsetSum _ fun j _ => (hW j).const_mul _, h2]
  simp only [integral_const_mul, h1, mul_zero, Finset.sum_const_zero, add_zero]

end Cell

end Dissertation.CoupledFBSDEJ
