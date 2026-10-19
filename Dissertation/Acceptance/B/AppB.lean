/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.AppB
import Dissertation.Aposteriori.DiscgapAux
import Dissertation.Aposteriori.NodewiseRegular

/-!
# The freezing error of Appendix B of the a-posteriori paper: proofs

## Main statements

* `Dissertation.Acceptance.B.lem_freezing_error` — Lemma B.1: the coefficient-freezing sum and the
  gap between the grid sampling and the auxiliary tuple are at most `K (ω(τ)² + Reg(τ))`, with `K`
  depending on `L`, `T` and the moments of the solution.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace Dissertation.Acceptance.B

open Dissertation.Aposteriori Dissertation.Aposteriori.Spec Dissertation.WellPosedness.Spec
  Dissertation.WellPosedness.System Dissertation.WellPosedness.Enlarged Dissertation.CoupledFBSDEJ

universe u v w

/-- Lemma B.1, the coefficient-freezing sum and the sampled-to-auxiliary gap. -/
theorem lem_freezing_error : PaperSpec.B.lem_freezing_error.{u, v, w} := by
  refine ⟨fun L T M =>
    max (max (ENNReal.ofReal (20 * L ^ 2 * max T 1)) (24 * M)) (discGapConst L T M), ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ _ T hT L C ξ₀ hJ h22 h23 h64 X Y Z U γ h
  have hL := lipInterior_iff_diagonalLipschitzH.mp h23.interior
  have hM := freezeMoment_lt_top h
  refine ⟨max_lt (max_lt ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num) hM))
    (discGapConst_lt_top_of_lt_top L T hM), fun N _ hτ => ⟨?_, ?_⟩⟩
  · refine (freezeSum_le_mul h.toPaperWeakSolution hT (NeZero.pos N) hL).trans ?_
    gcongr
    exact le_max_left _ _
  · have hnodes : ∀ i < N, DiagonalLipschitzHAt (enlJoint 𝒢₀ D h𝒢₀) P (gridPt T N i) L C :=
      fun i hi => diagonalLipschitzHAt_of_coeffTimeRegular h64 hL (gridPt_mem_Ico hT hi)
    refine ⟨hnodes, (Dpi_sampledCand_auxSampled_le h hτ hJ hnodes hL).trans ?_⟩
    gcongr
    exact le_max_right _ _

end Dissertation.Acceptance.B
