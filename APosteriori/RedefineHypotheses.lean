/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.LinearGenerator
import APosteriori.Spec.Convention31
import MVFBSDEJ.WellPosedness.Spec.Bridge22
import MVFBSDEJ.WellPosedness.Robustness.Regular

/-!
# The standing assumptions for the coefficients redefined on a null set of times

Remark 3.2 of the a-posteriori paper replaces the interior coefficients `b, σ, h, f` on an
exceptional Lebesgue-null set `S` of times by the linear generator
`(−β₁ Gᵀ y, −β₁ Gᵀ z, −β₁ Gᵀ u, β₂ G x)`, `redefineOn C S G β₁ β₂`, and the discrete results then
use `L̂ = max(L, β₁ ‖G‖, β₂ ‖G‖)` in place of `L`.

For `S` measurable and null, the redefined coefficients satisfy the joint Borel measurability of
§2.2, Assumption 2.2, Assumption 2.3 with every constant at least `L`, and Assumption 2.5 with the
same `G, α, β₁, β₂`, whenever `C` does: Assumptions 2.3 and 2.5 constrain the interior
coefficients at almost every time only, and the terminal function is unchanged. Convention 3.1 on
a grid passes from `C` to the redefinition with `L̂` and the same `G, β₁, β₂`: at a node in `S`
the linear generator meets the interior conditions, at a node off `S` the coefficients are those
of `C`.

## Main statements

* `LipInteriorAt.mono`, `Assumption23.mono`, `Convention31.mono` — the interior bound of
  Assumption 2.3 at a fixed time, Assumption 2.3 and Convention 3.1 at a larger Lipschitz
  constant.
* `jointBorel_redefineOn`, `assumption22_redefineOn`, `assumption23_redefineOn`,
  `assumption25_redefineOn` — the joint Borel measurability of §2.2 and Assumptions 2.2, 2.3 and
  2.5 for the redefinition on a measurable null set.
* `Convention31.redefineOn` — Convention 3.1 for the redefinition, with `L̂`.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law Matrix

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
        APosteriori.WellPosedness.Spec

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
  {T L L' α β₁ β₂ β₁' β₂' t : ℝ} {N : ℕ} {G G' : Matrix (Fin m) (Fin n) ℝ}
  {C : Coeffs ν n m d} {S : Set ℝ} {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}

/-! ### A larger Lipschitz constant -/

/-- The interior bound of Assumption 2.3 at a fixed time holds at every larger constant. -/
theorem _root_.MVFBSDEJ.WellPosedness.Spec.LipInteriorAt.mono (h : LipInteriorAt ℱ P t L C)
    (hL : L ≤ L') : LipInteriorAt ℱ P t L' C :=
  lipInteriorAt_iff_diagonalLipschitzHAt.mpr
    ((lipInteriorAt_iff_diagonalLipschitzHAt.mp h).mono hL)

/-- Assumption 2.3 holds at every larger constant. -/
theorem _root_.MVFBSDEJ.WellPosedness.Spec.Assumption23.mono (h : Assumption23 ℱ P T L C)
    (hL : L ≤ L') : Assumption23 ℱ P T L' C where
  nonneg := h.nonneg.trans hL
  interior := Filter.Eventually.mono h.interior fun _ ht => ht.mono hL
  terminal := TerminalLipschitz.mono h.terminal hL

/-- Convention 3.1 on a grid holds at every larger Lipschitz constant. -/
theorem Convention31.mono (h : Convention31 ℱ P T N G L β₁ β₂ C) (hL : L ≤ L') :
    Convention31 ℱ P T N G L' β₁ β₂ C :=
  ⟨fun i hi => (h.lipschitz i hi).mono hL, h.monotone⟩

/-! ### The redefinition on a null set -/

/-- **The joint Borel measurability of §2.2 for the redefinition on a measurable set.** -/
theorem jointBorel_redefineOn (hS : MeasurableSet S) (h : JointBorel T C) :
    JointBorel T (redefineOn C S G' β₁' β₂') :=
  jointBorel_iff.mpr ⟨coeffBorelW2_redefineOn hS (jointBorel_iff.mp h).1,
    by rw [redefineOn_g]; exact (jointBorel_iff.mp h).2⟩

omit [IsProbabilityMeasure P] in
/-- **Assumption 2.2 for the redefinition on a null set**, with the same initial datum. -/
theorem assumption22_redefineOn (hS0 : volume S = 0) (h : Assumption22 ℱ P T C ξ₀) :
    Assumption22 ℱ P T (redefineOn C S G' β₁' β₂') ξ₀ :=
  ⟨h.initial_meas, h.initial_memLp, originValues_iff_coeffOrigin.mpr
    (coeffOrigin_redefineOn hS0 (originValues_iff_coeffOrigin.mp h.origin))⟩

/-- **Assumption 2.3 for the redefinition on a null set**, with every constant `L' ≥ L`. -/
theorem assumption23_redefineOn (hS0 : volume S = 0) (h : Assumption23 ℱ P T L C)
    (hL : L ≤ L') : Assumption23 ℱ P T L' (redefineOn C S G' β₁' β₂') :=
  (assumption23_iff.mpr ⟨h.nonneg, (diagonalLipschitzH_redefineOn_iff hS0).mpr
    (lipInterior_iff_diagonalLipschitzH.mp h.interior), h.terminal⟩).mono hL

/-- **Assumption 2.5 for the redefinition on a null set**, with the same `G, α, β₁, β₂`. -/
theorem assumption25_redefineOn (hS0 : volume S = 0) (h : Assumption25 ℱ P T G α β₁ β₂ C) :
    Assumption25 ℱ P T G α β₁ β₂ (redefineOn C S G' β₁' β₂') where
  terminal := h.terminal
  interior := by
    filter_upwards [h.interior, ae_restrict_notMem_of_null hS0] with t ht htS
    have e := redefineOn_of_notMem (C := C) (G := G') (β₁ := β₁') (β₂ := β₂') htS
    exact (mono27At_congr (fun θ μ => (e θ μ).1.symm) (fun θ μ => (e θ μ).2.1.symm)
      (fun θ μ => (e θ μ).2.2.1.symm) (fun θ μ => (e θ μ).2.2.2.symm)).mp ht
  constants := h.constants

/-- **Convention 3.1 for the redefinition on a measurable set**: for `T ≥ 0`, jointly Borel
coefficients `C` satisfying Convention 3.1 on a grid with `L, G, β₁, β₂`, and `β₁, β₂ ≥ 0`, the
coefficients redefined on `S` by the linear generator with `G, β₁, β₂` satisfy Convention 3.1 on
that grid with `L̂ = max(L, β₁ ‖G‖, β₂ ‖G‖)` and `G, β₁, β₂`. -/
theorem Convention31.redefineOn (hT : 0 ≤ T) (hS : MeasurableSet S) (hJ : JointBorel T C)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (h : Convention31 ℱ P T N G L β₁ β₂ C) :
    Convention31 ℱ P T N G (max L (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖))) β₁ β₂
      (APosteriori.redefineOn C S G β₁ β₂) := by
  have hJ' : JointBorel T (APosteriori.redefineOn C S G β₁ β₂) := jointBorel_redefineOn hS hJ
  have key : ∀ i < N,
      LipInteriorAt ℱ P (gridPt T N i) (max L (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)))
          (APosteriori.redefineOn C S G β₁ β₂)
        ∧ Mono27At ℱ P (gridPt T N i) G β₁ β₂ (APosteriori.redefineOn C S G β₁ β₂) := by
    intro i hi
    by_cases htS : gridPt T N i ∈ S
    · have hl : LipInteriorAt ℱ P (gridPt T N i) (max L (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)))
          (APosteriori.redefineOn C S G β₁ β₂) :=
        lipInteriorAt_iff_diagonalLipschitzHAt.mpr
          ((diagonalLipschitzHAt_redefineOn_iff_of_mem htS).mpr
            (diagonalLipschitzHAt_linearGenerator hβ₁ hβ₂ (le_max_right _ _) _))
      exact ⟨hl, Mono27At.of_lipInteriorAt hJ' ⟨gridPt_nonneg hT N i, gridPt_le hT hi.le⟩ hl
        ((diagonalMonotoneAt_redefineOn_iff_of_mem htS).mpr
          (diagonalMonotoneAt_linearGenerator _))⟩
    · have e := redefineOn_of_notMem (C := C) (G := G) (β₁ := β₁) (β₂ := β₂) htS
      exact ⟨(lipInteriorAt_congr (fun θ μ => (e θ μ).1.symm) (fun θ μ => (e θ μ).2.1.symm)
          (fun θ μ => (e θ μ).2.2.1.symm) (fun θ μ => (e θ μ).2.2.2.symm)).mp
            ((h.lipschitz i hi).mono (le_max_left _ _)),
        (mono27At_congr (fun θ μ => (e θ μ).1.symm) (fun θ μ => (e θ μ).2.1.symm)
          (fun θ μ => (e θ μ).2.2.1.symm) (fun θ μ => (e θ μ).2.2.2.symm)).mp
            (h.monotone i hi)⟩
  exact ⟨fun i hi => (key i hi).1, fun i hi => (key i hi).2⟩

end APosteriori.Spec
