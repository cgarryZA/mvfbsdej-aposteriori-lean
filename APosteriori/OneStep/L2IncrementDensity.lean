/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.L2IncrementExtension

/-!
# Continuous linear maps on `m`-measurable `L²` integrands are determined by indicators

Let `m ≤ mΩ` be a sub-σ-algebra and `E` a real normed space. The integrands `1_s · h` with
`s ∈ m` of finite measure and `h ∈ E` span the `L²` simple functions of the trimmed measure
`μ.trim hm`, which are dense in the square-integrable `m`-measurable `E`-valued functions. So two
continuous linear maps on these functions into a real normed space that agree on every `1_s · h`
are equal, and a continuous linear map vanishing on every `1_s · h` is zero.

## Main statements

* `APosteriori.OneStep.clm_ext_indicatorConstLp` — two continuous linear maps on the
  `m`-measurable `L²` integrands agreeing on every `1_s · h` are equal.
* `APosteriori.OneStep.clm_eq_zero_of_indicatorConstLp` — a continuous linear map on the
  `m`-measurable `L²` integrands vanishing on every `1_s · h` is zero.
-/

namespace APosteriori.OneStep
open APosteriori

open MeasureTheory

attribute [local instance] Lp.simpleFunc.module Lp.simpleFunc.normedSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : MeasurableSpace Ω}

/-- Two continuous linear maps on the square-integrable `m`-measurable integrands that agree on
every `1_s · h` with `s ∈ m` of finite measure are equal. -/
theorem clm_ext_indicatorConstLp (hm : m ≤ mΩ)
    (T T' : @lpMeas Ω E ℝ _ _ _ m mΩ 2 μ →L[ℝ] F)
    (hT : ∀ (s : Set Ω) (hs : MeasurableSet[m] s) (hμs : μ s ≠ ⊤) (h : E),
      T ⟨indicatorConstLp 2 (hm s hs) hμs h, mem_lpMeas_indicatorConstLp hm hs hμs⟩
        = T' ⟨indicatorConstLp 2 (hm s hs) hμs h, mem_lpMeas_indicatorConstLp hm hs hμs⟩) :
    T = T' := by
  refine ContinuousLinearMap.ext fun U => ?_
  refine (denseRange_simpleToLpMeas hm).induction_on U
    (isClosed_eq T.continuous T'.continuous) fun f => ?_
  refine @Lp.simpleFunc.induction Ω E m _ 2 (μ.trim hm) two_ne_zero ENNReal.ofNat_ne_top
    (fun f => T (simpleToLpMeas hm f) = T' (simpleToLpMeas hm f)) ?_ ?_ f
  · intro c s hs hμs
    have hμs' : μ s ≠ ⊤ := ((le_trim hm).trans_lt hμs).ne
    have e : simpleToLpMeas hm
        (@Lp.simpleFunc.indicatorConst Ω E m _ 2 (μ.trim hm) s hs hμs.ne c)
        = ⟨indicatorConstLp 2 (hm s hs) hμs' c, mem_lpMeas_indicatorConstLp hm hs hμs'⟩ :=
      Subtype.ext (coe_simpleToLpMeas_indicatorConst hm hs hμs.ne c)
    rw [e]; exact hT s hs hμs' c
  · intro f g _ _ _ hf hg
    simp only [map_add, hf, hg]

/-- A continuous linear map on the square-integrable `m`-measurable integrands that vanishes on
every `1_s · h` with `s ∈ m` of finite measure is zero. -/
theorem clm_eq_zero_of_indicatorConstLp (hm : m ≤ mΩ)
    (T : @lpMeas Ω E ℝ _ _ _ m mΩ 2 μ →L[ℝ] F)
    (hT : ∀ (s : Set Ω) (hs : MeasurableSet[m] s) (hμs : μ s ≠ ⊤) (h : E),
      T ⟨indicatorConstLp 2 (hm s hs) hμs h, mem_lpMeas_indicatorConstLp hm hs hμs⟩ = 0) :
    T = 0 :=
  clm_ext_indicatorConstLp hm T 0 fun s hs hμs h => by
    rw [hT s hs hμs h]; rfl

/-- A continuous linear map on the square-integrable `m`-measurable integrands that vanishes on
every `1_s · h` with `s ∈ m` of finite measure vanishes at every integrand. -/
theorem apply_eq_zero_of_indicatorConstLp (hm : m ≤ mΩ)
    (T : @lpMeas Ω E ℝ _ _ _ m mΩ 2 μ →L[ℝ] F)
    (hT : ∀ (s : Set Ω) (hs : MeasurableSet[m] s) (hμs : μ s ≠ ⊤) (h : E),
      T ⟨indicatorConstLp 2 (hm s hs) hμs h, mem_lpMeas_indicatorConstLp hm hs hμs⟩ = 0)
    (U : @lpMeas Ω E ℝ _ _ _ m mΩ 2 μ) : T U = 0 := by
  rw [clm_eq_zero_of_indicatorConstLp hm T hT]; rfl

end APosteriori.OneStep
