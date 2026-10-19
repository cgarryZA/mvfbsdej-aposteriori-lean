/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.Robustness.LawPerturb
import Dissertation.WellPosedness.Existence.AffineExample
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.Moments.Variance
import Dissertation.WellPosedness.System.HilbertLipschitz
import Mathlib.MeasureTheory.Measure.Support

/-!
# Pointwise `G`-monotonicity and the integrability of the interior pairing

Remark 2.8 of the well-posedness paper compares Assumption 2.5, imposed in expectation along the
diagonal, with the *pointwise* `G`-monotonicity condition: the inequality (2.7) without
expectations, for almost every `t ∈ [0, T]`, at every pair of points `θ, θ' ∈ H` and every pair
of laws `μ, μ' ∈ P₂(H)`.

Integrating the pointwise condition at `θ = Θ(ω)`, `θ' = Θ'(ω)`, `μ = Law(Θ)`, `μ' = Law(Θ')`
needs the expectation of the interior pairing. The right-hand side of (2.7)
is integrable along square-integrable tuples, and the pairing is integrable as soon as it is
measurable and the coefficient differences are bounded by
`L (|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)} + w)` with `w` a constant: by Cauchy–Schwarz it is then
bounded by a constant plus a multiple of `|δX|² + |δY|² + |δZ|²_F + ‖δU‖²_{L²(ν)}`.
For a coefficient without such a bound the pairing need not be integrable (for instance
`b = −y − y³` along `Y ∈ L² \ L⁴`). Its positive part is still integrable, being bounded by the
right-hand side, so its expectation exists in `[−∞, ∞)`; the Bochner integral, however, takes
the value `0` at a non-integrable function, so the integrated inequality requires an integrable
pairing.

Example 5.1(i) satisfies the pointwise condition, with equality.

## Main definitions

* `PointwiseGMonotone` — (2.7) without expectations, at every pair of points and laws.

## Main statements

* `aestronglyMeasurable_interiorPairing_diagDiff`, `integrable_interiorPairing_of_ae_le` — the
  pairing along two square-integrable tuples is integrable under a bound of Assumption 2.3 type.
* `tupleNorm_le_four_mul_norm` — the sum of the channel norms is at most four times the norm of
  the tuple.
* `measurable_section_of_cutoff`, `aestronglyMeasurable_sub_of_cutoff` — the sections of a
  measurable cut-off coefficient are measurable, and so are its differences along two
  measurable tuples.
* `pointwiseGMonotone_affine` — Example 5.1(i) is pointwise `G`-monotone.
-/

open MeasureTheory Filter Dissertation.Law
open scoped ENNReal

namespace Dissertation.WellPosedness.System

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-- **Pointwise `G`-monotonicity**: the inequality (2.7) without expectations, for almost every
`t ∈ [0, T]`, at every pair of points `θ, θ'` of the tuple space and every pair of laws
`μ, μ'` of finite second moment,
`⟨δb, Gᵀ δy⟩ + ⟨δσ, Gᵀ δz⟩_F − ⟨δf, G δx⟩ + ⟨δh, Gᵀ δu⟩_{L²(ν)}
  ≤ −β₁ (|Gᵀ δy|² + |Gᵀ δz|²_F + ‖Gᵀ δu‖²_{L²(ν)}) − β₂ |G δx|²`. -/
def PointwiseGMonotone (T : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) (C : Coeffs ν n m d) :
    Prop :=
  ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ (θ θ' : TupleH ν n m d)
    (μ μ' : P2 (TupleH ν n m d)),
    interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C t θ θ' μ μ')
      ≤ dissipation (GX G) (GZ G) (GU G ν) β₁ β₂ (diagDiff C t θ θ' μ μ')

/-! ### Integrability of the interior pairing -/

section Integrable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Θ Θ' : Ω → TupleH ν n m d}

/-- **The interior pairing along two tuples is measurable** when the tuples and the four
coefficient differences are. -/
theorem aestronglyMeasurable_interiorPairing_diagDiff (G : Matrix (Fin m) (Fin n) ℝ)
    (C : Coeffs ν n m d) (t : ℝ) (μ μ' : P2 (TupleH ν n m d)) (hΘ : AEStronglyMeasurable Θ P)
    (hΘ' : AEStronglyMeasurable Θ' P)
    (hb : AEStronglyMeasurable (fun ω => C.b t (Θ ω) μ - C.b t (Θ' ω) μ') P)
    (hσ : AEStronglyMeasurable (fun ω => C.σ t (Θ ω) μ - C.σ t (Θ' ω) μ') P)
    (hh : AEStronglyMeasurable (fun ω => C.h t (Θ ω) μ - C.h t (Θ' ω) μ') P)
    (hf : AEStronglyMeasurable (fun ω => C.f t (Θ ω) μ - C.f t (Θ' ω) μ') P) :
    AEStronglyMeasurable (fun ω => interiorPairing (GX G) (GZ G) (GU G ν)
      (diagDiff C t (Θ ω) (Θ' ω) μ μ')) P := by
  have hX : AEStronglyMeasurable (fun ω => (Θ ω).1 - (Θ' ω).1) P :=
    (continuous_fst.comp_aestronglyMeasurable hΘ).sub
      (continuous_fst.comp_aestronglyMeasurable hΘ')
  have hY : AEStronglyMeasurable (fun ω => (Θ ω).2.1 - (Θ' ω).2.1) P :=
    ((continuous_fst.comp continuous_snd).comp_aestronglyMeasurable hΘ).sub
      ((continuous_fst.comp continuous_snd).comp_aestronglyMeasurable hΘ')
  have hZ : AEStronglyMeasurable (fun ω => (Θ ω).2.2.1 - (Θ' ω).2.2.1) P :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_aestronglyMeasurable
      hΘ).sub
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_aestronglyMeasurable hΘ')
  have hU : AEStronglyMeasurable (fun ω => (Θ ω).2.2.2 - (Θ' ω).2.2.2) P :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).comp_aestronglyMeasurable
      hΘ).sub
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).comp_aestronglyMeasurable hΘ')
  have h1 := hb.inner (𝕜 := ℝ)
    ((ContinuousLinearMap.adjoint (GX G)).continuous.comp_aestronglyMeasurable hY)
  have h2 := hσ.inner (𝕜 := ℝ)
    ((ContinuousLinearMap.adjoint (GZ G)).continuous.comp_aestronglyMeasurable hZ)
  have h3 := hf.neg.inner (𝕜 := ℝ) ((GX G).continuous.comp_aestronglyMeasurable hX)
  have h4 := hh.inner (𝕜 := ℝ)
    ((ContinuousLinearMap.adjoint (GU G ν)).continuous.comp_aestronglyMeasurable hU)
  exact ((h1.add h2).add h3).add h4

/-- **The interior pairing along two square-integrable tuples is integrable** when it is
measurable and, almost surely,
`|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)} + w)` for
constants `L` and `w ≥ 0`. -/
theorem integrable_interiorPairing_of_ae_le [IsFiniteMeasure P] {G : Matrix (Fin m) (Fin n) ℝ}
    {C : Coeffs ν n m d} {t : ℝ} {μ μ' : P2 (TupleH ν n m d)} {L w : ℝ} (hw : 0 ≤ w)
    (hΘ : MemLp Θ 2 P)
    (hΘ' : MemLp Θ' 2 P)
    (hm : AEStronglyMeasurable (fun ω => interiorPairing (GX G) (GZ G) (GU G ν)
      (diagDiff C t (Θ ω) (Θ' ω) μ μ')) P)
    (hle : ∀ᵐ ω ∂P, ‖C.b t (Θ ω) μ - C.b t (Θ' ω) μ'‖ + ‖C.σ t (Θ ω) μ - C.σ t (Θ' ω) μ'‖
        + ‖C.h t (Θ ω) μ - C.h t (Θ' ω) μ'‖ + ‖C.f t (Θ ω) μ - C.f t (Θ' ω) μ'‖
      ≤ L * (tupleNorm (Θ ω - Θ' ω) + w)) :
    Integrable (fun ω => interiorPairing (GX G) (GZ G) (GU G ν)
      (diagDiff C t (Θ ω) (Θ' ω) μ μ')) P := by
  have hL : 0 ≤ max L 0 := le_max_right L 0
  have hK : 0 ≤ ‖GX G‖ * max L 0 := mul_nonneg (norm_nonneg _) hL
  have hgi : Integrable (fun ω =>
      ‖GX G‖ * max L 0 * (9 * channelSq (Θ ω - Θ' ω) + 2 * w ^ 2) / 2) P :=
    ((((integrable_channelSq_sub hΘ hΘ').const_mul 9).add
      (integrable_const (2 * w ^ 2))).const_mul _).div_const 2
  refine hgi.mono' hm (hle.mono fun ω hω => ?_)
  have htn0 : 0 ≤ tupleNorm (Θ ω - Θ' ω) := by unfold tupleNorm; positivity
  have hω' := hω.trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (add_nonneg htn0 hw))
  have habs := abs_interiorPairing_diagDiff_le G C t (Θ ω) (Θ' ω) μ μ' hL hω'
  have htn := tupleNorm_sq_le (Θ ω - Θ' ω)
  have hW2 : (tupleNorm (Θ ω - Θ' ω) + w) ^ 2 ≤ 8 * channelSq (Θ ω - Θ' ω) + 2 * w ^ 2 := by
    nlinarith [sq_nonneg (tupleNorm (Θ ω - Θ' ω) - w)]
  rw [Real.norm_eq_abs]
  refine habs.trans ?_
  have hin : (tupleNorm (Θ ω - Θ' ω) + w) ^ 2 + channelSq (Θ ω - Θ' ω)
      ≤ 9 * channelSq (Θ ω - Θ' ω) + 2 * w ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left hin hK
  linarith

end Integrable

/-! ### Measurable sections of cut-off coefficients -/

section Implication

variable {Ω : Type*} [MeasurableSpace Ω] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
  {T β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The sum of the channel norms is at most four times the maximum norm of the tuple space. -/
theorem tupleNorm_le_four_mul_norm (θ : TupleH ν n m d) : tupleNorm θ ≤ 4 * ‖θ‖ := by
  have h1 : ‖θ.1‖ ≤ ‖θ‖ := norm_fst_le θ
  have h2 : ‖θ.2.1‖ ≤ ‖θ‖ := (norm_fst_le θ.2).trans (norm_snd_le θ)
  have h3 : ‖θ.2.2.1‖ ≤ ‖θ‖ := ((norm_fst_le θ.2.2).trans (norm_snd_le θ.2)).trans (norm_snd_le θ)
  have h4 : ‖θ.2.2.2‖ ≤ ‖θ‖ := ((norm_snd_le θ.2.2).trans (norm_snd_le θ.2)).trans (norm_snd_le θ)
  unfold tupleNorm
  linarith

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The sections of a measurable cut-off coefficient are measurable**: if
`(t, θ, μ) ↦ 1_{[0, T]}(t) ψ(t, θ, μ)` is measurable, then `θ ↦ ψ(t, θ, μ)` is measurable for
every `t ∈ [0, T]` and every law `μ`. -/
theorem measurable_section_of_cutoff {W : Type*} [MeasurableSpace W] [Zero W]
    {ψ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → W}
    (hψ : Measurable fun p : ℝ × TupleH ν n m d × P2 (TupleH ν n m d) =>
      (Set.Icc (0 : ℝ) T).indicator (fun t => ψ t p.2.1 p.2.2) p.1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (μ : P2 (TupleH ν n m d)) :
    Measurable fun θ => ψ t θ μ := by
  have h := hψ.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const) :
    Measurable fun θ : TupleH ν n m d => (t, θ, μ))
  simpa only [Function.comp_def, Set.indicator_of_mem ht] using h

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **A measurable cut-off coefficient along two measurable tuples**: for `t ∈ [0, T]` and laws
`μ, μ'`, `ω ↦ ψ(t, Θ(ω), μ) − ψ(t, Θ'(ω), μ')` is measurable. -/
theorem aestronglyMeasurable_sub_of_cutoff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] {ψ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → W}
    (hψ : Measurable fun p : ℝ × TupleH ν n m d × P2 (TupleH ν n m d) =>
      (Set.Icc (0 : ℝ) T).indicator (fun t => ψ t p.2.1 p.2.2) p.1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {Θ Θ' : Ω → TupleH ν n m d} (hΘ : AEMeasurable Θ P)
    (hΘ' : AEMeasurable Θ' P) (μ μ' : P2 (TupleH ν n m d)) :
    AEStronglyMeasurable (fun ω => ψ t (Θ ω) μ - ψ t (Θ' ω) μ') P :=
  (((measurable_section_of_cutoff hψ ht μ).comp_aemeasurable hΘ).aestronglyMeasurable).sub
    (((measurable_section_of_cutoff hψ ht μ').comp_aemeasurable hΘ').aestronglyMeasurable)

end Implication

/-! ### Example 5.1(i) -/

section Examples

/-- **Example 5.1(i) is pointwise `G`-monotone**: at `G = I` and its own constants `β₁, β₂`,
(2.7) holds at every pair of points and laws, with equality. -/
theorem pointwiseGMonotone_affine {T β₁ β₂ : ℝ} {σc : EuclideanSpace ℝ (Fin n × Fin d)}
    {hc : Lp (EuclideanSpace ℝ (Fin n)) 2 ν} :
    PointwiseGMonotone T (1 : Matrix (Fin n) (Fin n) ℝ) β₁ β₂
      (Existence.affineCoeffs β₁ β₂ σc hc) :=
  Eventually.of_forall fun t θ θ' μ μ' => (Existence.interiorPairing_affine t θ θ' μ μ').le

end Examples

end Dissertation.WellPosedness.System
