/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.Filtered
import Mathlib.Probability.Distributions.Gaussian.Real
import APosteriori.WellPosedness.Spec.Bridge25

/-!
# Pairs of random elements with equal laws

For a real random variable `w` with a symmetric law and no mass at `0`, the random elements
`a 1_{w > 0} + b 1_{w ≤ 0}` and `a 1_{-w > 0} + b 1_{-w ≤ 0}` have the same law and take almost
surely the values `(a, b)` or `(b, a)`. Conditions along pairs of random elements and their laws
give in this way pointwise conditions at equal laws.

## Main statements

* `exists_symmetric` — such a variable known at a time `t > 0`.
* `lipInteriorAt_pointwise`, `mono27At_pointwise` — the interior conditions.
* `lipTerminal_pointwise`, `monoTerminal_pointwise` — the terminal conditions.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **A symmetric variable without mass at `0`** known at the time `t > 0`: the value of a Brownian
motion for the filtration. -/
theorem exists_symmetric {W : Brownian.BrownianMotion P} {ℱ : Filtration ℝ mΩ}
    (h : Brownian.IsBrownianFiltration W ℱ) {t : ℝ} (ht : 0 < t) :
    ∃ w : Ω → ℝ, Measurable[ℱ t] w ∧ P.map w = P.map (fun ω => -w ω) ∧ ∀ᵐ ω ∂P, w ω ≠ 0 := by
  have hv : (⟨t - 0, by linarith⟩ : ℝ≥0) ≠ 0 := by
    intro h0
    have h1 : t - 0 = 0 := congrArg NNReal.toReal h0
    exact ht.ne' (by simpa using h1)
  have hlaw : P.map (W.W t) = gaussianReal 0 ⟨t - 0, by linarith⟩ := by
    rw [← W.increment_gaussian le_rfl ht]
    refine Measure.map_congr ?_
    filter_upwards [W.initial_zero] with ω hω
    rw [hω, sub_zero]
  have hm := W.measurable_eval t
  refine ⟨W.W t, h.measurable t, ?_, ?_⟩
  · have : P.map (fun ω => -W.W t ω) = (P.map (W.W t)).map fun x => -x :=
      (Measure.map_map measurable_neg hm).symm
    rw [this, hlaw, gaussianReal_map_neg, neg_zero]
  · haveI := nullSingletonClass_gaussianReal (μ := 0) hv
    have h0 : P.map (W.W t) {0} = 0 := by rw [hlaw]; exact measure_singleton 0
    rw [Measure.map_apply hm (measurableSet_singleton 0)] at h0
    exact measure_eq_zero_iff_ae_notMem.1 h0

section Pair

variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] {w : Ω → ℝ}

/-- The value `a` where `w > 0` and `b` elsewhere. -/
noncomputable def signPair (w : Ω → ℝ) (a b : F) (ω : Ω) : F := if 0 < w ω then a else b

omit [IsProbabilityMeasure P] [MeasurableSpace F] [BorelSpace F] mΩ in
theorem stronglyMeasurable_signPair {m₀ : MeasurableSpace Ω} (hw : Measurable w) (a b : F) :
    StronglyMeasurable (signPair w a b) :=
  StronglyMeasurable.ite (measurableSet_lt measurable_const hw) stronglyMeasurable_const
    stronglyMeasurable_const

omit [MeasurableSpace F] [BorelSpace F] in
theorem memLp_signPair (hw : Measurable w) (a b : F) : MemLp (signPair w a b) 2 P :=
  MemLp.of_bound (stronglyMeasurable_signPair hw a b).aestronglyMeasurable (max ‖a‖ ‖b‖)
    (Eventually.of_forall fun ω => by
      unfold signPair
      split_ifs
      exacts [le_max_left _ _, le_max_right _ _])

theorem lawP2_signPair_neg (hw : Measurable w) (hs : P.map w = P.map fun ω => -w ω) (a b : F) :
    lawP2 P (signPair (fun ω => -w ω) a b) = lawP2 P (signPair w a b) := by
  have hφ : Measurable fun x : ℝ => if 0 < x then a else b :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  refine P2.ext_law ?_
  have hn : MemLp (signPair (fun ω => -w ω) a b) 2 P := memLp_signPair hw.neg a b
  rw [lawP2_law hn, lawP2_law (memLp_signPair hw a b)]
  calc P.map (signPair (fun ω => -w ω) a b)
      = (P.map fun ω => -w ω).map fun x : ℝ => if 0 < x then a else b :=
        (Measure.map_map hφ hw.neg).symm
    _ = _ := by rw [← hs]; exact Measure.map_map hφ hw

omit [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [IsProbabilityMeasure P] in
theorem ae_signPair [NormedAddCommGroup F] (hw0 : ∀ᵐ ω ∂P, w ω ≠ 0) (a b : F) :
    ∀ᵐ ω ∂P, (signPair w a b ω = a ∧ signPair (fun ω => -w ω) a b ω = b)
      ∨ (signPair w a b ω = b ∧ signPair (fun ω => -w ω) a b ω = a) := by
  filter_upwards [hw0] with ω hω
  rcases lt_or_gt_of_ne hω with h | h
  · exact Or.inr ⟨if_neg h.not_gt, if_pos (neg_pos.2 h)⟩
  · exact Or.inl ⟨if_pos h, if_neg (neg_neg_iff_pos.2 h).not_gt⟩

end Pair

section Conditions

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {ℱ : Filtration ℝ mΩ} {T t L α β₁ β₂ : ℝ}
  {C : Coeffs ν n m d} {G : Matrix (Fin m) (Fin n) ℝ} {w : Ω → ℝ}

/-- **The interior Lipschitz condition at equal laws.** -/
theorem lipInteriorAt_pointwise (h : LipInteriorAt ℱ P t L C) (hw : Measurable[ℱ t] w)
    (hs : P.map w = P.map fun ω => -w ω) (hw0 : ∀ᵐ ω ∂P, w ω ≠ 0) (θ θ' : TupleH ν n m d) :
    ∃ μ : P2 (TupleH ν n m d),
      ‖C.b t θ μ - C.b t θ' μ‖ + ‖C.σ t θ μ - C.σ t θ' μ‖ + ‖C.h t θ μ - C.h t θ' μ‖
          + ‖C.f t θ μ - C.f t θ' μ‖
        ≤ L * (‖θ.1 - θ'.1‖ + ‖θ.2.1 - θ'.2.1‖ + ‖θ.2.2.1 - θ'.2.2.1‖ + ‖θ.2.2.2 - θ'.2.2.2‖) := by
  have hw' : Measurable w := hw.mono (ℱ.le t) le_rfl
  have hl := lawP2_signPair_neg hw' hs θ θ'
  refine ⟨lawP2 P (signPair w θ θ'), ?_⟩
  have key := h _ (mk_mem_diagonalInputs (stronglyMeasurable_signPair hw θ θ')
    (memLp_signPair hw' θ θ')) _ (mk_mem_diagonalInputs
      (stronglyMeasurable_signPair (@Measurable.neg _ _ _ _ _ (ℱ t) _ hw) θ θ')
      (memLp_signPair hw'.neg θ θ'))
  obtain ⟨ω, h1, h2⟩ := (key.and (ae_signPair hw0 θ θ')).exists
  have h0 : w2H (lawP2 P (signPair w θ θ')) (lawP2 P (signPair w θ θ')) = 0 :=
    (P2WH.dist_toP2WH _ _).symm.trans (dist_self _)
  dsimp only at h1
  rw [show (lawP2 P (signPair (-w) θ θ')) = lawP2 P (signPair w θ θ') from hl, h0, add_zero] at h1
  rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rwa [e1, show signPair (-w) θ θ' ω = θ' from e2] at h1
  · rw [e1, show signPair (-w) θ θ' ω = θ from e2] at h1
    simpa only [norm_sub_rev] using h1

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem pairing27_swap (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) :
    pairing27 G C t θ' θ μ' μ = pairing27 G C t θ θ' μ μ' := by
  rw [pairing27_eq, pairing27_eq]
  simp only [interiorPairing, diagDiff]
  rw [← neg_sub (C.b t θ μ), ← neg_sub (C.σ t θ μ), ← neg_sub (C.h t θ μ), ← neg_sub (C.f t θ μ),
    ← neg_sub θ.1, ← neg_sub θ.2.1, ← neg_sub θ.2.2.1, ← neg_sub θ.2.2.2]
  simp only [map_neg, inner_neg_neg]

/-- **The interior monotonicity condition at equal laws.** -/
theorem mono27At_pointwise (h : Mono27At ℱ P t G β₁ β₂ C) (hw : Measurable[ℱ t] w)
    (hs : P.map w = P.map fun ω => -w ω) (hw0 : ∀ᵐ ω ∂P, w ω ≠ 0) (θ θ' : TupleH ν n m d) :
    ∃ μ : P2 (TupleH ν n m d), pairing27 G C t θ θ' μ μ
      ≤ -β₁ * (‖GX Gᵀ (θ.2.1 - θ'.2.1)‖ ^ 2 + ‖GZ Gᵀ (θ.2.2.1 - θ'.2.2.1)‖ ^ 2
          + ‖GU Gᵀ ν (θ.2.2.2 - θ'.2.2.2)‖ ^ 2) - β₂ * ‖GX G (θ.1 - θ'.1)‖ ^ 2 := by
  have hw' : Measurable w := hw.mono (ℱ.le t) le_rfl
  have hl := lawP2_signPair_neg hw' hs θ θ'
  refine ⟨lawP2 P (signPair w θ θ'), ?_⟩
  have key := (h _ (mk_mem_diagonalInputs (stronglyMeasurable_signPair hw θ θ')
    (memLp_signPair hw' θ θ')) _ (mk_mem_diagonalInputs
      (stronglyMeasurable_signPair (@Measurable.neg _ _ _ _ _ (ℱ t) _ hw) θ θ')
      (memLp_signPair hw'.neg θ θ'))).2
  dsimp only at key
  rw [show (lawP2 P (signPair (-w) θ θ')) = lawP2 P (signPair w θ θ') from hl] at key
  have hp := ae_signPair hw0 θ θ'
  have i1 : ∫ ω, pairing27 G C t (signPair w θ θ' ω) (signPair (-w) θ θ' ω)
      (lawP2 P (signPair w θ θ')) (lawP2 P (signPair w θ θ')) ∂P
      = pairing27 G C t θ θ' (lawP2 P (signPair w θ θ')) (lawP2 P (signPair w θ θ')) := by
    refine (integral_congr_ae (g := fun _ => pairing27 G C t θ θ' (lawP2 P (signPair w θ θ'))
      (lawP2 P (signPair w θ θ'))) ?_).trans (by simp)
    filter_upwards [hp] with ω h2
    rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, show signPair (-w) θ θ' ω = θ' from e2]
    · rw [e1, show signPair (-w) θ θ' ω = θ from e2, pairing27_swap]
  have i2 : ∫ ω, (‖GX Gᵀ ((signPair w θ θ' ω).2.1 - (signPair (-w) θ θ' ω).2.1)‖ ^ 2
      + ‖GZ Gᵀ ((signPair w θ θ' ω).2.2.1 - (signPair (-w) θ θ' ω).2.2.1)‖ ^ 2
      + ‖GU Gᵀ ν ((signPair w θ θ' ω).2.2.2 - (signPair (-w) θ θ' ω).2.2.2)‖ ^ 2) ∂P
      = ‖GX Gᵀ (θ.2.1 - θ'.2.1)‖ ^ 2 + ‖GZ Gᵀ (θ.2.2.1 - θ'.2.2.1)‖ ^ 2
          + ‖GU Gᵀ ν (θ.2.2.2 - θ'.2.2.2)‖ ^ 2 := by
    refine (integral_congr_ae (g := fun _ => ‖GX Gᵀ (θ.2.1 - θ'.2.1)‖ ^ 2
      + ‖GZ Gᵀ (θ.2.2.1 - θ'.2.2.1)‖ ^ 2 + ‖GU Gᵀ ν (θ.2.2.2 - θ'.2.2.2)‖ ^ 2) ?_).trans (by simp)
    filter_upwards [hp] with ω h2
    rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, show signPair (-w) θ θ' ω = θ' from e2]
    · rw [e1, show signPair (-w) θ θ' ω = θ from e2, map_sub, map_sub, map_sub, map_sub, map_sub,
        map_sub, norm_sub_rev, norm_sub_rev (GZ Gᵀ _), norm_sub_rev (GU Gᵀ ν _)]
  have i3 : ∫ ω, ‖GX G ((signPair w θ θ' ω).1 - (signPair (-w) θ θ' ω).1)‖ ^ 2 ∂P
      = ‖GX G (θ.1 - θ'.1)‖ ^ 2 := by
    refine (integral_congr_ae (g := fun _ => ‖GX G (θ.1 - θ'.1)‖ ^ 2) ?_).trans (by simp)
    filter_upwards [hp] with ω h2
    rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, show signPair (-w) θ θ' ω = θ' from e2]
    · rw [e1, show signPair (-w) θ θ' ω = θ from e2, map_sub, map_sub, norm_sub_rev]
  rwa [i1, i2, i3] at key

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The terminal Lipschitz condition at equal laws.** -/
theorem lipTerminal_pointwise (h : LipTerminal ℱ P T L C.g) (hw : Measurable[ℱ T] w)
    (hs : P.map w = P.map fun ω => -w ω) (hw0 : ∀ᵐ ω ∂P, w ω ≠ 0)
    (x x' : EuclideanSpace ℝ (Fin n)) :
    ∃ ρ : P2 (EuclideanSpace ℝ (Fin n)), ‖C.g x ρ - C.g x' ρ‖ ≤ L * ‖x - x'‖ := by
  have hw' : Measurable w := hw.mono (ℱ.le T) le_rfl
  refine ⟨lawP2 P (signPair w x x'), ?_⟩
  have key := h _ _ (stronglyMeasurable_signPair hw x x')
    (stronglyMeasurable_signPair (@Measurable.neg _ _ _ _ _ (ℱ T) _ hw) x x')
    (memLp_signPair hw' x x') (memLp_signPair hw'.neg x x')
  rw [show (lawP2 P (signPair (-w) x x')) = lawP2 P (signPair w x x') from
    lawP2_signPair_neg hw' hs x x', w2P_self] at key
  obtain ⟨ω, h1, h2⟩ := (key.and (ae_signPair hw0 x x')).exists
  rw [add_zero] at h1
  rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rwa [e1, show signPair (-w) x x' ω = x' from e2] at h1
  · rw [e1, show signPair (-w) x x' ω = x from e2] at h1
    simpa only [norm_sub_rev] using h1

/-- **The terminal monotonicity condition at equal laws.** -/
theorem monoTerminal_pointwise (h : Assumption25 ℱ P T G α β₁ β₂ C) (hw : Measurable[ℱ T] w)
    (hs : P.map w = P.map fun ω => -w ω) (hw0 : ∀ᵐ ω ∂P, w ω ≠ 0)
    (x x' : EuclideanSpace ℝ (Fin n)) :
    ∃ ρ : P2 (EuclideanSpace ℝ (Fin n)),
      α * ‖GX G (x - x')‖ ^ 2 ≤ inner ℝ (C.g x ρ - C.g x' ρ) (GX G (x - x')) := by
  have hw' : Measurable w := hw.mono (ℱ.le T) le_rfl
  refine ⟨lawP2 P (signPair w x x'), ?_⟩
  have key := (h.terminal _ _ (stronglyMeasurable_signPair hw x x')
    (stronglyMeasurable_signPair (@Measurable.neg _ _ _ _ _ (ℱ T) _ hw) x x')
    (memLp_signPair hw' x x') (memLp_signPair hw'.neg x x')).2
  rw [show (lawP2 P (signPair (-w) x x')) = lawP2 P (signPair w x x') from
    lawP2_signPair_neg hw' hs x x'] at key
  set ρ := lawP2 P (signPair w x x')
  have hp := ae_signPair hw0 x x'
  have i1 : ∫ ω, inner ℝ (C.g (signPair w x x' ω) ρ - C.g (signPair (-w) x x' ω) ρ)
      (GX G (signPair w x x' ω - signPair (-w) x x' ω)) ∂P
      = inner ℝ (C.g x ρ - C.g x' ρ) (GX G (x - x')) := by
    refine (integral_congr_ae (g := fun _ => inner ℝ (C.g x ρ - C.g x' ρ) (GX G (x - x')))
      ?_).trans (by simp)
    filter_upwards [hp] with ω h2
    rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, show signPair (-w) x x' ω = x' from e2]
    · rw [e1, show signPair (-w) x x' ω = x from e2, ← neg_sub (C.g x ρ), ← neg_sub x, map_neg,
        inner_neg_neg]
  have i2 : ∫ ω, ‖GX G (signPair w x x' ω - signPair (-w) x x' ω)‖ ^ 2 ∂P
      = ‖GX G (x - x')‖ ^ 2 := by
    refine (integral_congr_ae (g := fun _ => ‖GX G (x - x')‖ ^ 2) ?_).trans (by simp)
    filter_upwards [hp] with ω h2
    rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, show signPair (-w) x x' ω = x' from e2]
    · rw [e1, show signPair (-w) x x' ω = x from e2, map_sub, map_sub, norm_sub_rev]
  rwa [i1, i2] at key

end Conditions

end APosteriori
