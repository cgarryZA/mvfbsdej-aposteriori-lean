/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NodeHyps
import APosteriori.TimeModulus
import APosteriori.WellPosedness.Remarks.Pointwise
import MVFBSDEJ.WellPosedness.Robustness.CouplingNorm

/-!
# The nodewise conditions under coefficient time-regularity

Remark 3.2, first paragraph, of the a-posteriori paper: under the coefficient time-regularity of
Assumption 5.4 the interior conditions of Assumptions 2.3 and 2.5, imposed for almost every
`t ∈ [0, T]`, hold at every `t ∈ [0, T)`, so in particular at the grid nodes `t_i`, `i < N`, of
Convention 3.1.

Fix `t ∈ [0, T)` and two diagonal inputs `(Θ, μ), (Θ', μ')` at time `t`. The good times at which
the a.e. conditions hold have full measure in `[0, T]`, so every interval `(t, t + δ)` contains
one; approaching `t` from above keeps `Θ, Θ'` measurable for `ℱ_s`, `s ≥ t`, so `(Θ, μ)` and
`(Θ', μ')` are diagonal inputs at the good time `s` too. With `ω(τ)` the time modulus
(5.3) and `w(θ, μ) = 1 + |θ|_H + W₂(μ, δ₀)`, each coefficient difference moves by at most
`ω(s − t) (w(θ, μ) + w(θ', μ'))` from `s` to `t`:

`‖δψ(t)‖ ≤ ‖δψ(s)‖ + ω(s − t) (w(θ, μ) + w(θ', μ'))`,  `ψ ∈ {b, σ, h, f}`.

* **Lipschitz.** Along `(Θ(ω), Θ'(ω))` the weights are finite for every sample point, so the
  bound of Assumption 2.3 at `s` passes to `t` pointwise as `ω(s − t) → 0`.
* **Monotonicity.** By Cauchy–Schwarz the interior pairing moves by at most
  `ω(s − t) ‖G‖ (w(Θ, μ) + w(Θ', μ')) (|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)})`, which is integrable
  since both factors are square integrable; the right-hand side of the interior inequality of
  Assumption 2.5 does not depend on the time. The inequality in expectation at `s` passes to `t` as
  `ω(s − t) → 0`. The expectations exist by the joint Borel measurability of §2.2, a standing
  assumption of the paper's model, together with Assumption 2.3 at `t` and at `s`.

## Main statements

* `sum_norm_diagDiff_le_of_timeModulus_le`, `interiorPairing_diagDiff_le_of_timeModulus_le` —
  moving the time of the coefficient differences and of the interior pairing.
* `CoeffTimeRegular.exists_good_right` — a good time to the right of `t` with a small modulus.
* `diagonalLipschitzHAt_of_coeffTimeRegular` — Assumption 2.3, interior, at every `t ∈ [0, T)`.
* `diagonalMonotoneAt_of_coeffTimeRegular` — Assumption 2.5, interior, at every `t ∈ [0, T)`.
* `nodeHyps_of_coeffTimeRegular` — the node hypotheses of Convention 3.1 on every grid.
-/

open MeasureTheory Filter Topology MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence

namespace APosteriori
open MVFBSDEJ APosteriori

/-! ### Elementary estimates -/

section Elementary

variable {W : Type*} [SeminormedAddCommGroup W]

/-- `‖a − b‖ ≤ ‖a' − b'‖ + ‖a − a'‖ + ‖b − b'‖`. -/
theorem norm_sub_le_norm_sub_add_add (a b a' b' : W) :
    ‖a - b‖ ≤ ‖a' - b'‖ + ‖a - a'‖ + ‖b - b'‖ :=
  calc ‖a - b‖ = ‖(a' - b') + (a - a') - (b - b')‖ := by congr 1; abel
    _ ≤ ‖(a' - b') + (a - a')‖ + ‖b - b'‖ := norm_sub_le _ _
    _ ≤ ‖a' - b'‖ + ‖a - a'‖ + ‖b - b'‖ := by gcongr; exact norm_add_le _ _

/-- `‖(a − b) − (a' − b')‖ ≤ ‖a − a'‖ + ‖b − b'‖`. -/
theorem norm_sub_sub_sub_le (a b a' b' : W) : ‖(a - b) - (a' - b')‖ ≤ ‖a - a'‖ + ‖b - b'‖ :=
  calc ‖(a - b) - (a' - b')‖ = ‖(a - a') - (b - b')‖ := by congr 1; abel
    _ ≤ ‖a - a'‖ + ‖b - b'‖ := norm_sub_le _ _

/-- A bound `a ≤ b + c / (k + 1)` for every `k ∈ ℕ` gives `a ≤ b`. -/
theorem le_of_forall_le_add_mul_one_div {a b c : ℝ}
    (h : ∀ k : ℕ, a ≤ b + c * (1 / ((k : ℝ) + 1))) : a ≤ b := by
  have hlim : Tendsto (fun k : ℕ => b + c * (1 / ((k : ℝ) + 1))) atTop (𝓝 (b + c * 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim h

/-- **A property holding almost everywhere on `[0, T]` holds somewhere in every subinterval**
`(t, u) ⊆ [0, T]` with `t < u`. -/
theorem exists_mem_Ioo_of_ae_restrict {T : ℝ} {p : ℝ → Prop}
    (h : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), p s) {t u : ℝ} (ht : 0 ≤ t) (htu : t < u)
    (huT : u ≤ T) : ∃ s ∈ Set.Ioo t u, p s := by
  have hsub : Set.Ioo t u ⊆ Set.Icc (0 : ℝ) T := fun s hs => ⟨ht.trans hs.1.le, hs.2.le.trans huT⟩
  have h' : ∀ᵐ s ∂(volume.restrict (Set.Ioo t u)), p s :=
    ae_restrict_of_ae_restrict_of_subset hsub h
  haveI : (ae (volume.restrict (Set.Ioo t u))).NeBot := by
    rw [ae_restrict_neBot, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr htu)
  obtain ⟨s, hs, hps⟩ := (h'.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact ⟨s, hps, hs⟩

end Elementary

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-! ### Moving the time of the coefficient differences -/

section Shift

variable {T τ ε : ℝ} {C : Coeffs ν n m d} {t s : ℝ}

/-- **The sum of the coefficient differences at two times**: if `ω(τ) ≤ ε`, `ε ≥ 0`, then for
`s, t ∈ [0, T]` with `|t − s| ≤ τ`,
`Σ_ψ ‖ψ(t, θ, μ) − ψ(t, θ', μ')‖ ≤ Σ_ψ ‖ψ(s, θ, μ) − ψ(s, θ', μ')‖ + 4 ε (w(θ, μ) + w(θ', μ'))`,
the sums over `ψ ∈ {b, σ, h, f}` and `w` the growth weight. -/
theorem sum_norm_diagDiff_le_of_timeModulus_le (hε : 0 ≤ ε)
    (hω : timeModulus T C τ ≤ ENNReal.ofReal ε) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hts : |t - s| ≤ τ) (θ θ' : TupleH ν n m d)
    (μ μ' : P2 (TupleH ν n m d)) :
    ‖C.b t θ μ - C.b t θ' μ'‖ + ‖C.σ t θ μ - C.σ t θ' μ'‖ + ‖C.h t θ μ - C.h t θ' μ'‖
        + ‖C.f t θ μ - C.f t θ' μ'‖
      ≤ ‖C.b s θ μ - C.b s θ' μ'‖ + ‖C.σ s θ μ - C.σ s θ' μ'‖ + ‖C.h s θ μ - C.h s θ' μ'‖
        + ‖C.f s θ μ - C.f s θ' μ'‖ + 4 * ε * (growthWeight θ μ + growthWeight θ' μ') := by
  obtain ⟨hb, hσ, hh, hf⟩ := norm_sub_le_of_timeModulus_le hε hω ht hs hts θ μ
  obtain ⟨hb', hσ', hh', hf'⟩ := norm_sub_le_of_timeModulus_le hε hω ht hs hts θ' μ'
  have e₁ := norm_sub_le_norm_sub_add_add (C.b t θ μ) (C.b t θ' μ') (C.b s θ μ) (C.b s θ' μ')
  have e₂ := norm_sub_le_norm_sub_add_add (C.σ t θ μ) (C.σ t θ' μ') (C.σ s θ μ) (C.σ s θ' μ')
  have e₃ := norm_sub_le_norm_sub_add_add (C.h t θ μ) (C.h t θ' μ') (C.h s θ μ) (C.h s θ' μ')
  have e₄ := norm_sub_le_norm_sub_add_add (C.f t θ μ) (C.f t θ' μ') (C.f s θ μ) (C.f s θ' μ')
  linarith

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The interior pairing at `t` is that at `s` plus the pairing of the time increments of the
coefficient differences. -/
theorem interiorPairing_diagDiff_eq_add (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
    (t s : ℝ) (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) :
    interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C t θ θ' μ μ')
      = interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C s θ θ' μ μ')
        + interiorPairing (GX G) (GZ G) (GU G ν)
          ⟨θ.1 - θ'.1, θ.2.1 - θ'.2.1, θ.2.2.1 - θ'.2.2.1, θ.2.2.2 - θ'.2.2.2,
            (C.b t θ μ - C.b t θ' μ') - (C.b s θ μ - C.b s θ' μ'),
            (C.σ t θ μ - C.σ t θ' μ') - (C.σ s θ μ - C.σ s θ' μ'),
            (C.h t θ μ - C.h t θ' μ') - (C.h s θ μ - C.h s θ' μ'),
            (C.f t θ μ - C.f t θ' μ') - (C.f s θ μ - C.f s θ' μ')⟩ := by
  simp only [interiorPairing, diagDiff, inner_sub_left, inner_neg_left]
  ring

/-- **The interior pairing at two times**: if `ω(τ) ≤ ε`, `ε ≥ 0`, then for `s, t ∈ [0, T]` with
`|t − s| ≤ τ`, the pairing of the interior inequality of Assumption 2.5 at `t` is at most that at
`s` plus `ε ‖G‖ (w(θ, μ) + w(θ', μ')) (|δx| + |δy| + |δz|_F + ‖δu‖_{L²(ν)})`. -/
theorem interiorPairing_diagDiff_le_of_timeModulus_le (G : Matrix (Fin m) (Fin n) ℝ)
    (hε : 0 ≤ ε) (hω : timeModulus T C τ ≤ ENNReal.ofReal ε) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hts : |t - s| ≤ τ) (θ θ' : TupleH ν n m d)
    (μ μ' : P2 (TupleH ν n m d)) :
    interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C t θ θ' μ μ')
      ≤ interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C s θ θ' μ μ')
        + ε * (‖GX G‖ * ((growthWeight θ μ + growthWeight θ' μ') * tupleNorm (θ - θ'))) := by
  rw [interiorPairing_diagDiff_eq_add G C t s θ θ' μ μ']
  have habs := abs_interiorPairing_le G ν
    ⟨θ.1 - θ'.1, θ.2.1 - θ'.2.1, θ.2.2.1 - θ'.2.2.1, θ.2.2.2 - θ'.2.2.2,
      (C.b t θ μ - C.b t θ' μ') - (C.b s θ μ - C.b s θ' μ'),
      (C.σ t θ μ - C.σ t θ' μ') - (C.σ s θ μ - C.σ s θ' μ'),
      (C.h t θ μ - C.h t θ' μ') - (C.h s θ μ - C.h s θ' μ'),
      (C.f t θ μ - C.f t θ' μ') - (C.f s θ μ - C.f s θ' μ')⟩
  dsimp only at habs
  obtain ⟨hb, hσ, hh, hf⟩ := norm_sub_le_of_timeModulus_le hε hω ht hs hts θ μ
  obtain ⟨hb', hσ', hh', hf'⟩ := norm_sub_le_of_timeModulus_le hε hω ht hs hts θ' μ'
  set w := growthWeight θ μ + growthWeight θ' μ' with hw
  have k₁ : ‖(C.b t θ μ - C.b t θ' μ') - (C.b s θ μ - C.b s θ' μ')‖ ≤ ε * w :=
    (norm_sub_sub_sub_le _ _ _ _).trans (by rw [hw]; linarith)
  have k₂ : ‖(C.σ t θ μ - C.σ t θ' μ') - (C.σ s θ μ - C.σ s θ' μ')‖ ≤ ε * w :=
    (norm_sub_sub_sub_le _ _ _ _).trans (by rw [hw]; linarith)
  have k₃ : ‖(C.h t θ μ - C.h t θ' μ') - (C.h s θ μ - C.h s θ' μ')‖ ≤ ε * w :=
    (norm_sub_sub_sub_le _ _ _ _).trans (by rw [hw]; linarith)
  have k₄ : ‖(C.f t θ μ - C.f t θ' μ') - (C.f s θ μ - C.f s θ' μ')‖ ≤ ε * w :=
    (norm_sub_sub_sub_le _ _ _ _).trans (by rw [hw]; linarith)
  have m₁ := mul_le_mul_of_nonneg_right k₁ (norm_nonneg (θ.2.1 - θ'.2.1))
  have m₂ := mul_le_mul_of_nonneg_right k₂ (norm_nonneg (θ.2.2.1 - θ'.2.2.1))
  have m₃ := mul_le_mul_of_nonneg_right k₃ (norm_nonneg (θ.2.2.2 - θ'.2.2.2))
  have m₄ := mul_le_mul_of_nonneg_right k₄ (norm_nonneg (θ.1 - θ'.1))
  have htn : tupleNorm (θ - θ')
      = ‖θ.1 - θ'.1‖ + ‖θ.2.1 - θ'.2.1‖ + ‖θ.2.2.1 - θ'.2.2.1‖ + ‖θ.2.2.2 - θ'.2.2.2‖ := rfl
  have hsum : ‖(C.b t θ μ - C.b t θ' μ') - (C.b s θ μ - C.b s θ' μ')‖ * ‖θ.2.1 - θ'.2.1‖
      + ‖(C.σ t θ μ - C.σ t θ' μ') - (C.σ s θ μ - C.σ s θ' μ')‖ * ‖θ.2.2.1 - θ'.2.2.1‖
      + ‖(C.f t θ μ - C.f t θ' μ') - (C.f s θ μ - C.f s θ' μ')‖ * ‖θ.1 - θ'.1‖
      + ‖(C.h t θ μ - C.h t θ' μ') - (C.h s θ μ - C.h s θ' μ')‖ * ‖θ.2.2.2 - θ'.2.2.2‖
      ≤ ε * w * tupleNorm (θ - θ') := by
    rw [htn]
    linarith
  have hG := mul_le_mul_of_nonneg_left hsum (norm_nonneg (GX G))
  have hle := le_abs_self (interiorPairing (GX G) (GZ G) (GU G ν)
    ⟨θ.1 - θ'.1, θ.2.1 - θ'.2.1, θ.2.2.1 - θ'.2.2.1, θ.2.2.2 - θ'.2.2.2,
      (C.b t θ μ - C.b t θ' μ') - (C.b s θ μ - C.b s θ' μ'),
      (C.σ t θ μ - C.σ t θ' μ') - (C.σ s θ μ - C.σ s θ' μ'),
      (C.h t θ μ - C.h t θ' μ') - (C.h s θ μ - C.h s θ' μ'),
      (C.f t θ μ - C.f t θ' μ') - (C.f s θ μ - C.f s θ' μ')⟩)
  have heq : ‖GX G‖ * (ε * w * tupleNorm (θ - θ'))
      = ε * (‖GX G‖ * (w * tupleNorm (θ - θ'))) := by ring
  linarith

/-- **A good time to the right**: under Assumption 5.4, for a property holding for almost every
time of `[0, T]`, `t ∈ [0, T)` and `ε > 0`, there is `s ∈ (t, T]` at which the property holds and
`ω(s − t) ≤ ε`. -/
theorem CoeffTimeRegular.exists_good_right {p : ℝ → Prop} (hreg : CoeffTimeRegular T C)
    (h : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), p s) (ht : t ∈ Set.Ico (0 : ℝ) T)
    (hε : 0 < ε) : ∃ s ∈ Set.Ioc t T, p s ∧ timeModulus T C (s - t) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hsmall⟩ := hreg.exists_timeModulus_le hε
  obtain ⟨s, ⟨hts, hsu⟩, hps⟩ := exists_mem_Ioo_of_ae_restrict h ht.1
    (lt_min (by linarith) ht.2) (min_le_right (t + δ) T)
  refine ⟨s, ⟨hts, hsu.le.trans (min_le_right _ _)⟩, hps, hsmall _ (sub_pos.mpr hts) ?_⟩
  have := hsu.trans_le (min_le_left (t + δ) T)
  linarith

end Shift

/-! ### Remark 3.2, first paragraph -/

section Nodewise

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T L α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
  {C : Coeffs ν n m d} {t : ℝ}

/-- **Remark 3.2, first paragraph, Lipschitz**: under Assumption 5.4, Assumption 2.3, interior,
along the diagonal with the Hilbert-norm `W₂` holds at every `t ∈ [0, T)`. -/
theorem diagonalLipschitzHAt_of_coeffTimeRegular (hreg : CoeffTimeRegular T C)
    (hL : DiagonalLipschitzH ℱ P T L C) (ht : t ∈ Set.Ico (0 : ℝ) T) :
    DiagonalLipschitzHAt ℱ P t L C := by
  intro Θ Θ' hΘ hΘ' hΘ2 hΘ2'
  have key : ∀ k : ℕ, ∀ᵐ ω ∂P,
      ‖C.b t (Θ ω) (lawP2 P Θ) - C.b t (Θ' ω) (lawP2 P Θ')‖
          + ‖C.σ t (Θ ω) (lawP2 P Θ) - C.σ t (Θ' ω) (lawP2 P Θ')‖
          + ‖C.h t (Θ ω) (lawP2 P Θ) - C.h t (Θ' ω) (lawP2 P Θ')‖
          + ‖C.f t (Θ ω) (lawP2 P Θ) - C.f t (Θ' ω) (lawP2 P Θ')‖
        ≤ L * (tupleNorm (Θ ω - Θ' ω) + w2H (lawP2 P Θ) (lawP2 P Θ'))
          + 4 * (growthWeight (Θ ω) (lawP2 P Θ) + growthWeight (Θ' ω) (lawP2 P Θ'))
            * (1 / ((k : ℝ) + 1)) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨s, hs, hLs, hωs⟩ := hreg.exists_good_right hL ht hε
    have htI : t ∈ Set.Icc (0 : ℝ) T := Set.Ico_subset_Icc_self ht
    have hsI : s ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.trans hs.1.le, hs.2⟩
    have hts : |t - s| ≤ s - t := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1)]
    filter_upwards [hLs Θ Θ' (hΘ.mono (ℱ.mono hs.1.le)) (hΘ'.mono (ℱ.mono hs.1.le)) hΘ2 hΘ2']
      with ω hω
    have := sum_norm_diagDiff_le_of_timeModulus_le hε.le hωs htI hsI hts (Θ ω) (Θ' ω)
      (lawP2 P Θ) (lawP2 P Θ')
    linarith
  filter_upwards [ae_all_iff.mpr key] with ω hω
  exact le_of_forall_le_add_mul_one_div hω

/-- The growth weight along a square-integrable tuple is square integrable. -/
theorem memLp_growthWeight {Θ : Ω → TupleH ν n m d} (hΘ : MemLp Θ 2 P)
    (μ : P2 (TupleH ν n m d)) : MemLp (fun ω => growthWeight (Θ ω) μ) 2 P := by
  have h₁ : MemLp (fun ω => 2 * ‖Θ ω‖ + w2H μ (P2.dirac 0)) 2 P :=
    (hΘ.norm.const_mul 2).add (memLp_const _)
  have h : MemLp (fun ω => 1 + (2 * ‖Θ ω‖ + w2H μ (P2.dirac 0))) 2 P :=
    (memLp_const (1 : ℝ)).add h₁
  refine h.of_le ((continuous_growthWeight μ).comp_aestronglyMeasurable
    hΘ.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  have h0 := (growthWeight_pos (Θ ω) μ).le
  have h2 := growthWeight_le (Θ ω) μ
  have h3 := w2H_nonneg μ (P2.dirac 0)
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity)]
  linarith

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] [IsProbabilityMeasure P] in
/-- The sum of the channel norms of the difference of two square-integrable tuples is square
integrable. -/
theorem memLp_tupleNorm_sub {Θ Θ' : Ω → TupleH ν n m d} (hΘ : MemLp Θ 2 P)
    (hΘ' : MemLp Θ' 2 P) : MemLp (fun ω => tupleNorm (Θ ω - Θ' ω)) 2 P := by
  have hc : Continuous (tupleNorm : TupleH ν n m d → ℝ) := by
    unfold tupleNorm
    fun_prop
  refine ((hΘ.sub hΘ').norm.const_mul 4).of_le
    (hc.comp_aestronglyMeasurable (hΘ.aestronglyMeasurable.sub hΘ'.aestronglyMeasurable))
    (ae_of_all _ fun ω => ?_)
  have h0 : 0 ≤ tupleNorm (Θ ω - Θ' ω) := by unfold tupleNorm; positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg h0, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_norm, Pi.sub_apply]
  exact tupleNorm_le_four_mul_norm _

/-- **The interior pairing is integrable at a time of Assumption 2.3**: under the joint Borel
measurability of §2.2 and Assumption 2.3, interior, at a time `r ∈ [0, T]`, the pairing of the
interior inequality of Assumption 2.5 along two diagonal inputs at `r` is integrable. -/
theorem integrable_interiorPairing_of_diagonalLipschitzHAt (hB : CoeffBorelW2 T C) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) T) (hLr : DiagonalLipschitzHAt ℱ P r L C)
    {Θ Θ' : Ω → TupleH ν n m d} (hΘ : StronglyMeasurable[ℱ r] Θ)
    (hΘ' : StronglyMeasurable[ℱ r] Θ') (hΘ2 : MemLp Θ 2 P) (hΘ2' : MemLp Θ' 2 P) :
    Integrable (fun ω => interiorPairing (GX G) (GZ G) (GU G ν)
      (diagDiff C r (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ'))) P := by
  have hB' := hB.toCoeffBorel
  have ha := hΘ2.aestronglyMeasurable
  have ha' := hΘ2'.aestronglyMeasurable
  exact integrable_interiorPairing_of_ae_le (w2H_nonneg _ _) hΘ2 hΘ2'
    (aestronglyMeasurable_interiorPairing_diagDiff G C r _ _ ha ha'
      (aestronglyMeasurable_sub_of_cutoff hB'.b_meas hr ha.aemeasurable ha'.aemeasurable _ _)
      (aestronglyMeasurable_sub_of_cutoff hB'.σ_meas hr ha.aemeasurable ha'.aemeasurable _ _)
      (aestronglyMeasurable_sub_of_cutoff hB'.h_meas hr ha.aemeasurable ha'.aemeasurable _ _)
      (aestronglyMeasurable_sub_of_cutoff hB'.f_meas hr ha.aemeasurable ha'.aemeasurable _ _))
    (hLr Θ Θ' hΘ hΘ' hΘ2 hΘ2')

/-- **Remark 3.2, first paragraph, monotonicity**: under the joint Borel measurability of §2.2,
Assumption 5.4, and Assumptions 2.3 and 2.5, interior, along the diagonal, the interior inequality
of Assumption 2.5 holds at every `t ∈ [0, T)`. -/
theorem diagonalMonotoneAt_of_coeffTimeRegular (hB : CoeffBorelW2 T C)
    (hreg : CoeffTimeRegular T C) (hL : DiagonalLipschitzH ℱ P T L C)
    (hM : DiagonalMonotone ℱ P T G β₁ β₂ C) (ht : t ∈ Set.Ico (0 : ℝ) T) :
    DiagonalMonotoneAt ℱ P t G β₁ β₂ C := by
  intro Θ Θ' hΘ hΘ' hΘ2 hΘ2'
  have htI : t ∈ Set.Icc (0 : ℝ) T := Set.Ico_subset_Icc_self ht
  have hint_t := integrable_interiorPairing_of_diagonalLipschitzHAt (G := G) hB htI
    (diagonalLipschitzHAt_of_coeffTimeRegular hreg hL ht) hΘ hΘ' hΘ2 hΘ2'
  set g : Ω → ℝ := fun ω => ‖GX G‖ * ((growthWeight (Θ ω) (lawP2 P Θ)
    + growthWeight (Θ' ω) (lawP2 P Θ')) * tupleNorm (Θ ω - Θ' ω)) with hg_def
  have hg : Integrable g P := by
    have hW := (memLp_growthWeight hΘ2 (lawP2 P Θ)).add (memLp_growthWeight hΘ2' (lawP2 P Θ'))
    exact (hW.integrable_mul (memLp_tupleNorm_sub hΘ2 hΘ2')).const_mul ‖GX G‖
  have key : ∀ k : ℕ, ∫ ω, interiorPairing (GX G) (GZ G) (GU G ν)
        (diagDiff C t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) ∂P
      ≤ ∫ ω, dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
          (diagDiff C t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) ∂P
        + (∫ ω, g ω ∂P) * (1 / ((k : ℝ) + 1)) := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1) with hε_def
    have hε : 0 < ε := by positivity
    obtain ⟨s, hs, ⟨hLs, hMs⟩, hωs⟩ := hreg.exists_good_right (hL.and hM) ht hε
    have hsI : s ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.trans hs.1.le, hs.2⟩
    have hts : |t - s| ≤ s - t := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1)]
    have hΘs := hΘ.mono (ℱ.mono hs.1.le)
    have hΘs' := hΘ'.mono (ℱ.mono hs.1.le)
    have hint_s := integrable_interiorPairing_of_diagonalLipschitzHAt (G := G) hB hsI hLs hΘs
      hΘs' hΘ2 hΘ2'
    have hpt : ∀ ω, interiorPairing (GX G) (GZ G) (GU G ν)
          (diagDiff C t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ'))
        ≤ interiorPairing (GX G) (GZ G) (GU G ν)
            (diagDiff C s (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) + ε * g ω := fun ω =>
      interiorPairing_diagDiff_le_of_timeModulus_le G hε.le hωs htI hsI hts (Θ ω) (Θ' ω)
        (lawP2 P Θ) (lawP2 P Θ')
    have hMs' := hMs Θ Θ' hΘs hΘs' hΘ2 hΘ2'
    have hdiss : (fun ω => dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
          (diagDiff C s (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')))
        = fun ω => dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
          (diagDiff C t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) := rfl
    rw [hdiss] at hMs'
    calc ∫ ω, interiorPairing (GX G) (GZ G) (GU G ν)
          (diagDiff C t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) ∂P
        ≤ ∫ ω, (interiorPairing (GX G) (GZ G) (GU G ν)
            (diagDiff C s (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) + ε * g ω) ∂P :=
          integral_mono hint_t (hint_s.add (hg.const_mul ε)) hpt
      _ = ∫ ω, interiorPairing (GX G) (GZ G) (GU G ν)
            (diagDiff C s (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) ∂P
          + ε * ∫ ω, g ω ∂P := by
          rw [integral_add hint_s (hg.const_mul ε), integral_const_mul]
      _ ≤ _ := by
          have : ε * ∫ ω, g ω ∂P = (∫ ω, g ω ∂P) * ε := mul_comm _ _
          linarith
  exact le_of_forall_le_add_mul_one_div key

/-- **Remark 3.2, first paragraph**: under the joint Borel measurability of §2.2 and Assumption 5.4,
the interior conditions of Assumptions 2.3 and 2.5, imposed for almost every `t ∈ [0, T]`, hold at
every `t ∈ [0, T)`. -/
theorem forall_Ico_of_coeffTimeRegular (hB : CoeffBorelW2 T C) (hreg : CoeffTimeRegular T C)
    (hL : DiagonalLipschitzH ℱ P T L C) (hM : DiagonalMonotone ℱ P T G β₁ β₂ C) :
    ∀ t ∈ Set.Ico (0 : ℝ) T,
      DiagonalLipschitzHAt ℱ P t L C ∧ DiagonalMonotoneAt ℱ P t G β₁ β₂ C := fun _ ht =>
  ⟨diagonalLipschitzHAt_of_coeffTimeRegular hreg hL ht,
    diagonalMonotoneAt_of_coeffTimeRegular hB hreg hL hM ht⟩

/-- **Convention 3.1 under Assumption 5.4**: for `T > 0`, under the joint Borel measurability
the joint Borel measurability of §2.2, Assumption 5.4, and Assumptions 2.3 and 2.5 — interior along
the diagonal and terminal — the node hypotheses hold for the uniform grid with any number `N` of
steps, with the same constants. -/
theorem nodeHyps_of_coeffTimeRegular (hT : 0 < T) (hB : CoeffBorelW2 T C)
    (hreg : CoeffTimeRegular T C) (hL : DiagonalLipschitzH ℱ P T L C)
    (hLT : TerminalLipschitz ℱ P T L C.g) (hM : DiagonalMonotone ℱ P T G β₁ β₂ C)
    (hMT : TerminalMonotone ℱ P T G α C.g) (N : ℕ) : NodeHyps ℱ P T N G L α β₁ β₂ C :=
  NodeHyps.of_forall_Ico hT (fun _ ht => (forall_Ico_of_coeffTimeRegular hB hreg hL hM _ ht).1)
    (fun _ ht => (forall_Ico_of_coeffTimeRegular hB hreg hL hM _ ht).2) hLT hMT N

end Nodewise

end APosteriori
