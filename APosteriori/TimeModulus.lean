/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.System.DiagonalLipschitzH
import APosteriori.WellPosedness.System.Tuple

/-!
# The coefficient time modulus of Assumption 5.4

Assumption 5.4 of the a-posteriori paper asks the common growth-weighted time modulus of the
interior coefficients `b, σ, h, f`,

`ω(τ) = max_{ψ ∈ {b, σ, h, f}} sup_{|t − s| ≤ τ} sup_{θ ∈ H, μ ∈ P₂(H)}
  ‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ / (1 + |θ| + W₂(μ, δ₀))`,   (5.3)

to vanish as `τ → 0`. The coefficients are defined on `[0, T]`, so `s` and `t` range over
`[0, T]`. Here `|θ|` is the Hilbert norm `(|x|² + |y|² + |z|²_F + ‖u‖²_{L²(ν)})^{1/2}` of the tuple
space, `W₂` is the 2-Wasserstein distance `w2H` of that norm, and each coefficient is normed in
its own space: the Euclidean norm for `b` and `f`, the Frobenius norm for `σ` and the norm of
`L²(ν; ℝⁿ)` for `h`, whose values `Coeffs` stores as elements of `L²(ν; ℝⁿ)`. The modulus takes
values in `[0, ∞]`, the supremum being unbounded in general.

## Main definitions

* `growthWeight` — the weight `1 + |θ|_H + W₂(μ, δ₀)`.
* `coeffModulus` — the growth-weighted time modulus of one coefficient.
* `timeModulus` — the common modulus `ω(τ)` of (5.3).
* `CoeffTimeRegular` — Assumption 5.4: `ω(τ) → 0` as `τ → 0⁺`.

## Main statements

* `one_le_growthWeight`, `growthWeight_pos`, `growthWeight_le`, `continuous_growthWeight` — the
  weight is at least `1`, of linear growth and continuous in the point.
* `le_coeffModulus`, `coeffModulus_le_timeModulus_b` (and `σ`, `h`, `f`) — the quotients lie
  below the modulus.
* `norm_sub_le_of_coeffModulus_le`, `norm_sub_le_of_timeModulus_le` — a bound `ω(τ) ≤ ε` gives
  `‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ ≤ ε (1 + |θ|_H + W₂(μ, δ₀))` for `|t − s| ≤ τ`.
* `CoeffTimeRegular.exists_timeModulus_le` — under Assumption 5.4, `ω(τ) ≤ ε` for all small
  `τ > 0`.
-/

open MeasureTheory Filter Topology MVFBSDEJ.Law MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System
open scoped ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- The growth weight `1 + |θ|_H + W₂(μ, δ₀)` of a point `θ` of the tuple space and a law `μ` of
finite second moment on it, with `|θ|_H` the Hilbert norm and `W₂` its 2-Wasserstein distance. -/
noncomputable def growthWeight (θ : TupleH ν n m d) (μ : P2 (TupleH ν n m d)) : ℝ :=
  1 + ‖toL2 θ‖ + w2H μ (P2.dirac 0)

/-- The growth weight is at least `1`. -/
theorem one_le_growthWeight (θ : TupleH ν n m d) (μ : P2 (TupleH ν n m d)) :
    1 ≤ growthWeight θ μ := by
  have h1 := norm_nonneg (toL2 θ)
  have h2 := w2H_nonneg μ (P2.dirac 0)
  unfold growthWeight
  linarith

/-- The growth weight is positive. -/
theorem growthWeight_pos (θ : TupleH ν n m d) (μ : P2 (TupleH ν n m d)) :
    0 < growthWeight θ μ :=
  zero_lt_one.trans_le (one_le_growthWeight θ μ)

/-- The growth weight is at most `1 + 2 ‖θ‖ + W₂(μ, δ₀)`, with `‖θ‖` the maximum of the channel
norms. -/
theorem growthWeight_le (θ : TupleH ν n m d) (μ : P2 (TupleH ν n m d)) :
    growthWeight θ μ ≤ 1 + 2 * ‖θ‖ + w2H μ (P2.dirac 0) := by
  have := norm_toL2_le θ
  unfold growthWeight
  linarith

/-- The growth weight is continuous in the point of the tuple space. -/
theorem continuous_growthWeight (μ : P2 (TupleH ν n m d)) :
    Continuous fun θ : TupleH ν n m d => growthWeight θ μ := by
  unfold growthWeight
  exact (continuous_const.add continuous_toL2.norm).add continuous_const

/-- **The growth-weighted time modulus of one coefficient** `ψ` on `[0, T]`: the supremum over
`s, t ∈ [0, T]` with `|t − s| ≤ τ`, over `θ ∈ H` and over `μ ∈ P₂(H)` of
`‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ / (1 + |θ|_H + W₂(μ, δ₀))`. -/
noncomputable def coeffModulus {W : Type*} [NormedAddCommGroup W] (T : ℝ)
    (ψ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → W) (τ : ℝ) : ℝ≥0∞ :=
  ⨆ (t ∈ Set.Icc (0 : ℝ) T) (s ∈ Set.Icc (0 : ℝ) T) (_ : |t - s| ≤ τ) (θ : TupleH ν n m d)
    (μ : P2 (TupleH ν n m d)), ENNReal.ofReal (‖ψ t θ μ - ψ s θ μ‖ / growthWeight θ μ)

/-- **The coefficient time modulus**: the maximum over `ψ ∈ {b, σ, h, f}` of the
growth-weighted time modulus of `ψ` on `[0, T]`,
`ω(τ) = max_ψ sup_{s, t ∈ [0, T], |t − s| ≤ τ} sup_{θ, μ}
  ‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ / (1 + |θ|_H + W₂(μ, δ₀))`,
each coefficient normed in its own space. -/
noncomputable def timeModulus (T : ℝ) (C : Coeffs ν n m d) (τ : ℝ) : ℝ≥0∞ :=
  max (max (coeffModulus T C.b τ) (coeffModulus T C.σ τ))
    (max (coeffModulus T C.h τ) (coeffModulus T C.f τ))

/-- **Assumption 5.4, coefficient time-regularity**: the coefficient time modulus `ω(τ)` vanishes
as `τ → 0⁺`. -/
def CoeffTimeRegular (T : ℝ) (C : Coeffs ν n m d) : Prop :=
  Tendsto (timeModulus T C) (𝓝[>] 0) (𝓝 0)

section Modulus

variable {W : Type*} [NormedAddCommGroup W] {T τ : ℝ}
  {ψ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → W}

/-- Each quotient `‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ / (1 + |θ|_H + W₂(μ, δ₀))` with `s, t ∈ [0, T]` and
`|t − s| ≤ τ` lies below the modulus of `ψ` at `τ`. -/
theorem le_coeffModulus {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hts : |t - s| ≤ τ) (θ : TupleH ν n m d) (μ : P2 (TupleH ν n m d)) :
    ENNReal.ofReal (‖ψ t θ μ - ψ s θ μ‖ / growthWeight θ μ) ≤ coeffModulus T ψ τ :=
  le_iSup₂_of_le t ht <| le_iSup₂_of_le s hs <| le_iSup_of_le hts <| le_iSup₂_of_le θ μ le_rfl

/-- **A bound on the modulus of one coefficient bounds its time increments**: if the modulus of
`ψ` at `τ` is at most `ε ≥ 0`, then `‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ ≤ ε (1 + |θ|_H + W₂(μ, δ₀))` for
`s, t ∈ [0, T]` with `|t − s| ≤ τ`. -/
theorem norm_sub_le_of_coeffModulus_le {ε : ℝ} (hε : 0 ≤ ε)
    (hω : coeffModulus T ψ τ ≤ ENNReal.ofReal ε) {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hts : |t - s| ≤ τ) (θ : TupleH ν n m d)
    (μ : P2 (TupleH ν n m d)) : ‖ψ t θ μ - ψ s θ μ‖ ≤ ε * growthWeight θ μ := by
  have h := (le_coeffModulus ht hs hts θ μ).trans hω
  rw [ENNReal.ofReal_le_ofReal_iff hε, div_le_iff₀ (growthWeight_pos θ μ)] at h
  exact h

end Modulus

variable {T τ : ℝ} {C : Coeffs ν n m d}

/-- The modulus of the drift lies below the common modulus. -/
theorem coeffModulus_le_timeModulus_b : coeffModulus T C.b τ ≤ timeModulus T C τ :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- The modulus of the diffusion lies below the common modulus. -/
theorem coeffModulus_le_timeModulus_σ : coeffModulus T C.σ τ ≤ timeModulus T C τ :=
  (le_max_right _ _).trans (le_max_left _ _)

/-- The modulus of the jump coefficient lies below the common modulus. -/
theorem coeffModulus_le_timeModulus_h : coeffModulus T C.h τ ≤ timeModulus T C τ :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- The modulus of the driver lies below the common modulus. -/
theorem coeffModulus_le_timeModulus_f : coeffModulus T C.f τ ≤ timeModulus T C τ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- The common modulus is at most any bound of the four moduli of the coefficients. -/
theorem timeModulus_le {c : ℝ≥0∞} (hb : coeffModulus T C.b τ ≤ c)
    (hσ : coeffModulus T C.σ τ ≤ c) (hh : coeffModulus T C.h τ ≤ c)
    (hf : coeffModulus T C.f τ ≤ c) : timeModulus T C τ ≤ c :=
  max_le (max_le hb hσ) (max_le hh hf)

/-- **A bound on the coefficient time modulus bounds the time increments of the coefficients**:
if `ω(τ) ≤ ε` with `ε ≥ 0`, then for `s, t ∈ [0, T]` with `|t − s| ≤ τ`, every `θ ∈ H` and
`μ ∈ P₂(H)`, each of `‖ψ(t, θ, μ) − ψ(s, θ, μ)‖`, `ψ ∈ {b, σ, h, f}`, is at most
`ε (1 + |θ|_H + W₂(μ, δ₀))`. -/
theorem norm_sub_le_of_timeModulus_le {ε : ℝ} (hε : 0 ≤ ε)
    (hω : timeModulus T C τ ≤ ENNReal.ofReal ε) {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hts : |t - s| ≤ τ) (θ : TupleH ν n m d)
    (μ : P2 (TupleH ν n m d)) :
    ‖C.b t θ μ - C.b s θ μ‖ ≤ ε * growthWeight θ μ
      ∧ ‖C.σ t θ μ - C.σ s θ μ‖ ≤ ε * growthWeight θ μ
      ∧ ‖C.h t θ μ - C.h s θ μ‖ ≤ ε * growthWeight θ μ
      ∧ ‖C.f t θ μ - C.f s θ μ‖ ≤ ε * growthWeight θ μ :=
  ⟨norm_sub_le_of_coeffModulus_le hε (coeffModulus_le_timeModulus_b.trans hω) ht hs hts θ μ,
    norm_sub_le_of_coeffModulus_le hε (coeffModulus_le_timeModulus_σ.trans hω) ht hs hts θ μ,
    norm_sub_le_of_coeffModulus_le hε (coeffModulus_le_timeModulus_h.trans hω) ht hs hts θ μ,
    norm_sub_le_of_coeffModulus_le hε (coeffModulus_le_timeModulus_f.trans hω) ht hs hts θ μ⟩

/-- **Under Assumption 5.4 the modulus is small at small positive `τ`**: for every `ε > 0` there
is `δ > 0` with `ω(τ) ≤ ε` for all `τ ∈ (0, δ)`. -/
theorem CoeffTimeRegular.exists_timeModulus_le (h : CoeffTimeRegular T C) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ τ, 0 < τ → τ < δ → timeModulus T C τ ≤ ENNReal.ofReal ε := by
  have h1 : timeModulus T C ⁻¹' Set.Iio (ENNReal.ofReal ε) ∈ 𝓝[>] (0 : ℝ) :=
    h (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h1
  exact ⟨δ, hδ, fun τ h0 hδ' => (hsub ⟨h0, hδ'⟩).le⟩

end APosteriori
