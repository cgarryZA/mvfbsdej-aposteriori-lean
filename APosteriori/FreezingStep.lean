/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.TimeModulus
import APosteriori.CellAverage
import APosteriori.WellPosedness.System.BridgeLipH
import MVFBSDEJ.WellPosedness.Existence.OriginBound
import APosteriori.WellPosedness.Stability.ForcingYoung

/-!
# The coefficient-freezing defect at one time

Freezing the coefficients `ψ ∈ {b, σ, f, h}` at a time `t` and a diagonal input `(Θ', μ')`
while the running input is `(Θ, μ)` at a time `s` leaves the defect
`ψ(s, Θ, μ) − ψ(t, Θ', μ')`. It splits as

`ψ(s, Θ, μ) − ψ(t, Θ', μ') = [ψ(s, Θ, μ) − ψ(s, Θ', μ')] + [ψ(s, Θ', μ') − ψ(t, Θ', μ')]`.

The first bracket compares two inputs at the single time `s`, so Assumption 2.3 at time `s`
applies when both are diagonal inputs at `s`; with the coupling bound of Lemma 2.6,
`W₂(μ, μ')² ≤ 𝔼|Θ − Θ'|²_H`, its squares sum to at most `10 L² 𝔼|Θ − Θ'|²_H` in expectation. The
second bracket moves the time at the fixed input `(Θ', μ')`; a bound `ε` of the growth-weighted
time modulus gives `|ψ(s, θ, μ) − ψ(t, θ, μ)| ≤ ε (1 + |θ|_H + W₂(μ, δ₀))`, and
`W₂(μ', δ₀)² ≤ 𝔼|Θ'|²_H` bounds the expected squared weight by `3 (1 + 2 𝔼|Θ'|²_H)`. With
`|x + y|² ≤ 2 |x|² + 2 |y|²`,

`𝔼 ∑_ψ |ψ(s, Θ, μ) − ψ(t, Θ', μ')|² ≤ 20 L² 𝔼|Θ − Θ'|²_H + 24 ε² (1 + 2 𝔼|Θ'|²_H)`.

Only the first bracket uses Assumption 2.3, and it uses it at one time; the time is moved only
at a fixed input.

## Main definitions

* `freezeSqAt` — the squared freezing defect `∑_ψ |ψ(s, θ, μ) − ψ(t, θ', μ')|²`.

## Main statements

* `enorm_sub_le_coeffModulus_mul` — the time increment of a coefficient against its modulus.
* `sq_growthWeight_le` — `(1 + |θ|_H + W₂(μ, δ₀))² ≤ 3 (1 + |θ|²_H + W₂(μ, δ₀)²)`.
* `lintegral_ofReal_sq_growthWeight_le` — the expected squared weight at a diagonal input.
* `freezeSqAt_le` — the pointwise split of the defect.
* `lintegral_freezeSqAt_le` — the expected defect at one time.
-/

open MeasureTheory Filter MVFBSDEJ.Law MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
open scoped ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-! ### The time increment against the modulus -/

section Modulus

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **The time increment of a coefficient against its modulus**: for `s, t ∈ [0, T]` with
`|t − s| ≤ τ`, `|ψ(t, θ, μ) − ψ(s, θ, μ)| ≤ ω_ψ(τ) (1 + |θ|_H + W₂(μ, δ₀))`, in `[0, ∞]`. -/
theorem enorm_sub_le_coeffModulus_mul {W : Type*} [NormedAddCommGroup W] {T τ : ℝ}
    {ψ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → W} {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hs : s ∈ Set.Icc (0 : ℝ) T) (hts : |t - s| ≤ τ)
    (θ : TupleH ν n m d) (μ : P2 (TupleH ν n m d)) :
    ‖ψ t θ μ - ψ s θ μ‖ₑ ≤ coeffModulus T ψ τ * ENNReal.ofReal (growthWeight θ μ) := by
  have h := le_coeffModulus (ψ := ψ) ht hs hts θ μ
  have hg := growthWeight_pos θ μ
  calc ‖ψ t θ μ - ψ s θ μ‖ₑ
      = ENNReal.ofReal (‖ψ t θ μ - ψ s θ μ‖ / growthWeight θ μ)
          * ENNReal.ofReal (growthWeight θ μ) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) hg.le), div_mul_cancel₀ _ hg.ne',
          ofReal_norm]
    _ ≤ _ := mul_le_mul_left h _

/-- **The time increments of the four coefficients against the common modulus**: for
`s, t ∈ [0, T]` with `|t − s| ≤ τ`, each of `|ψ(t, θ, μ) − ψ(s, θ, μ)|`, `ψ ∈ {b, σ, h, f}`, is
at most `ω(τ) (1 + |θ|_H + W₂(μ, δ₀))`. -/
theorem enorm_sub_le_timeModulus_mul {T τ : ℝ} {C : Coeffs ν n m d} {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hs : s ∈ Set.Icc (0 : ℝ) T) (hts : |t - s| ≤ τ)
    (θ : TupleH ν n m d) (μ : P2 (TupleH ν n m d)) :
    ‖C.b t θ μ - C.b s θ μ‖ₑ ≤ timeModulus T C τ * ENNReal.ofReal (growthWeight θ μ)
      ∧ ‖C.σ t θ μ - C.σ s θ μ‖ₑ ≤ timeModulus T C τ * ENNReal.ofReal (growthWeight θ μ)
      ∧ ‖C.h t θ μ - C.h s θ μ‖ₑ ≤ timeModulus T C τ * ENNReal.ofReal (growthWeight θ μ)
      ∧ ‖C.f t θ μ - C.f s θ μ‖ₑ ≤ timeModulus T C τ * ENNReal.ofReal (growthWeight θ μ) :=
  ⟨(enorm_sub_le_coeffModulus_mul ht hs hts θ μ).trans
      (mul_le_mul_left coeffModulus_le_timeModulus_b _),
    (enorm_sub_le_coeffModulus_mul ht hs hts θ μ).trans
      (mul_le_mul_left coeffModulus_le_timeModulus_σ _),
    (enorm_sub_le_coeffModulus_mul ht hs hts θ μ).trans
      (mul_le_mul_left coeffModulus_le_timeModulus_h _),
    (enorm_sub_le_coeffModulus_mul ht hs hts θ μ).trans
      (mul_le_mul_left coeffModulus_le_timeModulus_f _)⟩

end Modulus

/-! ### The growth weight at a diagonal input -/

section Weight

/-- The sum of the squared channel norms is continuous on the tuple space. -/
theorem continuous_channelSq : Continuous fun θ : TupleH ν n m d => channelSq θ := by
  simp_rw [← norm_toL2_sq]
  exact continuous_toL2.norm.pow 2

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- `(1 + |θ|_H + W₂(μ, δ₀))² ≤ 3 (1 + |θ|²_H + W₂(μ, δ₀)²)`. -/
theorem sq_growthWeight_le (θ : TupleH ν n m d) (μ : P2 (TupleH ν n m d)) :
    growthWeight θ μ ^ 2 ≤ 3 * (1 + channelSq θ + w2H μ (P2.dirac 0) ^ 2) := by
  rw [← norm_toL2_sq, growthWeight]
  nlinarith [sq_nonneg (1 - ‖toL2 θ‖), sq_nonneg (1 - w2H μ (P2.dirac 0)),
    sq_nonneg (‖toL2 θ‖ - w2H μ (P2.dirac 0))]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The expected squared growth weight at a diagonal input**: for square-integrable `Θ` with
law `μ`, `𝔼 (1 + |Θ|_H + W₂(μ, δ₀))² ≤ 3 (1 + 2 𝔼|Θ|²_H)`. -/
theorem lintegral_ofReal_sq_growthWeight_le {Θ : Ω → TupleH ν n m d} (hΘ : MemLp Θ 2 P) :
    ∫⁻ ω, ENNReal.ofReal (growthWeight (Θ ω) (lawP2 P Θ) ^ 2) ∂P
      ≤ 3 * (1 + 2 * ∫⁻ ω, ENNReal.ofReal (channelSq (Θ ω)) ∂P) := by
  have hW : ENNReal.ofReal (w2H (lawP2 P Θ) (P2.dirac 0) ^ 2)
      ≤ ∫⁻ ω, ENNReal.ofReal (channelSq (Θ ω)) ∂P := by
    have h := ofReal_w2H_lawP2_sq_le hΘ (memLp_const (0 : TupleH ν n m d))
    rw [lawP2_const_zero] at h
    simpa only [sub_zero] using h
  calc ∫⁻ ω, ENNReal.ofReal (growthWeight (Θ ω) (lawP2 P Θ) ^ 2) ∂P
      ≤ ∫⁻ ω, 3 * (1 + ENNReal.ofReal (channelSq (Θ ω))
          + ENNReal.ofReal (w2H (lawP2 P Θ) (P2.dirac 0) ^ 2)) ∂P := by
        refine lintegral_mono fun ω => ?_
        refine (ENNReal.ofReal_le_ofReal (sq_growthWeight_le (Θ ω) (lawP2 P Θ))).trans
          (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add
          (add_nonneg zero_le_one (channelSq_nonneg _)) (by positivity),
          ENNReal.ofReal_add zero_le_one (channelSq_nonneg _),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    _ = 3 * (1 + ∫⁻ ω, ENNReal.ofReal (channelSq (Θ ω)) ∂P
          + ENNReal.ofReal (w2H (lawP2 P Θ) (P2.dirac 0) ^ 2)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ measurable_const,
          lintegral_add_left measurable_const, lintegral_const, lintegral_const, measure_univ,
          mul_one, mul_one]
    _ ≤ 3 * (1 + 2 * ∫⁻ ω, ENNReal.ofReal (channelSq (Θ ω)) ∂P) := by
        rw [two_mul, ← add_assoc]
        gcongr

end Weight

/-! ### The defect at one time -/

section OneTime

/-- **The squared freezing defect** `∑_ψ |ψ(s, θ, μ) − ψ(t, θ', μ')|²` of the four coefficients
`ψ ∈ {b, σ, f, h}`, with the running input `(θ, μ)` at time `s` and the frozen input
`(θ', μ')` at time `t`. -/
noncomputable def freezeSqAt (C : Coeffs ν n m d) (s t : ℝ) (θ θ' : TupleH ν n m d)
    (μ μ' : P2 (TupleH ν n m d)) : ℝ≥0∞ :=
  ‖C.b s θ μ - C.b t θ' μ'‖ₑ ^ 2 + ‖C.σ s θ μ - C.σ t θ' μ'‖ₑ ^ 2
    + ‖C.f s θ μ - C.f t θ' μ'‖ₑ ^ 2 + ‖C.h s θ μ - C.h t θ' μ'‖ₑ ^ 2

/-- The arithmetic of the pointwise split: four squared defects, each at most twice a
Lipschitz part plus twice a time part, sum to at most twice the Lipschitz sum plus eight times
the common bound of the time parts. -/
theorem freeze_split_arith {c₁ c₂ c₃ c₄ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ K e : ℝ≥0∞}
    (h₁ : c₁ ≤ 2 * a₁ + 2 * b₁) (h₂ : c₂ ≤ 2 * a₂ + 2 * b₂) (h₃ : c₃ ≤ 2 * a₃ + 2 * b₃)
    (h₄ : c₄ ≤ 2 * a₄ + 2 * b₄) (hA : a₁ + a₂ + a₄ + a₃ ≤ K) (hb₁ : b₁ ≤ e) (hb₂ : b₂ ≤ e)
    (hb₃ : b₃ ≤ e) (hb₄ : b₄ ≤ e) : c₁ + c₂ + c₃ + c₄ ≤ 2 * K + 8 * e :=
  calc c₁ + c₂ + c₃ + c₄
      ≤ (2 * a₁ + 2 * b₁) + (2 * a₂ + 2 * b₂) + (2 * a₃ + 2 * b₃) + (2 * a₄ + 2 * b₄) := by
        gcongr
    _ = 2 * (a₁ + a₂ + a₄ + a₃) + 2 * (b₁ + b₂ + b₃ + b₄) := by ring
    _ ≤ 2 * K + 2 * (e + e + e + e) := by gcongr
    _ = 2 * K + 8 * e := by ring

/-- `‖p − r‖² ≤ 2 ‖p − q‖² + 2 ‖q − r‖²`. -/
theorem enorm_sub_sq_le_two_mul_add {V : Type*} [NormedAddCommGroup V] (p q r : V) :
    ‖p - r‖ₑ ^ 2 ≤ 2 * ‖p - q‖ₑ ^ 2 + 2 * ‖q - r‖ₑ ^ 2 := by
  have := enorm_add_sq_le (p - q) (q - r)
  rwa [sub_add_sub_cancel] at this

/-- **The pointwise split of the freezing defect.** If the input differences at the single time
`s` obey `|δb| + |δσ|_F + ‖δh‖ + |δf| ≤ L (x + w)`, and each time increment at the frozen input
is at most `ε` times the weight `ϖ`, then the squared defect is at most
`4 L² (x² + w²) + 8 ε² ϖ²`. -/
theorem freezeSqAt_le {C : Coeffs ν n m d} {s t L x w : ℝ} {ε ϖ : ℝ≥0∞}
    {θ θ' : TupleH ν n m d} {μ μ' : P2 (TupleH ν n m d)}
    (hLip : ‖C.b s θ μ - C.b s θ' μ'‖ + ‖C.σ s θ μ - C.σ s θ' μ'‖ + ‖C.h s θ μ - C.h s θ' μ'‖
      + ‖C.f s θ μ - C.f s θ' μ'‖ ≤ L * (x + w))
    (hb : ‖C.b s θ' μ' - C.b t θ' μ'‖ₑ ≤ ε * ϖ) (hσ : ‖C.σ s θ' μ' - C.σ t θ' μ'‖ₑ ≤ ε * ϖ)
    (hh : ‖C.h s θ' μ' - C.h t θ' μ'‖ₑ ≤ ε * ϖ) (hf : ‖C.f s θ' μ' - C.f t θ' μ'‖ₑ ≤ ε * ϖ) :
    freezeSqAt C s t θ θ' μ μ'
      ≤ 2 * (ENNReal.ofReal (2 * L ^ 2) * (ENNReal.ofReal (x ^ 2) + ENNReal.ofReal (w ^ 2)))
        + 8 * (ε ^ 2 * ϖ ^ 2) := by
  have sq : ∀ {a : ℝ≥0∞}, a ≤ ε * ϖ → a ^ 2 ≤ ε ^ 2 * ϖ ^ 2 := fun h => by
    rw [← mul_pow]; exact pow_le_pow_left' h 2
  exact freeze_split_arith (enorm_sub_sq_le_two_mul_add _ (C.b s θ' μ') _)
    (enorm_sub_sq_le_two_mul_add _ (C.σ s θ' μ') _) (enorm_sub_sq_le_two_mul_add _ (C.f s θ' μ') _)
    (enorm_sub_sq_le_two_mul_add _ (C.h s θ' μ') _) (enorm_sq_add_le_of_le_mul_add _ _ _ _ hLip)
    (sq hb) (sq hσ) (sq hf) (sq hh)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **The expected freezing defect at one time.** Let `Θ, Θ'` be square integrable with laws
`μ, μ'`. If, almost surely, Assumption 2.3 at time `s` bounds the input differences between
`(Θ, μ)` and `(Θ', μ')`, and the time increments between `s` and `t` of the four coefficients
are at most `ε` times the growth weight at every point and law, then
`𝔼 ∑_ψ |ψ(s, Θ, μ) − ψ(t, Θ', μ')|² ≤ 20 L² 𝔼|Θ − Θ'|²_H + 24 ε² (1 + 2 𝔼|Θ'|²_H)`. -/
theorem lintegral_freezeSqAt_le {C : Coeffs ν n m d} {s t L : ℝ} {ε : ℝ≥0∞}
    {Θ Θ' : Ω → TupleH ν n m d} (hΘ : MemLp Θ 2 P) (hΘ' : MemLp Θ' 2 P)
    (hLip : ∀ᵐ ω ∂P, ‖C.b s (Θ ω) (lawP2 P Θ) - C.b s (Θ' ω) (lawP2 P Θ')‖
        + ‖C.σ s (Θ ω) (lawP2 P Θ) - C.σ s (Θ' ω) (lawP2 P Θ')‖
        + ‖C.h s (Θ ω) (lawP2 P Θ) - C.h s (Θ' ω) (lawP2 P Θ')‖
        + ‖C.f s (Θ ω) (lawP2 P Θ) - C.f s (Θ' ω) (lawP2 P Θ')‖
      ≤ L * (tupleNorm (Θ ω - Θ' ω) + w2H (lawP2 P Θ) (lawP2 P Θ')))
    (hmod : ∀ θ μ, ‖C.b s θ μ - C.b t θ μ‖ₑ ≤ ε * ENNReal.ofReal (growthWeight θ μ)
      ∧ ‖C.σ s θ μ - C.σ t θ μ‖ₑ ≤ ε * ENNReal.ofReal (growthWeight θ μ)
      ∧ ‖C.h s θ μ - C.h t θ μ‖ₑ ≤ ε * ENNReal.ofReal (growthWeight θ μ)
      ∧ ‖C.f s θ μ - C.f t θ μ‖ₑ ≤ ε * ENNReal.ofReal (growthWeight θ μ)) :
    ∫⁻ ω, freezeSqAt C s t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ') ∂P
      ≤ ENNReal.ofReal (20 * L ^ 2) * ∫⁻ ω, ENNReal.ofReal (channelSq (Θ ω - Θ' ω)) ∂P
        + 24 * ε ^ 2 * (1 + 2 * ∫⁻ ω, ENNReal.ofReal (channelSq (Θ' ω)) ∂P) := by
  set W := w2H (lawP2 P Θ) (lawP2 P Θ')
  set F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (channelSq (Θ ω - Θ' ω)) with hF
  set Gw : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (growthWeight (Θ' ω) (lawP2 P Θ') ^ 2) with hGw
  have hFm : AEMeasurable F P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (continuous_channelSq.measurable.comp_aemeasurable
      (hΘ.sub hΘ').aestronglyMeasurable.aemeasurable)
  have hGm : AEMeasurable Gw P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((continuous_growthWeight (lawP2 P Θ')).pow 2).measurable.comp_aemeasurable
        hΘ'.aestronglyMeasurable.aemeasurable)
  have hW : ENNReal.ofReal (W ^ 2) ≤ ∫⁻ ω, F ω ∂P := ofReal_w2H_lawP2_sq_le hΘ hΘ'
  have hpt : ∀ᵐ ω ∂P, freezeSqAt C s t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')
      ≤ ENNReal.ofReal (4 * L ^ 2) * (4 * F ω + ENNReal.ofReal (W ^ 2)) + 8 * ε ^ 2 * Gw ω := by
    filter_upwards [hLip] with ω hω
    obtain ⟨hb, hσ, hh, hf⟩ := hmod (Θ' ω) (lawP2 P Θ')
    calc freezeSqAt C s t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')
        ≤ 2 * (ENNReal.ofReal (2 * L ^ 2)
            * (ENNReal.ofReal (tupleNorm (Θ ω - Θ' ω) ^ 2) + ENNReal.ofReal (W ^ 2)))
          + 8 * (ε ^ 2 * ENNReal.ofReal (growthWeight (Θ' ω) (lawP2 P Θ')) ^ 2) :=
          freezeSqAt_le hω hb hσ hh hf
      _ = 2 * (ENNReal.ofReal (2 * L ^ 2)
            * (ENNReal.ofReal (tupleNorm (Θ ω - Θ' ω) ^ 2) + ENNReal.ofReal (W ^ 2)))
          + 8 * ε ^ 2 * Gw ω := by
          rw [hGw]
          dsimp only
          rw [ENNReal.ofReal_pow (growthWeight_pos _ _).le, mul_assoc 8]
      _ ≤ _ := by
          have h4 : ENNReal.ofReal (tupleNorm (Θ ω - Θ' ω) ^ 2) ≤ 4 * F ω := by
            rw [hF]
            refine (ENNReal.ofReal_le_ofReal (tupleNorm_sq_le _)).trans (le_of_eq ?_)
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          have e : (2 : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2) = ENNReal.ofReal (4 * L ^ 2) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
            ring_nf
          rw [← mul_assoc, e]
          gcongr
  calc ∫⁻ ω, freezeSqAt C s t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ') ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (4 * L ^ 2) * (4 * F ω + ENNReal.ofReal (W ^ 2))
          + 8 * ε ^ 2 * Gw ω) ∂P := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (4 * L ^ 2) * (4 * ∫⁻ ω, F ω ∂P + ENNReal.ofReal (W ^ 2))
          + 8 * ε ^ 2 * ∫⁻ ω, Gw ω ∂P := by
        have hA1 : AEMeasurable (fun ω => ENNReal.ofReal (4 * L ^ 2)
            * (4 * F ω + ENNReal.ofReal (W ^ 2))) P :=
          ((hFm.const_mul 4).add aemeasurable_const).const_mul _
        have hA2 : AEMeasurable (fun ω => 4 * F ω + ENNReal.ofReal (W ^ 2)) P :=
          (hFm.const_mul 4).add aemeasurable_const
        rw [lintegral_add_left' hA1,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul'' _ hGm]
    _ ≤ ENNReal.ofReal (4 * L ^ 2) * (4 * ∫⁻ ω, F ω ∂P + ∫⁻ ω, F ω ∂P)
          + 8 * ε ^ 2 * (3 * (1 + 2 * ∫⁻ ω, ENNReal.ofReal (channelSq (Θ' ω)) ∂P)) := by
        gcongr
        exact lintegral_ofReal_sq_growthWeight_le hΘ'
    _ = _ := by
        have e : ENNReal.ofReal (20 * L ^ 2) = ENNReal.ofReal (4 * L ^ 2) * 5 := by
          rw [← ENNReal.ofReal_ofNat 5, ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
        rw [e]
        ring

end OneTime

end APosteriori
