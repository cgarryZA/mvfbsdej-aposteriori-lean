/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.Solver

/-!
# The field invariant and the energy inequality of one step

For a field `v : X → Y` consider the quadratic inequality

`ε |δv|² ≤ ⟪G δx, δv⟫ + K |δx|²`.                                                    (`FieldInv`)

It gives a Lipschitz bound of `v`, with `K = −κ` the monotonicity `⟪G δx, δv⟫ ≥ κ |δx|²`, and it is
kept by averages of fields. If `v` satisfies it with `(K₁, ε₁)` then the next field
`x ↦ y + τ f(x, y, k)`, `(y, k)` the solution of the one-step problem at `x`, satisfies it with
`(K₀, ε₀)`, in two regimes:

* `β > 0`: `ε₁ = (1 + C₁ τ) ε₀`, `K₀ = (1 + C₁ τ) K₁ + C₁ τ ε₀` and `C₁ (K₁ + ε₀) ≤ β`, with
  `C₁ = 1 + 2Λ`;
* `γ > 0`: `K₀ = K₁ = −κ`, `ε₁ = (1 + (C₂ + 1) τ) ε₀` and
  `2 κ √Λ + 4 κ² Λ / ε₀ + C₂ ε₀ ≤ γ`, with `C₂ = 6Λ + 2`.

For the energy `Q(p, r) = ε |r|² − ⟪G p, r⟫ − θ |p|²`, two solutions of the one-step problem satisfy

`E Q(δU, δV) − Q(δx, δy⁰) ≥ (ε / 4) (τ ‖δk‖² + E|δΔM|²) − C τ |δx|²`.

## Main definitions

* `FieldInv` — the quadratic inequality of a field.
* `energyQ` — the energy `Q`.

## Main statements

* `FieldInv.lipschitz`, `FieldInv.average`, `FieldMono.average` — consequences and averages.
* `fieldInv_step_backward`, `fieldInv_step_forward`, `fieldMono_step` — the invariant steps.
* `energy_step_backward`, `energy_step_forward` — the energy inequality in the two regimes.
-/

namespace APosteriori.OneStep

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {X Y A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {P : Measure Ω} {G : X →L[ℝ] Y} {v : X → Y}

/-! ### The invariant of a field -/

/-- The quadratic inequality `ε |δv|² ≤ ⟪G δx, δv⟫ + K |δx|²` of a field. -/
def FieldInv (G : X →L[ℝ] Y) (K ε : ℝ) (v : X → Y) : Prop :=
  ∀ x x', ε * ‖v x - v x'‖ ^ 2 ≤ inner ℝ (G (x - x')) (v x - v x') + K * ‖x - x'‖ ^ 2

/-- The energy `Q(p, r) = ε |r|² − ⟪G p, r⟫ − θ |p|²`. -/
noncomputable def energyQ (G : X →L[ℝ] Y) (ε θ : ℝ) (p : X) (r : Y) : ℝ :=
  ε * ‖r‖ ^ 2 - inner ℝ (G p) r - θ * ‖p‖ ^ 2

/-- `ε t² ≤ g p t + K p²` gives `t ≤ (g / ε + (K / ε)^{1/2}) p`. -/
theorem le_of_mul_sq_le {ε g K p t : ℝ} (hε : 0 < ε) (hg : 0 ≤ g) (hp : 0 ≤ p)
    (h : ε * t ^ 2 ≤ g * p * t + K * p ^ 2) : t ≤ (g / ε + Real.sqrt (K / ε)) * p := by
  set r := Real.sqrt (K / ε)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hK : K ≤ ε * r ^ 2 := by
    rcases le_total 0 (K / ε) with h0 | h0
    · rw [Real.sq_sqrt h0]; field_simp; rfl
    · have : K ≤ 0 := by
        by_contra hc; push Not at hc
        exact absurd h0 (not_le.2 (by positivity))
      exact this.trans (by positivity)
  have hgε : ε * (g / ε) = g := by field_simp
  set q := g / ε
  have hq : 0 ≤ q := by positivity
  by_contra hc
  push Not at hc
  have h1 : t ^ 2 ≤ q * p * t + (r * p) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hε
    have e : g * p * t = ε * (q * p * t) := by rw [← hgε]; ring
    have := mul_le_mul_of_nonneg_right hK (sq_nonneg p)
    rw [e] at h
    nlinarith
  have h2 : 0 ≤ q * p := by positivity
  have h3 : 0 ≤ r * p := by positivity
  have h4 : 0 < t - q * p - r * p := by linarith
  have h5 : 0 < t := by linarith
  nlinarith [mul_pos h5 h4, mul_nonneg h3 h4.le, mul_nonneg h3 h2]

namespace FieldInv

variable {K ε : ℝ}

/-- The invariant gives the Lipschitz bound with `‖G‖ / ε + (K / ε)^{1/2}`. -/
theorem lipschitz (h : FieldInv G K ε v) (hε : 0 < ε) (x x' : X) :
    ‖v x - v x'‖ ≤ (‖G‖ / ε + Real.sqrt (K / ε)) * ‖x - x'‖ := by
  refine le_of_mul_sq_le hε (norm_nonneg _) (norm_nonneg _) ((h x x').trans ?_)
  have h1 := real_inner_le_norm (G (x - x')) (v x - v x')
  have h2 := mul_le_mul_of_nonneg_right (G.le_opNorm (x - x')) (norm_nonneg (v x - v x'))
  linarith

/-- With `K = −κ` and `ε ≥ 0` the invariant gives `⟪G δx, δv⟫ ≥ κ |δx|²`. -/
theorem fieldMono {κ : ℝ} (h : FieldInv G (-κ) ε v) (hε : 0 ≤ ε) : FieldMono G κ v := fun x x' => by
  have := h x x'
  nlinarith [mul_nonneg hε (sq_nonneg ‖v x - v x'‖)]

theorem mono {K' ε' : ℝ} (h : FieldInv G K ε v) (hK : K ≤ K') (hε : ε' ≤ ε) :
    FieldInv G K' ε' v := fun x x' =>
  ((mul_le_mul_of_nonneg_right hε (sq_nonneg _)).trans (h x x')).trans (by gcongr)

theorem comp_sub (h : FieldInv G K ε v) (a : X) : FieldInv G K ε fun x => v (x - a) :=
  fun x x' => by simpa using h (x - a) (x' - a)

/-- **The invariant is kept by averages of fields.** -/
theorem average {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    [CompleteSpace Y] {w : S → X → Y} (hw : ∀ s, FieldInv G K ε (w s)) (hε : 0 ≤ ε)
    (hi : ∀ x, Integrable (fun s => w s x) μ) : FieldInv G K ε fun x => ∫ s, w s x ∂μ := by
  intro x x'
  set r := (∫ s, w s x ∂μ) - ∫ s, w s x' ∂μ with hr
  have hd : Integrable (fun s => w s x - w s x') μ := (hi x).sub (hi x')
  have hr' : r = ∫ s, w s x - w s x' ∂μ := (integral_sub (hi x) (hi x')).symm
  have hin : ∀ c : Y, ∫ s, inner ℝ c (w s x - w s x') ∂μ = inner ℝ c r := fun c => by
    rw [integral_inner hd, hr']
  have h1 : ∀ s, 2 * ε * inner ℝ r (w s x - w s x') - ε * ‖r‖ ^ 2
      ≤ inner ℝ (G (x - x')) (w s x - w s x') + K * ‖x - x'‖ ^ 2 := fun s => by
    refine le_trans ?_ (hw s x x')
    have h2 : 0 ≤ ‖r - (w s x - w s x')‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h2
    nlinarith
  have h3 := integral_mono (μ := μ) (((hd.const_inner r).const_mul (2 * ε)).sub
    (integrable_const (ε * ‖r‖ ^ 2))) ((hd.const_inner (G (x - x'))).add
      (integrable_const (K * ‖x - x'‖ ^ 2))) h1
  simp only [Pi.sub_apply, Pi.add_apply] at h3
  rw [integral_sub ((hd.const_inner r).const_mul _) (integrable_const _),
    integral_add (hd.const_inner _) (integrable_const _), integral_const_mul, hin, hin,
    real_inner_self_eq_norm_sq] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  linarith

/-- The invariant in `L²`. -/
theorem le_inner [IsProbabilityMeasure P] {L : NNReal} (h : FieldInv G K ε v)
    (hv : LipschitzWith L v) (U U' : Lp X 2 P) :
    ε * ‖fieldLp hv U - fieldLp hv U'‖ ^ 2
      ≤ inner ℝ (G.compLp (U - U')) (fieldLp hv U - fieldLp hv U') + K * ‖U - U'‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
    L2.inner_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _)
      ((L2.integrable_inner (𝕜 := ℝ) _ _).const_mul K)]
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) _ _).const_mul ε)
    ((L2.integrable_inner (𝕜 := ℝ) _ _).add ((L2.integrable_inner (𝕜 := ℝ) _ _).const_mul K)) ?_
  filter_upwards [G.coeFn_compLp (U - U'), Lp.coeFn_sub U U',
    Lp.coeFn_sub (fieldLp hv U) (fieldLp hv U'), coeFn_fieldLp hv U, coeFn_fieldLp hv U']
    with ω h1 h2 h3 h4 h5
  simp only [h1, h2, h3, Pi.sub_apply, h4, h5, real_inner_self_eq_norm_sq]
  exact h _ _

end FieldInv

theorem FieldMono.comp_sub {κ : ℝ} (h : FieldMono G κ v) (a : X) :
    FieldMono G κ fun x => v (x - a) := fun x x' => by simpa using h (x - a) (x' - a)

/-- The monotonicity of a field is kept by averages. -/
theorem FieldMono.average {κ : ℝ} {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] [CompleteSpace Y] {w : S → X → Y} (hw : ∀ s, FieldMono G κ (w s))
    (hi : ∀ x, Integrable (fun s => w s x) μ) : FieldMono G κ fun x => ∫ s, w s x ∂μ := by
  have h : FieldInv G (-κ) 0 fun x => ∫ s, w s x ∂μ :=
    FieldInv.average (fun s x x' => by have := hw s x x'; linarith) le_rfl hi
  exact h.fieldMono le_rfl

/-! ### The invariant steps -/

section Step

variable [CompleteSpace X] [CompleteSpace Y] [IsProbabilityMeasure P] {τ Λ β γ : ℝ}
  {N : CellNoise P G A B τ} {c : PtCoeffs X Y A B} {L : NNReal} (hv : LipschitzWith L v)
  {x x' : X} {y y' : Y} {k k' : B} (h : IsOneStep N c v x y k) (h' : IsOneStep N c v x' y' k')
include hv h h'

omit [CompleteSpace X] in
/-- The monotonicity `⟪G δx, δv⟫ ≥ 0` passes to the next field. -/
theorem fieldMono_step (hm : c.Mono G N.GK β γ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hv0 : FieldMono G 0 v) :
    0 ≤ inner ℝ (G (x - x')) (c.value τ x y k - c.value τ x' y' k') := by
  have h1 := N.inner_next_sub_le (x := x) (x' := x') hm ((isOneStep_iff_isProj hv).1 h)
    ((isOneStep_iff_isProj hv).1 h')
  have h2 := hv0.le_inner hv (N.next c x y k) (N.next c x' y' k')
  have h3 : 0 ≤ τ * (β * (‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2) + γ * ‖x - x'‖ ^ 2) :=
    mul_nonneg N.τ_pos.le (by positivity)
  linarith

/-- **The invariant step for `β > 0`**: with `C₁ = 1 + 2Λ`, from `(K₁, (1 + C₁ τ) ε₀)` to
`((1 + C₁ τ) K₁ + C₁ τ ε₀, ε₀)` when `C₁ (K₁ + ε₀) ≤ β`. -/
theorem fieldInv_step_backward (hc : c.LipSq Λ) (hΛ : 0 ≤ Λ) (hm : c.Mono G N.GK β γ)
    (hγ : 0 ≤ γ) (hτ1 : τ ≤ 1) {K₁ ε₀ : ℝ} (hK₁ : 0 ≤ K₁) (hε₀ : 0 ≤ ε₀)
    (hβ : (1 + 2 * Λ) * (K₁ + ε₀) ≤ β)
    (hinv : FieldInv G K₁ ((1 + (1 + 2 * Λ) * τ) * ε₀) v) :
    ε₀ * ‖c.value τ x y k - c.value τ x' y' k'‖ ^ 2
      ≤ inner ℝ (G (x - x')) (c.value τ x y k - c.value τ x' y' k')
        + ((1 + (1 + 2 * Λ) * τ) * K₁ + (1 + 2 * Λ) * τ * ε₀) * ‖x - x'‖ ^ 2 := by
  have hp := (isOneStep_iff_isProj hv).1 h
  have hp' := (isOneStep_iff_isProj hv).1 h'
  have hτ := N.τ_pos.le
  have h1 := N.inner_next_sub_le (x := x) (x' := x') hm hp hp'
  have h2 := hinv.le_inner hv (N.next c x y k) (N.next c x' y' k')
  have h3 := mul_le_mul_of_nonneg_left (N.norm_next_sub_sq_le (x := x) (x' := x') (y := y)
    (y' := y') (k := k) (k' := k') hc hτ1) hK₁
  have h4 := mul_le_mul_of_nonneg_left (hc.norm_value_sq_le_crude (x := x) (x' := x') (y := y)
    (y' := y') (k := k) (k' := k') hτ hτ1) hε₀
  have h5 := (hp.sub hp').norm_sq
  have hC : 0 ≤ (1 + (1 + 2 * Λ) * τ) * ε₀ := by positivity
  rw [h5, mul_add] at h2
  have h6 : 0 ≤ (1 + (1 + 2 * Λ) * τ) * ε₀ * ‖N.resid (fieldLp hv (N.next c x y k)
      - fieldLp hv (N.next c x' y' k')) (y - y') (k - k')‖ ^ 2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left hβ (mul_nonneg hτ
    (by positivity : 0 ≤ ‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2))
  have h8 : 0 ≤ τ * (γ * ‖x - x'‖ ^ 2) := by positivity
  have h9 : 0 ≤ (1 + (1 + 2 * Λ) * τ) * ε₀ * (τ * ‖k - k'‖ ^ 2) :=
    mul_nonneg hC (by positivity)
  have h10 : 0 ≤ (1 + 2 * Λ) * τ * ε₀ * ‖y - y'‖ ^ 2 := by positivity
  linarith

/-- **The invariant step for `γ > 0`**: with `C₂ = 6Λ + 2`, from `(−κ, (1 + (C₂ + 1) τ) ε₀)` to
`(−κ, ε₀)` when `2 κ √Λ + 4 κ² Λ / ε₀ + C₂ ε₀ ≤ γ`. -/
theorem fieldInv_step_forward (hc : c.LipSq Λ) (hΛ : 0 ≤ Λ) (hm : c.Mono G N.GK β γ)
    (hβ : 0 ≤ β) (hτΛ : 4 * Λ * τ ≤ 1) {κ ε₀ : ℝ} (hκ : 0 ≤ κ) (hε₀ : 0 < ε₀)
    (hγ : 2 * κ * Real.sqrt Λ + 4 * κ ^ 2 * Λ / ε₀ + (6 * Λ + 2) * ε₀ ≤ γ)
    (hinv : FieldInv G (-κ) ((1 + (6 * Λ + 2 + 1) * τ) * ε₀) v) :
    ε₀ * ‖c.value τ x y k - c.value τ x' y' k'‖ ^ 2
      ≤ inner ℝ (G (x - x')) (c.value τ x y k - c.value τ x' y' k')
        + -κ * ‖x - x'‖ ^ 2 := by
  have hp := (isOneStep_iff_isProj hv).1 h
  have hp' := (isOneStep_iff_isProj hv).1 h'
  have hτ := N.τ_pos.le
  have h1 := N.inner_next_sub_le (x := x) (x' := x') hm hp hp'
  have h2 := hinv.le_inner hv (N.next c x y k) (N.next c x' y' k')
  have h3 := mul_le_mul_of_nonneg_left (N.le_norm_next_sub_sq (x := x) (x' := x') (y := y)
    (y' := y') (k := k) (k' := k') hc hΛ) hκ
  have h4 := mul_le_mul_of_nonneg_left (hc.norm_value_sq_le (x := x) (x' := x') (y := y)
    (y' := y') (k := k) (k' := k') hΛ hτ hτΛ) hε₀.le
  have h5 := (hp.sub hp').norm_sq
  rw [h5, mul_add] at h2
  have h6 : 0 ≤ (1 + (6 * Λ + 2 + 1) * τ) * ε₀ * ‖N.resid (fieldLp hv (N.next c x y k)
      - fieldLp hv (N.next c x' y' k')) (y - y') (k - k')‖ ^ 2 := by positivity
  have hs : Real.sqrt (‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2) ^ 2 = ‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  set s := Real.sqrt (‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2)
  set l := Real.sqrt Λ with hl
  have hl2 : l ^ 2 = Λ := Real.sq_sqrt hΛ
  have h7 : 2 * κ * l * ‖x - x'‖ * s
      ≤ ε₀ / 4 * s ^ 2 + 4 * κ ^ 2 * Λ / ε₀ * ‖x - x'‖ ^ 2 := by
    have e : ε₀ / 4 * s ^ 2 + 4 * κ ^ 2 * Λ / ε₀ * ‖x - x'‖ ^ 2 - 2 * κ * l * ‖x - x'‖ * s
        = (ε₀ * s - 4 * κ * l * ‖x - x'‖) ^ 2 / (4 * ε₀) := by
      rw [← hl2]; field_simp; ring
    have : 0 ≤ (ε₀ * s - 4 * κ * l * ‖x - x'‖) ^ 2 / (4 * ε₀) := by positivity
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hτ
  rw [hs] at h8
  have h9 := mul_le_mul_of_nonneg_left hγ (mul_nonneg hτ (sq_nonneg ‖x - x'‖))
  have h10 : 0 ≤ τ * (β * (‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2)) := by positivity
  have h11 : 0 ≤ (6 * Λ + 2 + 1) * τ * ε₀ * (τ * ‖k - k'‖ ^ 2) := by positivity
  have h12 : 0 ≤ τ * ε₀ * ‖y - y'‖ ^ 2 := by positivity
  have h13 : 0 ≤ τ * ε₀ * ‖k - k'‖ ^ 2 := by positivity
  linarith

/-! ### The energy inequality -/

/-- **The energy inequality for `β > 0`**: if `(1 + 2Λ) θ + (6Λ + 2) ε ≤ β`, then
`(ε / 4) (τ ‖δk‖² + E|δΔM|²) ≤ E Q(δU, δV) − Q(δx, δy⁰) + ((6Λ + 2) ε + (1 + 2Λ) θ) τ |δx|²`. -/
theorem energy_step_backward (hc : c.LipSq Λ) (hΛ : 0 ≤ Λ) (hm : c.Mono G N.GK β γ)
    (hγ : 0 ≤ γ) (hτ1 : τ ≤ 1) (hτΛ : 4 * Λ * τ ≤ 1) {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : 0 ≤ θ)
    (hβ : (1 + 2 * Λ) * θ + (6 * Λ + 2) * ε ≤ β) :
    ε / 4 * (τ * ‖k - k'‖ ^ 2 + ‖N.resid (fieldLp hv (N.next c x y k)) y k
          - N.resid (fieldLp hv (N.next c x' y' k')) y' k'‖ ^ 2)
        + energyQ G ε θ (x - x') (c.value τ x y k - c.value τ x' y' k')
      ≤ ε * ‖fieldLp hv (N.next c x y k) - fieldLp hv (N.next c x' y' k')‖ ^ 2
        - inner ℝ (G.compLp (N.next c x y k - N.next c x' y' k'))
          (fieldLp hv (N.next c x y k) - fieldLp hv (N.next c x' y' k'))
        - θ * ‖N.next c x y k - N.next c x' y' k'‖ ^ 2
        + ((6 * Λ + 2) * ε + (1 + 2 * Λ) * θ) * τ * ‖x - x'‖ ^ 2 := by
  have hp := (isOneStep_iff_isProj hv).1 h
  have hp' := (isOneStep_iff_isProj hv).1 h'
  have hτ := N.τ_pos.le
  have h1 := N.inner_next_sub_le (x := x) (x' := x') hm hp hp'
  have h3 := mul_le_mul_of_nonneg_left (N.norm_next_sub_sq_le (x := x) (x' := x') (y := y)
    (y' := y') (k := k) (k' := k') hc hτ1) hθ
  have h4 := mul_le_mul_of_nonneg_left (hc.norm_value_sq_le (x := x) (x' := x') (y := y)
    (y' := y') (k := k) (k' := k') hΛ hτ hτΛ) hε
  rw [(hp.sub hp').norm_sq, N.resid_sub, energyQ]
  set R := ‖N.resid (fieldLp hv (N.next c x y k)) y k
    - N.resid (fieldLp hv (N.next c x' y' k')) y' k'‖ ^ 2
  have hR : 0 ≤ ε * R := by positivity
  have h5 := mul_le_mul_of_nonneg_left hβ (mul_nonneg hτ
    (by positivity : 0 ≤ ‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2))
  have h6 : 0 ≤ τ * (γ * ‖x - x'‖ ^ 2) := by positivity
  have h7 : 0 ≤ ε * (τ * ‖k - k'‖ ^ 2) := by positivity
  have h8 : 0 ≤ (6 * Λ + 2) * (ε * (τ * ‖k - k'‖ ^ 2)) := by positivity
  linarith

omit [CompleteSpace X] in
/-- **The energy inequality for `γ > 0`**: if the next field is Lipschitz with constant `C_v` and
`16 (6Λ + 2) Λ τ² ≤ 1`, then with `θ = 0`
`(ε / 4) (τ ‖δk‖² + E|δΔM|²) ≤ E Q(δU, δV) − Q(δx, δy⁰) + ε (4 C₂ C_v² + C₂ + 1) τ |δx|²`,
`C₂ = 6Λ + 2`. -/
theorem energy_step_forward (hc : c.LipSq Λ) (hΛ : 0 ≤ Λ) (hm : c.Mono G N.GK β γ)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hτ1 : τ ≤ 1) (hτΛ : 4 * Λ * τ ≤ 1)
    (hτ2 : 16 * τ ^ 2 * Λ * (6 * Λ + 2) ≤ 1) {ε Cv : ℝ} (hε : 0 ≤ ε)
    (hl : ‖c.value τ x y k - c.value τ x' y' k'‖ ≤ Cv * ‖x - x'‖) :
    ε / 4 * (τ * ‖k - k'‖ ^ 2 + ‖N.resid (fieldLp hv (N.next c x y k)) y k
          - N.resid (fieldLp hv (N.next c x' y' k')) y' k'‖ ^ 2)
        + energyQ G ε 0 (x - x') (c.value τ x y k - c.value τ x' y' k')
      ≤ ε * ‖fieldLp hv (N.next c x y k) - fieldLp hv (N.next c x' y' k')‖ ^ 2
        - inner ℝ (G.compLp (N.next c x y k - N.next c x' y' k'))
          (fieldLp hv (N.next c x y k) - fieldLp hv (N.next c x' y' k'))
        + ε * (4 * (6 * Λ + 2) * Cv ^ 2 + (6 * Λ + 2) + 1) * τ * ‖x - x'‖ ^ 2 := by
  have hp := (isOneStep_iff_isProj hv).1 h
  have hp' := (isOneStep_iff_isProj hv).1 h'
  have hτ := N.τ_pos.le
  have h1 := N.inner_next_sub_le (x := x) (x' := x') hm hp hp'
  have h4 := mul_le_mul_of_nonneg_left (hc.norm_value_sq_le (x := x) (x' := x') (y := y)
    (y' := y') (k := k) (k' := k') hΛ hτ hτΛ) hε
  have h2 : ε * (6 * Λ + 2) * τ * ‖y - y'‖ ^ 2 ≤ ε * (6 * Λ + 2) * τ
      * (4 * ‖c.value τ x y k - c.value τ x' y' k'‖ ^ 2
        + 4 * τ ^ 2 * Λ * (‖x - x'‖ ^ 2 + ‖k - k'‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (hc.norm_sq_le_value hτ hτ1 hτΛ) (by positivity)
  have h3 : ε * (6 * Λ + 2) * τ * ‖c.value τ x y k - c.value τ x' y' k'‖ ^ 2
      ≤ ε * (6 * Λ + 2) * τ * (Cv ^ 2 * ‖x - x'‖ ^ 2) := by
    rw [← mul_pow]; gcongr
  rw [(hp.sub hp').norm_sq, N.resid_sub, energyQ]
  set R := ‖N.resid (fieldLp hv (N.next c x y k)) y k
    - N.resid (fieldLp hv (N.next c x' y' k')) y' k'‖ ^ 2
  have hR : 0 ≤ ε * R := by positivity
  have h5 := mul_le_mul_of_nonneg_left hτ2
    (by positivity : 0 ≤ ε * τ * (‖x - x'‖ ^ 2 + ‖k - k'‖ ^ 2))
  have h6 : 0 ≤ τ * (γ * ‖x - x'‖ ^ 2) := by positivity
  have h7 : 0 ≤ τ * (β * (‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2)) := by positivity
  have h8 : 0 ≤ ε * τ * ‖x - x'‖ ^ 2 := by positivity
  linarith

end Step

/-- The expectation of the energy of two square-integrable variables. -/
theorem integral_energyQ (ε θ : ℝ) (p : Lp X 2 P) (r : Lp Y 2 P) :
    Integrable (fun ω => energyQ G ε θ (p ω) (r ω)) P ∧
      ∫ ω, energyQ G ε θ (p ω) (r ω) ∂P
        = ε * ‖r‖ ^ 2 - inner ℝ (G.compLp p) r - θ * ‖p‖ ^ 2 := by
  have hr : Integrable (fun ω => ‖r ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable r)).1 (Lp.memLp r)
  have hp : Integrable (fun ω => ‖p ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p)).1 (Lp.memLp p)
  have e : (fun ω => inner ℝ (G.compLp p ω) (r ω)) =ᵐ[P] fun ω => inner ℝ (G (p ω)) (r ω) := by
    filter_upwards [G.coeFn_compLp p] with ω h
    rw [h]
  have hi : Integrable (fun ω => inner ℝ (G (p ω)) (r ω)) P :=
    (L2.integrable_inner (𝕜 := ℝ) (G.compLp p) r).congr e
  have h1 : Integrable (fun ω => ε * ‖r ω‖ ^ 2 - inner ℝ (G (p ω)) (r ω)) P :=
    (hr.const_mul ε).sub hi
  refine ⟨h1.sub (hp.const_mul θ), ?_⟩
  simp only [energyQ]
  rw [integral_sub h1 (hp.const_mul θ), integral_sub (hr.const_mul ε) hi,
    integral_const_mul, integral_const_mul, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, L2.inner_def, integral_congr_ae e]
  simp only [real_inner_self_eq_norm_sq]

end APosteriori.OneStep
