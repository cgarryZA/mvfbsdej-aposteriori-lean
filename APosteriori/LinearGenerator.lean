/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NodeHyps
import MVFBSDEJ.WellPosedness.Existence.CoeffBorelW2
import MVFBSDEJ.WellPosedness.Existence.OriginBound
import MVFBSDEJ.WellPosedness.Robustness.CouplingNorm
import APosteriori.WellPosedness.Stability.Sub
import APosteriori.WellPosedness.Stability.ForcingYoung
import APosteriori.Law.Triangle

/-!
# The linear monotone generator and the null-set representative

Remark 3.2, second paragraph, of the a-posteriori paper: without time regularity, the coefficients
may be redefined on the exceptional Lebesgue-null time set of Assumptions 2.3 and 2.5 by the linear
generator, at `θ = (x, y, z, u)`,

`(b, σ, h, f) = (−β₁ Gᵀ y, −β₁ Gᵀ z, −β₁ Gᵀ u, β₂ G x)`,

with `G` acting on each channel as in Assumption 2.5. It is linear, so Lipschitz: with `‖G‖` the
operator norm of `G` on `ℝⁿ`, which bounds `G` and `Gᵀ` on all three channels,

`|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ max(β₁ ‖G‖, β₂ ‖G‖) (|δx| + |δy| + |δz|_F + ‖δu‖_{L²(ν)})`;

and it meets the interior inequality of Assumption 2.5 with equality, pointwise:
`⟨δb, Gᵀ δy⟩ + ⟨δσ, Gᵀ δz⟩_F − ⟨δf, G δx⟩ + ⟨δh, Gᵀ δu⟩_{L²(ν)}
  = −β₁ (|Gᵀ δy|² + |Gᵀ δz|²_F + ‖Gᵀ δu‖²_{L²(ν)}) − β₂ |G δx|²`.
As a complete coefficient system it carries the terminal function
`g(x, ρ) = G x`, which satisfies the terminal bound of Assumption 2.3 with constant `‖G‖` and the
terminal half of Assumption 2.5 with `α = 1`, with equality.

Given coefficients `C` satisfying Assumptions 2.3 and 2.5 along the diagonal, the exceptional set
of times at which either fails is null; it lies in a measurable null set `S`, and the
coefficients redefined on `S` by the linear generator satisfy both conditions at every
`t ∈ [0, T]`, with the Lipschitz constant enlarged to `L' = max(L, β₁ ‖G‖, β₂ ‖G‖)`. They agree
with `C` off `S`, so they define the same continuous-time model: the interior Lipschitz condition
of Assumption 2.3, the joint Borel measurability of §2.2 and Assumption 2.2 are unchanged.

## Main definitions

* `linearGenerator` — the coefficients `(−β₁ Gᵀ y, −β₁ Gᵀ z, −β₁ Gᵀ u, β₂ G x, G x)`.
* `redefineOn` — the coefficients `C` redefined on a set of times by the linear generator.

## Main statements

* `interiorPairing_linearGenerator` — the interior inequality of Assumption 2.5 with equality,
  pointwise.
* `norm_sum_linearGenerator_le` — the Lipschitz bound with constant `max(β₁ ‖G‖, β₂ ‖G‖)`.
* `diagonalLipschitzHAt_linearGenerator`, `diagonalMonotoneAt_linearGenerator` — the interior
  conditions at every time.
* `terminalLipschitz_linearGenerator`, `terminalMonotone_linearGenerator` — the terminal ones.
* `coeffBorelW2_linearGenerator` — the joint Borel measurability of §2.2 for the linear generator.
* `exists_redefineOn` — Remark 3.2, second paragraph: a measurable null set `S` on whose complement
  the redefined coefficients agree with `C`, and at every `t ∈ [0, T]` of which they satisfy the
  interior conditions.
* `diagonalLipschitzH_redefineOn_iff`, `coeffOrigin_redefineOn`, `coeffBorelW2_redefineOn` —
  redefinition on a null set leaves the interior Lipschitz condition of Assumption 2.3,
  Assumption 2.2 and the joint Borel measurability of §2.2 unchanged.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-! ### The linear generator -/

section Generator

/-- **The linear monotone generator** of Remark 3.2, second paragraph, for a coupling matrix
`G ∈ ℝ^{m×n}`: at `θ = (x, y, z, u)`, `b = −β₁ Gᵀ y`, `σ = −β₁ Gᵀ z`, `h = −β₁ Gᵀ u`,
`f = β₂ G x`, independent of time and law, with terminal function `g(x, ρ) = G x`. -/
noncomputable def linearGenerator (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) :
    Coeffs ν n m d where
  b _ θ _ := -(β₁ • ContinuousLinearMap.adjoint (GX G) θ.2.1)
  σ _ θ _ := -(β₁ • ContinuousLinearMap.adjoint (GZ G) θ.2.2.1)
  h _ θ _ := -(β₁ • ContinuousLinearMap.adjoint (GU G ν) θ.2.2.2)
  f _ θ _ := β₂ • GX G θ.1
  g x _ := GX G x

variable {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ : ℝ}

/-- The four channel differences of the linear generator. -/
theorem linearGenerator_sub (t : ℝ) (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) :
    (linearGenerator G β₁ β₂).b t θ μ - (linearGenerator G β₁ β₂).b t θ' μ'
        = -(β₁ • ContinuousLinearMap.adjoint (GX G) (θ.2.1 - θ'.2.1))
      ∧ (linearGenerator G β₁ β₂).σ t θ μ - (linearGenerator G β₁ β₂).σ t θ' μ'
        = -(β₁ • ContinuousLinearMap.adjoint (GZ G) (θ.2.2.1 - θ'.2.2.1))
      ∧ (linearGenerator G β₁ β₂).h t θ μ - (linearGenerator G β₁ β₂).h t θ' μ'
        = -(β₁ • ContinuousLinearMap.adjoint (GU G ν) (θ.2.2.2 - θ'.2.2.2))
      ∧ (linearGenerator G β₁ β₂).f t θ μ - (linearGenerator G β₁ β₂).f t θ' μ'
        = β₂ • GX G (θ.1 - θ'.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [linearGenerator, map_sub, smul_sub]; try abel)

/-- **The linear generator meets the interior inequality of Assumption 2.5 with equality**,
pointwise: `⟨δb, Gᵀ δy⟩ + ⟨δσ, Gᵀ δz⟩_F − ⟨δf, G δx⟩ + ⟨δh, Gᵀ δu⟩_{L²(ν)}
  = −β₁ (|Gᵀ δy|² + |Gᵀ δz|²_F + ‖Gᵀ δu‖²_{L²(ν)}) − β₂ |G δx|²`. -/
theorem interiorPairing_linearGenerator (t : ℝ) (θ θ' : TupleH ν n m d)
    (μ μ' : P2 (TupleH ν n m d)) :
    interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff (linearGenerator G β₁ β₂) t θ θ' μ μ')
      = dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
        (diagDiff (linearGenerator G β₁ β₂) t θ θ' μ μ') := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := linearGenerator_sub (G := G) (β₁ := β₁) (β₂ := β₂) t θ θ' μ μ'
  simp only [interiorPairing, dissipation, diagDiff, e₁, e₂, e₃, e₄, inner_neg_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- `β ‖A w‖ ≤ K ‖w‖` for an operator `A` of norm at most `c` and `0 ≤ β`, `β c ≤ K`. -/
theorem mul_norm_apply_le {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (A : F →L[ℝ] F') {β c K : ℝ} (hβ : 0 ≤ β)
    (hA : ‖A‖ ≤ c) (hβK : β * c ≤ K) (w : F) : β * ‖A w‖ ≤ K * ‖w‖ :=
  calc β * ‖A w‖ ≤ β * (c * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((A.le_opNorm w).trans
          (mul_le_mul_of_nonneg_right hA (norm_nonneg w))) hβ
    _ = β * c * ‖w‖ := by ring
    _ ≤ K * ‖w‖ := mul_le_mul_of_nonneg_right hβK (norm_nonneg w)

/-- **The Lipschitz bound of the linear generator**: for `β₁, β₂ ≥ 0`,
`|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ max(β₁ ‖G‖, β₂ ‖G‖) (|δx| + |δy| + |δz|_F + ‖δu‖_{L²(ν)})`,
with `‖G‖` the operator norm of `G` on `ℝⁿ`. -/
theorem norm_sum_linearGenerator_le (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (t : ℝ)
    (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) :
    ‖(linearGenerator G β₁ β₂).b t θ μ - (linearGenerator G β₁ β₂).b t θ' μ'‖
        + ‖(linearGenerator G β₁ β₂).σ t θ μ - (linearGenerator G β₁ β₂).σ t θ' μ'‖
        + ‖(linearGenerator G β₁ β₂).h t θ μ - (linearGenerator G β₁ β₂).h t θ' μ'‖
        + ‖(linearGenerator G β₁ β₂).f t θ μ - (linearGenerator G β₁ β₂).f t θ' μ'‖
      ≤ max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖) * tupleNorm (θ - θ') := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := linearGenerator_sub (G := G) (β₁ := β₁) (β₂ := β₂) t θ θ' μ μ'
  rw [e₁, e₂, e₃, e₄]
  simp only [norm_neg, norm_smul, Real.norm_of_nonneg hβ₁, Real.norm_of_nonneg hβ₂]
  set K := max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)
  have hK₁ : β₁ * ‖GX G‖ ≤ K := le_max_left _ _
  have hK₂ : β₂ * ‖GX G‖ ≤ K := le_max_right _ _
  have h1 := mul_norm_apply_le _ hβ₁ (norm_adjoint_GX G).le hK₁ (θ.2.1 - θ'.2.1)
  have h2 := mul_norm_apply_le _ hβ₁ (norm_adjoint_GZ_le (d := d) G) hK₁ (θ.2.2.1 - θ'.2.2.1)
  have h3 := mul_norm_apply_le _ hβ₁ (norm_adjoint_GU_le G ν) hK₁ (θ.2.2.2 - θ'.2.2.2)
  have h4 := mul_norm_apply_le (GX G) hβ₂ le_rfl hK₂ (θ.1 - θ'.1)
  have htn : tupleNorm (θ - θ')
      = ‖θ.1 - θ'.1‖ + ‖θ.2.1 - θ'.2.1‖ + ‖θ.2.2.1 - θ'.2.2.1‖ + ‖θ.2.2.2 - θ'.2.2.2‖ := rfl
  rw [htn]
  linarith

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **The joint Borel measurability of §2.2 for the linear generator**: its coefficients are
continuous linear in the tuple and independent of the time and the law, so Borel measurable on
`[0, T] × H × P₂(H)`. -/
theorem coeffBorelW2_linearGenerator (T : ℝ) :
    CoeffBorelW2 T (linearGenerator G β₁ β₂ : Coeffs ν n m d) where
  b_meas := measurable_borelW2_of_measurable (ψ := (linearGenerator G β₁ β₂).b) (by
    simp only [linearGenerator]; fun_prop)
  σ_meas := measurable_borelW2_of_measurable (ψ := (linearGenerator G β₁ β₂).σ) (by
    simp only [linearGenerator]; fun_prop)
  h_meas := measurable_borelW2_of_measurable (ψ := (linearGenerator G β₁ β₂).h) (by
    simp only [linearGenerator]; fun_prop)
  f_meas := measurable_borelW2_of_measurable (ψ := (linearGenerator G β₁ β₂).f) (by
    simp only [linearGenerator]; fun_prop)

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T L : ℝ}

/-- **Assumption 2.3, interior, for the linear generator at every time**, with any constant
`L ≥ max(β₁ ‖G‖, β₂ ‖G‖)`, `β₁, β₂ ≥ 0`. -/
theorem diagonalLipschitzHAt_linearGenerator (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hL : max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖) ≤ L) (t : ℝ) :
    DiagonalLipschitzHAt ℱ P t L (linearGenerator G β₁ β₂ : Coeffs ν n m d) := by
  intro Θ Θ' _ _ _ _
  refine ae_of_all _ fun ω => (norm_sum_linearGenerator_le hβ₁ hβ₂ t _ _ _ _).trans ?_
  have hK : 0 ≤ max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖) :=
    (mul_nonneg hβ₁ (norm_nonneg _)).trans (le_max_left _ _)
  have htn : 0 ≤ tupleNorm (Θ ω - Θ' ω) := by unfold tupleNorm; positivity
  have hw := w2H_nonneg (lawP2 P Θ) (lawP2 P Θ')
  calc max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖) * tupleNorm (Θ ω - Θ' ω)
      ≤ L * tupleNorm (Θ ω - Θ' ω) := mul_le_mul_of_nonneg_right hL htn
    _ ≤ L * (tupleNorm (Θ ω - Θ' ω) + w2H (lawP2 P Θ) (lawP2 P Θ')) :=
        mul_le_mul_of_nonneg_left (by linarith) (hK.trans hL)

/-- **Assumption 2.5, interior, for the linear generator at every time**, with equality. -/
theorem diagonalMonotoneAt_linearGenerator (t : ℝ) :
    DiagonalMonotoneAt ℱ P t G β₁ β₂ (linearGenerator G β₁ β₂ : Coeffs ν n m d) :=
  fun _ _ _ _ _ _ => le_of_eq (integral_congr_ae
    (ae_of_all _ fun _ => interiorPairing_linearGenerator t _ _ _ _))

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The terminal bound of Assumption 2.3 for the terminal function `g(x, ρ) = G x`** of the linear
generator, with any constant `L ≥ ‖G‖`. -/
theorem terminalLipschitz_linearGenerator (hL : ‖GX G‖ ≤ L) :
    TerminalLipschitz ℱ P T L (linearGenerator G β₁ β₂ : Coeffs ν n m d).g := by
  intro ξ ξ' _ _ _ _
  refine ae_of_all _ fun ω => ?_
  simp only [linearGenerator, ← map_sub]
  have hw := w2P_nonneg (lawP2 P ξ) (lawP2 P ξ')
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  calc ‖GX G (ξ ω - ξ' ω)‖ ≤ ‖GX G‖ * ‖ξ ω - ξ' ω‖ := (GX G).le_opNorm _
    _ ≤ L * ‖ξ ω - ξ' ω‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ ≤ L * (‖ξ ω - ξ' ω‖ + w2P (lawP2 P ξ) (lawP2 P ξ')) :=
        mul_le_mul_of_nonneg_left (by linarith) hL0

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The terminal half of Assumption 2.5 for `g(x, ρ) = G x`**, with `α = 1`, with equality. -/
theorem terminalMonotone_linearGenerator :
    TerminalMonotone ℱ P T G 1 (linearGenerator G β₁ β₂ : Coeffs ν n m d).g := by
  intro ξ ξ' _ _ _ _
  refine le_of_eq ?_
  simp only [linearGenerator, ← map_sub, real_inner_self_eq_norm_sq, one_mul]

end Generator

/-! ### Redefinition on a null set of times -/

section Redefine

open Classical in
/-- **The coefficients `C` redefined on a set `S` of times by the linear generator**: the interior
coefficients are those of `linearGenerator G β₁ β₂` at `t ∈ S` and those of `C` at `t ∉ S`; the
terminal function is that of `C`. -/
noncomputable def redefineOn (C : Coeffs ν n m d) (S : Set ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (β₁ β₂ : ℝ) : Coeffs ν n m d where
  b t θ μ := if t ∈ S then (linearGenerator G β₁ β₂ : Coeffs ν n m d).b t θ μ else C.b t θ μ
  σ t θ μ := if t ∈ S then (linearGenerator G β₁ β₂ : Coeffs ν n m d).σ t θ μ else C.σ t θ μ
  h t θ μ := if t ∈ S then (linearGenerator G β₁ β₂ : Coeffs ν n m d).h t θ μ else C.h t θ μ
  f t θ μ := if t ∈ S then (linearGenerator G β₁ β₂ : Coeffs ν n m d).f t θ μ else C.f t θ μ
  g := C.g

variable {C : Coeffs ν n m d} {S : Set ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ : ℝ} {t : ℝ}

/-- The terminal function is unchanged by the redefinition. -/
@[simp]
theorem redefineOn_g : (redefineOn C S G β₁ β₂).g = C.g :=
  rfl

/-- Off `S` the redefined interior coefficients are those of `C`. -/
theorem redefineOn_of_notMem (ht : t ∉ S) (θ : TupleH ν n m d) (μ : P2 (TupleH ν n m d)) :
    (redefineOn C S G β₁ β₂).b t θ μ = C.b t θ μ ∧ (redefineOn C S G β₁ β₂).σ t θ μ = C.σ t θ μ
      ∧ (redefineOn C S G β₁ β₂).h t θ μ = C.h t θ μ
      ∧ (redefineOn C S G β₁ β₂).f t θ μ = C.f t θ μ := by
  simp only [redefineOn, if_neg ht, and_self]

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {Ω : Type*} [MeasurableSpace Ω]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P] {T L : ℝ}

/-- Off `S` the fixed-time Lipschitz condition of the redefined coefficients is that of `C`. -/
theorem diagonalLipschitzHAt_redefineOn_iff_of_notMem (ht : t ∉ S) :
    DiagonalLipschitzHAt ℱ P t L (redefineOn C S G β₁ β₂) ↔ DiagonalLipschitzHAt ℱ P t L C := by
  simp only [DiagonalLipschitzHAt, redefineOn, if_neg ht]

/-- On `S` the fixed-time Lipschitz condition of the redefined coefficients is that of the linear
generator. -/
theorem diagonalLipschitzHAt_redefineOn_iff_of_mem (ht : t ∈ S) :
    DiagonalLipschitzHAt ℱ P t L (redefineOn C S G β₁ β₂)
      ↔ DiagonalLipschitzHAt ℱ P t L (linearGenerator G β₁ β₂ : Coeffs ν n m d) := by
  simp only [DiagonalLipschitzHAt, redefineOn, if_pos ht]

/-- Off `S` the fixed-time monotonicity condition of the redefined coefficients is that of
`C`. -/
theorem diagonalMonotoneAt_redefineOn_iff_of_notMem (ht : t ∉ S) :
    DiagonalMonotoneAt ℱ P t G β₁ β₂ (redefineOn C S G β₁ β₂)
      ↔ DiagonalMonotoneAt ℱ P t G β₁ β₂ C := by
  simp only [DiagonalMonotoneAt, diagDiff, redefineOn, if_neg ht]

/-- On `S` the fixed-time monotonicity condition of the redefined coefficients is that of the
linear generator. -/
theorem diagonalMonotoneAt_redefineOn_iff_of_mem (ht : t ∈ S) :
    DiagonalMonotoneAt ℱ P t G β₁ β₂ (redefineOn C S G β₁ β₂)
      ↔ DiagonalMonotoneAt ℱ P t G β₁ β₂ (linearGenerator G β₁ β₂ : Coeffs ν n m d) := by
  simp only [DiagonalMonotoneAt, diagDiff, redefineOn, if_pos ht]

/-- **Remark 3.2, second paragraph, the null-set representative.** Let `C` satisfy Assumption 2.3,
interior, along the diagonal with constant `L`, and Assumption 2.5, interior, with coupling matrix
`G` and constants `β₁, β₂ ≥ 0`. There is a measurable Lebesgue-null set `S` of times such that the
coefficients redefined on `S` by the linear generator agree with `C` off `S` and satisfy, at every
`t ∈ [0, T]`, Assumption 2.3, interior, with constant `L' = max(L, β₁ ‖G‖, β₂ ‖G‖)` and Assumption
2.5, interior, with the same `G, β₁, β₂`. -/
theorem exists_redefineOn (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hL : DiagonalLipschitzH ℱ P T L C)
    (hM : DiagonalMonotone ℱ P T G β₁ β₂ C) :
    ∃ S : Set ℝ, MeasurableSet S ∧ volume S = 0
      ∧ (∀ t ∉ S, ∀ θ μ, (redefineOn C S G β₁ β₂).b t θ μ = C.b t θ μ
          ∧ (redefineOn C S G β₁ β₂).σ t θ μ = C.σ t θ μ
          ∧ (redefineOn C S G β₁ β₂).h t θ μ = C.h t θ μ
          ∧ (redefineOn C S G β₁ β₂).f t θ μ = C.f t θ μ)
      ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
          DiagonalLipschitzHAt ℱ P t (max L (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)))
            (redefineOn C S G β₁ β₂)
          ∧ DiagonalMonotoneAt ℱ P t G β₁ β₂ (redefineOn C S G β₁ β₂) := by
  set p : ℝ → Prop := fun t => DiagonalLipschitzHAt ℱ P t L C ∧ DiagonalMonotoneAt ℱ P t G β₁ β₂ C
  have hp : ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) T → p t :=
    (ae_restrict_iff' measurableSet_Icc).mp (hL.and hM)
  set B : Set ℝ := {t | ¬ (t ∈ Set.Icc (0 : ℝ) T → p t)}
  have hB : volume B = 0 := ae_iff.mp hp
  refine ⟨toMeasurable volume B, measurableSet_toMeasurable _ _,
    (measure_toMeasurable B).trans hB, fun t ht θ μ => redefineOn_of_notMem ht θ μ,
    fun t htI => ?_⟩
  by_cases ht : t ∈ toMeasurable volume B
  · rw [diagonalLipschitzHAt_redefineOn_iff_of_mem ht, diagonalMonotoneAt_redefineOn_iff_of_mem ht]
    exact ⟨diagonalLipschitzHAt_linearGenerator hβ₁ hβ₂ (le_max_right _ _) t,
      diagonalMonotoneAt_linearGenerator t⟩
  · have hpt : p t := by
      by_contra hn
      exact ht (subset_toMeasurable volume B fun h => hn (h htI))
    rw [diagonalLipschitzHAt_redefineOn_iff_of_notMem ht,
      diagonalMonotoneAt_redefineOn_iff_of_notMem ht]
    exact ⟨hpt.1.mono (le_max_left _ _), hpt.2⟩

/-- Almost every time lies outside a null set. -/
theorem ae_restrict_notMem_of_null (hS0 : volume S = 0) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), t ∉ S :=
  ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hS0)

/-- **Redefinition on a null set leaves Assumption 2.3, interior, unchanged.** -/
theorem diagonalLipschitzH_redefineOn_iff (hS0 : volume S = 0) :
    DiagonalLipschitzH ℱ P T L (redefineOn C S G β₁ β₂) ↔ DiagonalLipschitzH ℱ P T L C :=
  eventually_congr ((ae_restrict_notMem_of_null hS0).mono fun _ ht =>
    diagonalLipschitzHAt_redefineOn_iff_of_notMem ht)

/-- **Redefinition on a null set leaves Assumption 2.2 unchanged**: the origin values change only
on `S`. -/
theorem coeffOrigin_redefineOn (hS0 : volume S = 0) (h : CoeffOrigin T C) :
    CoeffOrigin T (redefineOn C S G β₁ β₂) := by
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), t ∉ S := ae_restrict_notMem_of_null hS0
  refine ⟨h.b_memLp.ae_eq ?_, h.σ_memLp.ae_eq ?_, h.h_memLp.ae_eq ?_, h.f_memLp.ae_eq ?_⟩ <;>
  · filter_upwards [hae] with t ht
    simp only [redefineOn, if_neg ht]

/-- **Redefinition on a measurable set preserves the joint Borel measurability of §2.2** with the
Hilbert-norm `W₂`. -/
theorem coeffBorelW2_redefineOn (hS : MeasurableSet S) (h : CoeffBorelW2 T C) :
    CoeffBorelW2 T (redefineOn C S G β₁ β₂) := by
  have hl := coeffBorelW2_linearGenerator (ν := ν) (d := d) (G := G) (β₁ := β₁) (β₂ := β₂) T
  have hSp : MeasurableSet {p : Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d |
      (p.1 : ℝ) ∈ S} := (measurable_subtype_coe.comp measurable_fst) hS
  have hb := h.b_meas
  have hσ := h.σ_meas
  have hh := h.h_meas
  have hf := h.f_meas
  have hlb := hl.b_meas
  have hlσ := hl.σ_meas
  have hlh := hl.h_meas
  have hlf := hl.f_meas
  rw [← BorelSpace.measurable_eq (α := Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d)]
    at hb hσ hh hf hlb hlσ hlh hlf
  rw [← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin n))] at hb hlb
  rw [← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin n × Fin d))] at hσ hlσ
  rw [← BorelSpace.measurable_eq (α := Lp (EuclideanSpace ℝ (Fin n)) 2 ν)] at hh hlh
  rw [← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin m))] at hf hlf
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  rw [← BorelSpace.measurable_eq (α := Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d),
    ← BorelSpace.measurable_eq] <;>
  simp only [redefineOn]
  · exact Measurable.ite hSp hlb hb
  · exact Measurable.ite hSp hlσ hσ
  · exact Measurable.ite hSp hlh hh
  · exact Measurable.ite hSp hlf hf

end Redefine

end APosteriori
