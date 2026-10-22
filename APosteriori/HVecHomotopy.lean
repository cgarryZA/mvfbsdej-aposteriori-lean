/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NodewiseRegular
import APosteriori.Spec.Remark32
import MVFBSDEJ.WellPosedness.Spec.Bridge23
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The homotopy of the coefficients from the linear generator

The continuation method of Appendix A.3 embeds the scheme of the coefficients
`C = (b, σ, h, f, g)` on the tuple space `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)` in the family

`C_λ = (1 − λ) C_lin + λ C`,   `λ ∈ [0, 1]`,

with `C_lin = (−β₁ Gᵀ y, −β₁ Gᵀ z, −β₁ Gᵀ u, β₂ G x, G x)` the linear monotone generator, whose
law argument is idle. A linear combination `a₀ C₀ + a₁ C₁` of two coefficient systems is taken
componentwise, the terminal function included.

The structural conditions are preserved along the family (step (i) of Appendix A.3). The
coefficient differences of `a₀ C₀ + a₁ C₁` are `a₀ δC₀ + a₁ δC₁`, so the interior bound of
Assumption 2.3 holds with the constant `|a₀| L₀ + |a₁| L₁`, and likewise the terminal bound of
Assumption 2.3. The pairing of the interior inequality of Assumption 2.5 is linear in the
coefficient differences and its right-hand side depends on the tuple differences alone, so for
`λ ∈ [0, 1]` the interior inequality of Assumption 2.5 passes to `C_λ` with the same `β₁, β₂`, and
the terminal inequality with the smaller constant: the terminal coercivity of `C_λ` is
`(1 − λ) + λ α ≥ min(1, α) = α⋆`. The integrability of the two pairings, which the linearity of the
expectation needs, comes from the joint Borel measurability of §2.2 and the Lipschitz bounds. So
under `NodeHyps` with constants `L`, `G, α, β₁, β₂` and the joint Borel measurability of §2.2, every
level `C_λ` satisfies `NodeHyps` with `G, α⋆, β₁, β₂` and the Lipschitz constant

`L' = max(L, β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`,

the last entry from the terminal function `G x` of the linear generator.

## Main definitions

* `Coeffs.lincomb`, `Coeffs.interp` — linear combinations of coefficient systems and the
  homotopy, with `Coeffs.interp_zero`, `Coeffs.interp_one`.
* `NodeLipschitz` — the joint Borel measurability of §2.2 with the Lipschitz halves of Assumption
  2.3 at the nodes and the terminal bound of Assumption 2.3.
* `homConst` — the Lipschitz constant `max(L, β₁ ‖G‖, β₂ ‖G‖, ‖G‖)` along the homotopy.

## Main statements

* `interiorPairing_diagDiff_lincomb` — the pairing of the interior inequality of Assumption 2.5 is
  linear in the coefficients.
* `DiagonalLipschitzHAt.lincomb`, `terminalLipschitz_lincomb`, `jointBorel_lincomb`,
  `NodeLipschitz.lincomb` — the Lipschitz conditions and the joint Borel measurability of §2.2 for
  linear combinations.
* `DiagonalMonotoneAt.interp`, `terminalMonotone_interp` — the monotonicity conditions along
  convex combinations.
* `jointBorel_linearGenerator`, `nodeLipschitz_linearGenerator` — the linear generator.
* `nodeHyps_interp` — step (i): the node conditions along the homotopy, with `L'` and `α⋆`.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence APosteriori.WellPosedness.Existence
            MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec

namespace APosteriori.WellPosedness.System
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-- The linear combination `a₀ C₀ + a₁ C₁` of two coefficient systems, componentwise, the terminal
function included. -/
noncomputable def _root_.MVFBSDEJ.WellPosedness.System.Coeffs.lincomb (C₀ C₁ : Coeffs ν n m d)
    (a₀ a₁ : ℝ) : Coeffs ν n m d where
  b t θ μ := a₀ • C₀.b t θ μ + a₁ • C₁.b t θ μ
  σ t θ μ := a₀ • C₀.σ t θ μ + a₁ • C₁.σ t θ μ
  h t θ μ := a₀ • C₀.h t θ μ + a₁ • C₁.h t θ μ
  f t θ μ := a₀ • C₀.f t θ μ + a₁ • C₁.f t θ μ
  g x ρ := a₀ • C₀.g x ρ + a₁ • C₁.g x ρ

/-- The homotopy `(1 − λ) C₀ + λ C₁`. -/
noncomputable abbrev _root_.MVFBSDEJ.WellPosedness.System.Coeffs.interp (C₀ C₁ : Coeffs ν n m d)
    (l : ℝ) : Coeffs ν n m d :=
  C₀.lincomb C₁ (1 - l) l

/-- The homotopy starts at `C₀`. -/
theorem _root_.MVFBSDEJ.WellPosedness.System.Coeffs.interp_zero (C₀ C₁ : Coeffs ν n m d) : C₀.interp
    C₁ 0 = C₀ := by
  simp only [Coeffs.interp, Coeffs.lincomb, sub_zero, one_smul, zero_smul, add_zero]

/-- The homotopy ends at `C₁`. -/
theorem _root_.MVFBSDEJ.WellPosedness.System.Coeffs.interp_one (C₀ C₁ : Coeffs ν n m d) : C₀.interp
    C₁ 1 = C₁ := by
  simp only [Coeffs.interp, Coeffs.lincomb, sub_self, one_smul, zero_smul, zero_add]

end APosteriori.WellPosedness.System

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-! ### Linear combinations of the coefficient differences -/

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `‖(a₀ x + a₁ y) − (a₀ x' + a₁ y')‖ ≤ |a₀| ‖x − x'‖ + |a₁| ‖y − y'‖`. -/
theorem norm_lincomb_sub_le (a₀ a₁ : ℝ) (x x' y y' : V) :
    ‖(a₀ • x + a₁ • y) - (a₀ • x' + a₁ • y')‖ ≤ |a₀| * ‖x - x'‖ + |a₁| * ‖y - y'‖ := by
  rw [show (a₀ • x + a₁ • y) - (a₀ • x' + a₁ • y') = a₀ • (x - x') + a₁ • (y - y') by
    simp only [smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- `⟪(a₀ x + a₁ y) − (a₀ x' + a₁ y'), w⟫ = a₀ ⟪x − x', w⟫ + a₁ ⟪y − y', w⟫`. -/
theorem inner_lincomb_sub (a₀ a₁ : ℝ) (x x' y y' w : V) :
    inner ℝ ((a₀ • x + a₁ • y) - (a₀ • x' + a₁ • y')) w
      = a₀ * inner ℝ (x - x') w + a₁ * inner ℝ (y - y') w := by
  rw [show (a₀ • x + a₁ • y) - (a₀ • x' + a₁ • y') = a₀ • (x - x') + a₁ • (y - y') by
    simp only [smul_sub]; abel, inner_add_left, real_inner_smul_left, real_inner_smul_left]

end Algebra

/-- **The pairing of the interior inequality of Assumption 2.5 is linear in the coefficients**:
along two inputs at time `t`, the pairing of `a₀ C₀ + a₁ C₁` is `a₀` times that of `C₀` plus `a₁`
times that of `C₁`. -/
theorem interiorPairing_diagDiff_lincomb
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (AZ : EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin d))
    (AU : Lp (EuclideanSpace ℝ (Fin n)) 2 ν →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 ν)
    (C₀ C₁ : Coeffs ν n m d) (a₀ a₁ t : ℝ) (θ θ' : TupleH ν n m d)
    (μ μ' : P2 (TupleH ν n m d)) :
    interiorPairing A AZ AU (diagDiff (C₀.lincomb C₁ a₀ a₁) t θ θ' μ μ')
      = a₀ * interiorPairing A AZ AU (diagDiff C₀ t θ θ' μ μ')
        + a₁ * interiorPairing A AZ AU (diagDiff C₁ t θ θ' μ μ') := by
  simp only [interiorPairing, diagDiff, Coeffs.lincomb, inner_neg_left, inner_lincomb_sub]
  ring

/-! ### The Lipschitz conditions and the measurability for linear combinations -/

section Lipschitz

variable {Ω : Type*} [MeasurableSpace Ω] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
  {C₀ C₁ : Coeffs ν n m d} {L₀ L₁ : ℝ}

/-- **Assumption 2.3, interior, at a time, for a linear combination**, with the constant
`|a₀| L₀ + |a₁| L₁`. -/
theorem DiagonalLipschitzHAt.lincomb {t : ℝ} (h₀ : DiagonalLipschitzHAt ℱ P t L₀ C₀)
    (h₁ : DiagonalLipschitzHAt ℱ P t L₁ C₁) (a₀ a₁ : ℝ) :
    DiagonalLipschitzHAt ℱ P t (|a₀| * L₀ + |a₁| * L₁) (C₀.lincomb C₁ a₀ a₁) := by
  intro Θ Θ' hΘ hΘ' hΘ2 hΘ2'
  filter_upwards [h₀ Θ Θ' hΘ hΘ' hΘ2 hΘ2', h₁ Θ Θ' hΘ hΘ' hΘ2 hΘ2'] with ω hω₀ hω₁
  simp only [Coeffs.lincomb]
  set R := tupleNorm (Θ ω - Θ' ω) + w2H (lawP2 P Θ) (lawP2 P Θ')
  have hb := norm_lincomb_sub_le a₀ a₁ (C₀.b t (Θ ω) (lawP2 P Θ)) (C₀.b t (Θ' ω) (lawP2 P Θ'))
    (C₁.b t (Θ ω) (lawP2 P Θ)) (C₁.b t (Θ' ω) (lawP2 P Θ'))
  have hσ := norm_lincomb_sub_le a₀ a₁ (C₀.σ t (Θ ω) (lawP2 P Θ)) (C₀.σ t (Θ' ω) (lawP2 P Θ'))
    (C₁.σ t (Θ ω) (lawP2 P Θ)) (C₁.σ t (Θ' ω) (lawP2 P Θ'))
  have hh := norm_lincomb_sub_le a₀ a₁ (C₀.h t (Θ ω) (lawP2 P Θ)) (C₀.h t (Θ' ω) (lawP2 P Θ'))
    (C₁.h t (Θ ω) (lawP2 P Θ)) (C₁.h t (Θ' ω) (lawP2 P Θ'))
  have hf := norm_lincomb_sub_le a₀ a₁ (C₀.f t (Θ ω) (lawP2 P Θ)) (C₀.f t (Θ' ω) (lawP2 P Θ'))
    (C₁.f t (Θ ω) (lawP2 P Θ)) (C₁.f t (Θ' ω) (lawP2 P Θ'))
  have e₀ := mul_le_mul_of_nonneg_left hω₀ (abs_nonneg a₀)
  have e₁ := mul_le_mul_of_nonneg_left hω₁ (abs_nonneg a₁)
  have hR : (|a₀| * L₀ + |a₁| * L₁) * R = |a₀| * (L₀ * R) + |a₁| * (L₁ * R) := by ring
  rw [hR]
  nlinarith

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The terminal bound of Assumption 2.3 for a linear combination**, with the constant
`|a₀| L₀ + |a₁| L₁`. -/
theorem terminalLipschitz_lincomb {T : ℝ} (h₀ : TerminalLipschitz ℱ P T L₀ C₀.g)
    (h₁ : TerminalLipschitz ℱ P T L₁ C₁.g) (a₀ a₁ : ℝ) :
    TerminalLipschitz ℱ P T (|a₀| * L₀ + |a₁| * L₁) (C₀.lincomb C₁ a₀ a₁).g := by
  intro ξ ξ' hξ hξ' hξ2 hξ2'
  filter_upwards [h₀ ξ ξ' hξ hξ' hξ2 hξ2', h₁ ξ ξ' hξ hξ' hξ2 hξ2'] with ω hω₀ hω₁
  simp only [Coeffs.lincomb]
  have hg := norm_lincomb_sub_le a₀ a₁ (C₀.g (ξ ω) (lawP2 P ξ)) (C₀.g (ξ' ω) (lawP2 P ξ'))
    (C₁.g (ξ ω) (lawP2 P ξ)) (C₁.g (ξ' ω) (lawP2 P ξ'))
  have e₀ := mul_le_mul_of_nonneg_left hω₀ (abs_nonneg a₀)
  have e₁ := mul_le_mul_of_nonneg_left hω₁ (abs_nonneg a₁)
  nlinarith

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The terminal bound of Assumption 2.3 is monotone in its constant. -/
theorem terminalLipschitz_mono {T L L' : ℝ} {g : EuclideanSpace ℝ (Fin n) →
    P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)} (h : TerminalLipschitz ℱ P T L g)
    (hLL' : L ≤ L') : TerminalLipschitz ℱ P T L' g := by
  intro ξ ξ' hξ hξ' hξ2 hξ2'
  filter_upwards [h ξ ξ' hξ hξ' hξ2 hξ2'] with ω hω
  have h0 : 0 ≤ ‖ξ ω - ξ' ω‖ + w2P (lawP2 P ξ) (lawP2 P ξ') :=
    add_nonneg (norm_nonneg _) (w2P_nonneg _ _)
  exact hω.trans (mul_le_mul_of_nonneg_right hLL' h0)

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- A convex combination of two constants is at most their maximum. -/
theorem convex_le_max {K₀ K₁ l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    |1 - l| * K₀ + |l| * K₁ ≤ max K₀ K₁ := by
  rw [abs_of_nonneg (sub_nonneg.mpr hl1), abs_of_nonneg hl]
  have e0 := mul_le_mul_of_nonneg_left (le_max_left K₀ K₁) (sub_nonneg.mpr hl1)
  have e1 := mul_le_mul_of_nonneg_left (le_max_right K₀ K₁) hl
  nlinarith

end Lipschitz

section Borel

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {T : ℝ} {C₀ C₁ : Coeffs ν n m d}

/-- **The joint Borel measurability of §2.2 for a linear combination.** -/
theorem jointBorel_lincomb (h₀ : JointBorel T C₀) (h₁ : JointBorel T C₁) (a₀ a₁ : ℝ) :
    JointBorel T (C₀.lincomb C₁ a₀ a₁) := by
  have hb₀ := h₀.b_meas
  have hb₁ := h₁.b_meas
  have hσ₀ := h₀.σ_meas
  have hσ₁ := h₁.σ_meas
  have hh₀ := h₀.h_meas
  have hh₁ := h₁.h_meas
  have hf₀ := h₀.f_meas
  have hf₁ := h₁.f_meas
  have hg₀ := h₀.g_meas
  have hg₁ := h₁.g_meas
  rw [← BorelSpace.measurable_eq (α := Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d)]
    at hb₀ hb₁ hσ₀ hσ₁ hh₀ hh₁ hf₀ hf₁
  rw [← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin n))] at hb₀ hb₁
  rw [← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin n × Fin d))] at hσ₀ hσ₁
  rw [← BorelSpace.measurable_eq (α := Lp (EuclideanSpace ℝ (Fin n)) 2 ν)] at hh₀ hh₁
  rw [← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin m))] at hf₀ hf₁ hg₀ hg₁
  rw [← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin n) × P2W (EuclideanSpace ℝ (Fin n)))]
    at hg₀ hg₁
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← BorelSpace.measurable_eq (α := Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d),
      ← BorelSpace.measurable_eq]
    exact (hb₀.const_smul a₀).add (hb₁.const_smul a₁)
  · rw [← BorelSpace.measurable_eq (α := Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d),
      ← BorelSpace.measurable_eq]
    exact (hσ₀.const_smul a₀).add (hσ₁.const_smul a₁)
  · rw [← BorelSpace.measurable_eq (α := Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d),
      ← BorelSpace.measurable_eq]
    exact (hh₀.const_smul a₀).add (hh₁.const_smul a₁)
  · rw [← BorelSpace.measurable_eq (α := Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d),
      ← BorelSpace.measurable_eq]
    exact (hf₀.const_smul a₀).add (hf₁.const_smul a₁)
  · rw [← BorelSpace.measurable_eq
      (α := EuclideanSpace ℝ (Fin n) × P2W (EuclideanSpace ℝ (Fin n))), ← BorelSpace.measurable_eq]
    exact (hg₀.const_smul a₀).add (hg₁.const_smul a₁)

/-- **The joint Borel measurability of §2.2 for the linear generator.** -/
theorem jointBorel_linearGenerator (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) :
    JointBorel T (linearGenerator G β₁ β₂ : Coeffs ν n m d) := by
  refine jointBorel_iff.mpr ⟨coeffBorelW2_linearGenerator T, ?_⟩
  rw [← BorelSpace.measurable_eq
      (α := EuclideanSpace ℝ (Fin n) × P2W (EuclideanSpace ℝ (Fin n))), ← BorelSpace.measurable_eq]
  exact (GX G).continuous.measurable.comp measurable_fst

end Borel

/-! ### The monotonicity conditions along convex combinations -/

section Monotone

variable {Ω : Type*} [MeasurableSpace Ω] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {C₀ C₁ : Coeffs ν n m d} {L₀ L₁ β₁ β₂ : ℝ}

/-- **Assumption 2.5, interior, at a time, along a convex combination**: if `C₀` and `C₁`
satisfy the interior inequality of Assumption 2.5 at `t ∈ [0, T]` with the same `β₁, β₂`, and the
interior bound of Assumption 2.3 and the joint Borel measurability of §2.2 make both pairings
integrable, then so does `(1 − λ) C₀ + λ C₁` for `λ ∈ [0, 1]`. -/
theorem DiagonalMonotoneAt.interp (hB₀ : CoeffBorelW2 T C₀) (hB₁ : CoeffBorelW2 T C₁) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hL₀ : DiagonalLipschitzHAt ℱ P t L₀ C₀)
    (hL₁ : DiagonalLipschitzHAt ℱ P t L₁ C₁) (hM₀ : DiagonalMonotoneAt ℱ P t G β₁ β₂ C₀)
    (hM₁ : DiagonalMonotoneAt ℱ P t G β₁ β₂ C₁) {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    DiagonalMonotoneAt ℱ P t G β₁ β₂ (C₀.interp C₁ l) := by
  intro Θ Θ' hΘ hΘ' hΘ2 hΘ2'
  have i₀ := integrable_interiorPairing_of_diagonalLipschitzHAt (G := G) hB₀ ht hL₀ hΘ hΘ' hΘ2
    hΘ2'
  have i₁ := integrable_interiorPairing_of_diagonalLipschitzHAt (G := G) hB₁ ht hL₁ hΘ hΘ' hΘ2
    hΘ2'
  have m₀ := hM₀ Θ Θ' hΘ hΘ' hΘ2 hΘ2'
  have m₁ := hM₁ Θ Θ' hΘ hΘ' hΘ2 hΘ2'
  have hd₁ : ∀ ω, dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
      (diagDiff C₁ t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ'))
      = dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
        (diagDiff C₀ t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) := fun _ => rfl
  have hd : ∀ ω, dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
      (diagDiff (C₀.interp C₁ l) t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ'))
      = dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
        (diagDiff C₀ t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) := fun _ => rfl
  simp only [hd₁] at m₁
  simp only [hd, interiorPairing_diagDiff_lincomb]
  rw [integral_add (i₀.const_mul _) (i₁.const_mul _), integral_const_mul, integral_const_mul]
  have e₀ := mul_le_mul_of_nonneg_left m₀ (sub_nonneg.mpr hl1)
  have e₁ := mul_le_mul_of_nonneg_left m₁ hl
  linarith

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The terminal pairing `⟪g(ξ, ρ) − g(ξ', ρ'), G (ξ − ξ')⟫` of a terminal function with
measurable sections satisfying the terminal bound of Assumption 2.3 is integrable. -/
theorem integrable_inner_g_sub {L : ℝ} {g : EuclideanSpace ℝ (Fin n) →
    P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
    (hg : ∀ ρ, Measurable fun x => g x ρ) (hLT : TerminalLipschitz ℱ P T L g)
    {ξ ξ' : Ω → EuclideanSpace ℝ (Fin n)} (hξ : StronglyMeasurable[ℱ T] ξ)
    (hξ' : StronglyMeasurable[ℱ T] ξ') (hξ2 : MemLp ξ 2 P) (hξ2' : MemLp ξ' 2 P) :
    Integrable (fun ω => inner ℝ (g (ξ ω) (lawP2 P ξ) - g (ξ' ω) (lawP2 P ξ'))
      (GX G (ξ ω - ξ' ω))) P := by
  set w := w2P (lawP2 P ξ) (lawP2 P ξ')
  have hm : Measurable ξ := (hξ.mono (ℱ.le T)).measurable
  have hm' : Measurable ξ' := (hξ'.mono (ℱ.le T)).measurable
  have hA : AEStronglyMeasurable (fun ω => inner ℝ (g (ξ ω) (lawP2 P ξ) - g (ξ' ω) (lawP2 P ξ'))
      (GX G (ξ ω - ξ' ω))) P :=
    (((hg _).comp hm).sub ((hg _).comp hm')).inner
      ((GX G).continuous.measurable.comp (hm.sub hm')) |>.aestronglyMeasurable
  have hδ : Integrable (fun ω => ‖ξ ω - ξ' ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hξ2.sub hξ2').1).mp (hξ2.sub hξ2')
  refine Integrable.mono' (((hδ.const_mul 2).add (integrable_const (w ^ 2))).const_mul
    (|L| * ‖GX G‖)) hA ?_
  filter_upwards [hLT ξ ξ' hξ hξ' hξ2 hξ2'] with ω hω
  have hw : 0 ≤ w := w2P_nonneg _ _
  have hn := norm_nonneg (ξ ω - ξ' ω)
  have hGn := norm_nonneg (GX G)
  have h1 : ‖g (ξ ω) (lawP2 P ξ) - g (ξ' ω) (lawP2 P ξ')‖ ≤ |L| * (‖ξ ω - ξ' ω‖ + w) :=
    hω.trans (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity))
  have h2 : ‖GX G (ξ ω - ξ' ω)‖ ≤ ‖GX G‖ * ‖ξ ω - ξ' ω‖ := (GX G).le_opNorm _
  have h3 := norm_inner_le_norm (𝕜 := ℝ) (g (ξ ω) (lawP2 P ξ) - g (ξ' ω) (lawP2 P ξ'))
    (GX G (ξ ω - ξ' ω))
  have hL := abs_nonneg L
  calc ‖inner ℝ (g (ξ ω) (lawP2 P ξ) - g (ξ' ω) (lawP2 P ξ')) (GX G (ξ ω - ξ' ω))‖
      ≤ ‖g (ξ ω) (lawP2 P ξ) - g (ξ' ω) (lawP2 P ξ')‖ * ‖GX G (ξ ω - ξ' ω)‖ := h3
    _ ≤ (|L| * (‖ξ ω - ξ' ω‖ + w)) * (‖GX G‖ * ‖ξ ω - ξ' ω‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ |L| * ‖GX G‖ * (2 * ‖ξ ω - ξ' ω‖ ^ 2 + w ^ 2) := by
        have : (‖ξ ω - ξ' ω‖ + w) * ‖ξ ω - ξ' ω‖ ≤ 2 * ‖ξ ω - ξ' ω‖ ^ 2 + w ^ 2 := by
          nlinarith [sq_nonneg (‖ξ ω - ξ' ω‖ - w)]
        calc (|L| * (‖ξ ω - ξ' ω‖ + w)) * (‖GX G‖ * ‖ξ ω - ξ' ω‖)
            = |L| * ‖GX G‖ * ((‖ξ ω - ξ' ω‖ + w) * ‖ξ ω - ξ' ω‖) := by ring
          _ ≤ |L| * ‖GX G‖ * (2 * ‖ξ ω - ξ' ω‖ ^ 2 + w ^ 2) :=
            mul_le_mul_of_nonneg_left this (by positivity)

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The terminal half of Assumption 2.5 along a convex combination**: if the terminal
functions of `C₀` and `C₁` satisfy it with `α₀` and `α₁`, have measurable sections and satisfy
the terminal bound of Assumption 2.3, then that of `(1 − λ) C₀ + λ C₁`, `λ ∈ [0, 1]`, satisfies it
with `min(α₀, α₁)`. -/
theorem terminalMonotone_interp {α₀ α₁ : ℝ} (hg₀ : ∀ ρ, Measurable fun x => C₀.g x ρ)
    (hg₁ : ∀ ρ, Measurable fun x => C₁.g x ρ) (hLT₀ : TerminalLipschitz ℱ P T L₀ C₀.g)
    (hLT₁ : TerminalLipschitz ℱ P T L₁ C₁.g) (hM₀ : TerminalMonotone ℱ P T G α₀ C₀.g)
    (hM₁ : TerminalMonotone ℱ P T G α₁ C₁.g) {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    TerminalMonotone ℱ P T G (min α₀ α₁) (C₀.interp C₁ l).g := by
  intro ξ ξ' hξ hξ' hξ2 hξ2'
  have i₀ := integrable_inner_g_sub (G := G) hg₀ hLT₀ hξ hξ' hξ2 hξ2'
  have i₁ := integrable_inner_g_sub (G := G) hg₁ hLT₁ hξ hξ' hξ2 hξ2'
  have m₀ := hM₀ ξ ξ' hξ hξ' hξ2 hξ2'
  have m₁ := hM₁ ξ ξ' hξ hξ' hξ2 hξ2'
  have hE : 0 ≤ ∫ ω, ‖GX G (ξ ω - ξ' ω)‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  simp only [Coeffs.lincomb, inner_lincomb_sub]
  rw [integral_add (i₀.const_mul _) (i₁.const_mul _), integral_const_mul, integral_const_mul]
  have e₀ := mul_le_mul_of_nonneg_left m₀ (sub_nonneg.mpr hl1)
  have e₁ := mul_le_mul_of_nonneg_left m₁ hl
  have f₀ := mul_le_mul_of_nonneg_right (min_le_left α₀ α₁) hE
  have f₁ := mul_le_mul_of_nonneg_right (min_le_right α₀ α₁) hE
  nlinarith [mul_le_mul_of_nonneg_left f₀ (sub_nonneg.mpr hl1), mul_le_mul_of_nonneg_left f₁ hl]

end Monotone

/-! ### The node conditions along the homotopy -/

section Nodes

variable {Ω : Type*} [MeasurableSpace Ω] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ)
  (N : ℕ) (L : ℝ) (C : Coeffs ν n m d)

/-- **The Lipschitz half of the node conditions with the measurability of §2.2**: the joint Borel
measurability of §2.2, Assumption 2.3, interior, with constant `L` at every node `t_i`, `i < N`,
and the terminal bound of Assumption 2.3 with constant `L`. -/
structure NodeLipschitz : Prop where
  /-- The joint Borel measurability of §2.2. -/
  jointBorel : JointBorel T C
  /-- Assumption 2.3, interior, at every node `t_i`, `i < N`. -/
  lipschitz : ∀ i < N, DiagonalLipschitzHAt ℱ P (gridPt T N i) L C
  /-- Assumption 2.3, terminal bound. -/
  terminalLipschitz : TerminalLipschitz ℱ P T L C.g

variable {ℱ P T N L C}

/-- `NodeHyps` with the joint Borel measurability of §2.2 gives the Lipschitz half of the node
conditions. -/
theorem NodeHyps.nodeLipschitz {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ : ℝ}
    (h : NodeHyps ℱ P T N G L α β₁ β₂ C) (hJ : JointBorel T C) : NodeLipschitz ℱ P T N L C :=
  ⟨hJ, h.lipschitz, h.terminalLipschitz⟩

/-- The Lipschitz half of the node conditions for a linear combination, with the constant
`|a₀| L₀ + |a₁| L₁`. -/
theorem NodeLipschitz.lincomb {C₀ C₁ : Coeffs ν n m d} {L₀ L₁ : ℝ}
    (h₀ : NodeLipschitz ℱ P T N L₀ C₀) (h₁ : NodeLipschitz ℱ P T N L₁ C₁) (a₀ a₁ : ℝ) :
    NodeLipschitz ℱ P T N (|a₀| * L₀ + |a₁| * L₁) (C₀.lincomb C₁ a₀ a₁) :=
  ⟨jointBorel_lincomb h₀.jointBorel h₁.jointBorel a₀ a₁,
    fun i hi => (h₀.lipschitz i hi).lincomb (h₁.lipschitz i hi) a₀ a₁,
    terminalLipschitz_lincomb h₀.terminalLipschitz h₁.terminalLipschitz a₀ a₁⟩

/-- The Lipschitz half of the node conditions is monotone in its constant. -/
theorem NodeLipschitz.mono {L' : ℝ} (h : NodeLipschitz ℱ P T N L C) (hLL' : L ≤ L') :
    NodeLipschitz ℱ P T N L' C :=
  ⟨h.jointBorel, fun i hi => (h.lipschitz i hi).mono hLL',
    terminalLipschitz_mono h.terminalLipschitz hLL'⟩

/-- The Lipschitz constant `L' = max(L, β₁ ‖G‖, β₂ ‖G‖, ‖G‖)` along the homotopy from the linear
generator with coupling matrix `G` and constants `β₁, β₂` to coefficients with the Lipschitz
constant `L`. -/
noncomputable def homConst (G : Matrix (Fin m) (Fin n) ℝ) (L β₁ β₂ : ℝ) : ℝ :=
  max L (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖)

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem le_homConst (G : Matrix (Fin m) (Fin n) ℝ) (L β₁ β₂ : ℝ) :
    L ≤ homConst G L β₁ β₂ ∧ max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖) ≤ homConst G L β₁ β₂
      ∧ ‖GX G‖ ≤ homConst G L β₁ β₂ :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem homConst_nonneg (G : Matrix (Fin m) (Fin n) ℝ) (L β₁ β₂ : ℝ) :
    0 ≤ homConst G L β₁ β₂ :=
  (norm_nonneg _).trans (le_homConst G L β₁ β₂).2.2

/-- **The linear generator satisfies the Lipschitz half of the node conditions**, with the
constant `max(β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`, `β₁, β₂ ≥ 0`, on every grid. -/
theorem nodeLipschitz_linearGenerator (G : Matrix (Fin m) (Fin n) ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    NodeLipschitz ℱ P T N (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖)
      (linearGenerator G β₁ β₂ : Coeffs ν n m d) :=
  ⟨jointBorel_linearGenerator G β₁ β₂,
    fun _ _ => diagonalLipschitzHAt_linearGenerator hβ₁ hβ₂ (le_max_left _ _) _,
    terminalLipschitz_linearGenerator (le_max_right _ _)⟩

/-- **Step (i) of Appendix A.3: the node conditions along the homotopy.** Let `C` satisfy
`NodeHyps` with constants `L` and `G, α, β₁, β₂`, `β₁, β₂ ≥ 0`, and the joint Borel measurability of
§2.2, on a horizon `T ≥ 0`. Then for every `λ ∈ [0, 1]` the level `(1 − λ) C_lin + λ C` of the
homotopy from the linear generator satisfies `NodeHyps` with the same `G, β₁, β₂`, the terminal
constant `α⋆ = min(1, α)` and the Lipschitz constant `L' = max(L, β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`, together
with the joint Borel measurability of §2.2. -/
theorem nodeHyps_interp {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ : ℝ} (hT : 0 ≤ T)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hN : NodeHyps ℱ P T N G L α β₁ β₂ C) (hJ : JointBorel T C)
    {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    NodeHyps ℱ P T N G (homConst G L β₁ β₂) (min 1 α) β₁ β₂
        ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l)
      ∧ JointBorel T ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) := by
  have h₀ := nodeLipschitz_linearGenerator (ℱ := ℱ) (P := P) (T := T) (N := N) (ν := ν)
    (d := d) G hβ₁ hβ₂
  have h₁ := hN.nodeLipschitz hJ
  obtain ⟨hK, hK', hK''⟩ := le_homConst G L β₁ β₂
  have hmax : max (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖) L ≤ homConst G L β₁ β₂ :=
    max_le (max_le hK' hK'') hK
  have hlin := (h₀.lincomb h₁ (1 - l) l).mono ((convex_le_max hl hl1).trans hmax)
  have hI : ∀ i < N, gridPt T N i ∈ Set.Icc (0 : ℝ) T := fun i hi =>
    ⟨gridPt_nonneg hT N i, gridPt_le hT hi.le⟩
  have hB₀ := (jointBorel_iff.mp h₀.jointBorel).1
  have hB₁ := (jointBorel_iff.mp hJ).1
  refine ⟨⟨hlin.lipschitz, fun i hi => ?_, hlin.terminalLipschitz, ?_⟩, hlin.jointBorel⟩
  · exact DiagonalMonotoneAt.interp hB₀ hB₁ (hI i hi) (h₀.lipschitz i hi) (hN.lipschitz i hi)
      (diagonalMonotoneAt_linearGenerator _) (hN.monotone i hi) hl hl1
  · exact terminalMonotone_interp (fun ρ => (GX G).continuous.measurable)
      hJ.measurable_g_section h₀.terminalLipschitz hN.terminalLipschitz
      terminalMonotone_linearGenerator hN.terminalMonotone hl hl1

end Nodes

end APosteriori
