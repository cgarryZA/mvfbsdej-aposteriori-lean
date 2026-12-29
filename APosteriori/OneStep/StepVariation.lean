/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.AffineTemplate

/-!
# Two solutions of the one-step problem and an affine template

Two solutions of the one-step problem for a good field, at `x'` and `x`, have the states `U'` and
`U` after one step, the values `V' = v(U')`, `V = v(U)` and the energy of the difference

`D = τ ‖δk‖² + E|δΔM|² = E|δV − δy|²`.

The differences of the coefficients, of `U` and of the values are bounded by `|δx|²` and `D`. For
an affine template `l_T(x) = T₀ + T₁ x`,

`E⟪l_T(U), δU⟫ − ⟪l_T(x), δx⟫`
`  = τ ⟪l_T(x), δb⟫ + τ ⟪T₁ b, δx⟫ + τ² ⟪T₁ b, δb⟫ + E⟪T₁ N_X s, N_X δs⟫`,

so with the energy inequality

`(ε / 8) D + 2 ⟪l_T(x), δx⟫ + Q(δx, δy⁰)`
`  ≤ E (2 ⟪l_T(U), δU⟫ + Q(δU, δV)) + C τ (|δx|² + ‖T‖² (1 + |x|²))`.

## Main definitions

* `CellNoise.pairEnergy` — the energy `D`.
* `StepConst.varConst`, `StepConst.CT` — the constants of the two bounds.

## Main statements

* `StepConst.coeff_sub_sq_le` — the coefficients of the difference.
* `CellNoise.norm_next_sub_sub_const_sq_le`, `CellNoise.norm_sub_const_sq_eq` — the state and the
  value of the difference.
* `CellNoise.inner_affine_next_sub` — the pairing with an affine template.
* `StepConst.energy_template_le` — the energy inequality with a template.
-/

namespace APosteriori.OneStep

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {X Y A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {P : Measure Ω} [IsProbabilityMeasure P] {G : X →L[ℝ] Y} {v : X → Y} {τ Λ L T₀ β γ a : ℝ}
  {c : PtCoeffs X Y A B} {x x' : X} {y y' : Y} {k k' : B}

/-! ### The pairing with an affine template -/

namespace CellNoise

variable (N : CellNoise P G A B τ)

/-- The energy `D = τ ‖δk‖² + E|δΔM|²` of two values `V', V` with the projections `(y', k')` and
`(y, k)`. -/
noncomputable def pairEnergy (V' V : Lp Y 2 P) (y' y : Y) (k' k : B) : ℝ :=
  τ * ‖k' - k‖ ^ 2 + ‖N.resid V' y' k' - N.resid V y k‖ ^ 2

omit [CompleteSpace X] [CompleteSpace Y] in
theorem pairEnergy_nonneg (V' V : Lp Y 2 P) : 0 ≤ N.pairEnergy V' V y' y k' k := by
  have := N.τ_pos; unfold pairEnergy; positivity

omit [CompleteSpace X] [CompleteSpace Y] in
theorem mul_norm_sub_sq_le_pairEnergy (V' V : Lp Y 2 P) :
    τ * ‖k' - k‖ ^ 2 ≤ N.pairEnergy V' V y' y k' k :=
  le_add_of_nonneg_right (sq_nonneg _)

omit [CompleteSpace X] in
/-- `E|δV − δy|² = D`. -/
theorem norm_sub_const_sq_eq {V' V : Lp Y 2 P} (h' : N.IsProj V' y' k') (h : N.IsProj V y k) :
    ‖(V' - V) - Lp.const 2 P (y' - y)‖ ^ 2 = N.pairEnergy V' V y' y k' k := by
  have h1 := h'.sub h
  have h2 := h1.norm_sq
  rw [N.resid_sub] at h2
  rw [norm_sub_sq_real, real_inner_comm, h1.inner_const, norm_const_sq, h2,
    real_inner_self_eq_norm_sq, pairEnergy]
  ring

omit [CompleteSpace Y] in
/-- `E|δU − δx|² ≤ τ (|δb|² + ‖δs‖²)` for `τ ≤ 1`. -/
theorem norm_next_sub_sub_const_sq_le (hτ1 : τ ≤ 1) :
    ‖N.next c x' y' k' - N.next c x y k - Lp.const 2 P (x' - x)‖ ^ 2
      ≤ τ * (‖c.b x' y' k' - c.b x y k‖ ^ 2 + ‖c.s x' y' k' - c.s x y k‖ ^ 2) := by
  have hτ := N.τ_pos.le
  have e : N.next c x' y' k' - N.next c x y k - Lp.const 2 P (x' - x)
      = Lp.const 2 P (τ • (c.b x' y' k' - c.b x y k)) + N.NX (c.s x' y' k' - c.s x y k) := by
    rw [N.next_sub, map_add]; abel
  rw [e, N.norm_const_add_NX_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_nonneg (mul_nonneg hτ (sub_nonneg.2 hτ1))
    (sq_nonneg ‖c.b x' y' k' - c.b x y k‖)]

/-- The variable `l_T(U)` in `L²`. -/
noncomputable def affineLp (P : Measure Ω) [IsProbabilityMeasure P] (T : X × (X →L[ℝ] X))
    (U : Lp X 2 P) : Lp X 2 P := Lp.const 2 P T.1 + T.2.compLp U

omit [CompleteSpace X] in
theorem coeFn_affineLp (T : X × (X →L[ℝ] X)) (U : Lp X 2 P) :
    affineLp P T U =ᵐ[P] fun ω => affineEval T (U ω) := by
  filter_upwards [Lp.coeFn_add (Lp.const 2 P T.1) (T.2.compLp U), T.2.coeFn_compLp U,
    Lp.coeFn_const (p := 2) (μ := P) T.1] with ω h1 h2 h3
  rw [affineLp, h1, Pi.add_apply, h2, h3]; rfl

omit [CompleteSpace Y] in
/-- **The pairing with an affine template**:
`E⟪l_T(U), δU⟫ − ⟪l_T(x), δx⟫`
`  = τ ⟪l_T(x), δb⟫ + τ ⟪T₁ b, δx⟫ + τ² ⟪T₁ b, δb⟫ + E⟪T₁ N_X s, N_X δs⟫`.
-/
theorem inner_affine_next_sub (T : X × (X →L[ℝ] X)) :
    inner ℝ (affineLp P T (N.next c x y k)) (N.next c x' y' k' - N.next c x y k)
        - inner ℝ (affineEval T x) (x' - x)
      = τ * inner ℝ (affineEval T x) (c.b x' y' k' - c.b x y k)
        + τ * inner ℝ (T.2 (c.b x y k)) (x' - x)
        + τ ^ 2 * inner ℝ (T.2 (c.b x y k)) (c.b x' y' k' - c.b x y k)
        + inner ℝ (T.2.compLp (N.NX (c.s x y k))) (N.NX (c.s x' y' k' - c.s x y k)) := by
  have e1 : affineLp P T (N.next c x y k)
      = Lp.const 2 P (affineEval T x + τ • T.2 (c.b x y k)) + T.2.compLp (N.NX (c.s x y k)) := by
    have h1 : T.2.compLp (N.next c x y k)
        = Lp.const 2 P (T.2 (x + τ • c.b x y k)) + T.2.compLp (N.NX (c.s x y k)) := by
      rw [← compLp_const]; exact (T.2.compLpL 2 P).map_add _ _
    have h2 : affineEval T x + τ • T.2 (c.b x y k) = T.1 + T.2 (x + τ • c.b x y k) := by
      rw [affineEval, map_add, map_smul, add_assoc]
    rw [affineLp, h1, h2, map_add (Lp.const 2 P), add_assoc]
  have e2 : ∫ ω, T.2.compLp (N.NX (c.s x y k)) ω ∂P = 0 := by
    rw [ContinuousLinearMap.integral_compLp, ContinuousLinearMap.integral_comp_comm _
      ((Lp.memLp _).integrable one_le_two), N.integral_NX, map_zero]
  have e3 : ∀ q : X, inner ℝ (T.2.compLp (N.NX (c.s x y k))) (Lp.const 2 P q) = 0 := fun q => by
    rw [real_inner_comm, inner_const_left, e2, inner_zero_right]
  rw [e1, N.next_sub, inner_add_left, inner_add_right, inner_add_right, inner_const_const,
    N.inner_const_NX, e3]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  ring

omit [CompleteSpace Y] in
/-- The pairing with a template, bounded by Young's inequality with weight `ρ`. -/
theorem abs_inner_affine_next_sub_le (hτ1 : τ ≤ 1) (T : X × (X →L[ℝ] X)) {Cg ρ : ℝ} (hρ : 0 < ρ)
    (hg : ‖c.b x y k‖ ^ 2 + ‖c.s x y k‖ ^ 2 ≤ Cg * (1 + ‖x‖ ^ 2)) :
    -(2 * (inner ℝ (affineLp P T (N.next c x y k)) (N.next c x' y' k' - N.next c x y k)
        - inner ℝ (affineEval T x) (x' - x)))
      ≤ τ * (ρ * (2 * (‖c.b x' y' k' - c.b x y k‖ ^ 2 + ‖c.s x' y' k' - c.s x y k‖ ^ 2)
          + ‖x' - x‖ ^ 2) + (2 + 2 * Cg) / ρ * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2)) := by
  have hτ := N.τ_pos.le
  rw [N.inner_affine_next_sub]
  have young : ∀ p q : ℝ, 2 * (p * q) ≤ ρ * q ^ 2 + p ^ 2 / ρ := fun p q => by
    have e : ρ * q ^ 2 + p ^ 2 / ρ - 2 * (p * q) = (ρ * q - p) ^ 2 / ρ := by field_simp; ring
    have : 0 ≤ (ρ * q - p) ^ 2 / ρ := by positivity
    linarith
  set δb := c.b x' y' k' - c.b x y k
  set δs := c.s x' y' k' - c.s x y k
  set w := 1 + ‖x‖ ^ 2
  have a1 := neg_le_of_abs_le (abs_real_inner_le_norm (affineEval T x) δb)
  have hTb : ‖T.2 (c.b x y k)‖ ≤ ‖T‖ * ‖c.b x y k‖ :=
    (T.2.le_opNorm _).trans (by gcongr; exact norm_snd_le T)
  have a2 : -(‖T‖ * ‖c.b x y k‖ * ‖x' - x‖) ≤ inner ℝ (T.2 (c.b x y k)) (x' - x) :=
    neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans (by gcongr))
  have a3 : -(‖T‖ * ‖c.b x y k‖ * ‖δb‖) ≤ inner ℝ (T.2 (c.b x y k)) δb :=
    neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans (by gcongr))
  have nX : ∀ s : A, ‖N.NX s‖ = Real.sqrt τ * ‖s‖ := fun s => by
    rw [← Real.sqrt_sq (norm_nonneg (N.NX s)), N.norm_NX_sq, Real.sqrt_mul hτ,
      Real.sqrt_sq (norm_nonneg s)]
  have a4 : -(τ * (‖T‖ * ‖c.s x y k‖ * ‖δs‖))
      ≤ inner ℝ (T.2.compLp (N.NX (c.s x y k))) (N.NX δs) := by
    refine neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans ?_)
    have h1 : ‖T.2.compLp (N.NX (c.s x y k))‖ ≤ ‖T‖ * ‖N.NX (c.s x y k)‖ :=
      (T.2.norm_compLp_le _).trans (by gcongr; exact norm_snd_le T)
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (le_of_eq ?_)
    rw [nX, nX]
    linear_combination ‖T‖ * ‖c.s x y k‖ * ‖δs‖ * Real.mul_self_sqrt hτ
  have y1 := young ‖affineEval T x‖ ‖δb‖
  have y2 := young (‖T‖ * ‖c.b x y k‖) ‖x' - x‖
  have y3 := young (‖T‖ * ‖c.b x y k‖) ‖δb‖
  have y4 := young (‖T‖ * ‖c.s x y k‖) ‖δs‖
  have hT := div_le_div_of_nonneg_right (norm_affineEval_sq_le T x) hρ.le
  have hS := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2 * ‖T‖ ^ 2 / ρ)
  have b3 : τ ^ 2 * (‖T‖ * ‖c.b x y k‖ * ‖δb‖) ≤ τ * (‖T‖ * ‖c.b x y k‖ * ‖δb‖) := by
    have : τ ^ 2 ≤ τ := by nlinarith
    gcongr
  have b1 := mul_le_mul_of_nonneg_left a1 hτ
  have b2 := mul_le_mul_of_nonneg_left a2 hτ
  have b3' := mul_le_mul_of_nonneg_left a3 (sq_nonneg τ)
  have key : 2 * (‖affineEval T x‖ * ‖δb‖ + ‖T‖ * ‖c.b x y k‖ * ‖x' - x‖
      + ‖T‖ * ‖c.b x y k‖ * ‖δb‖ + ‖T‖ * ‖c.s x y k‖ * ‖δs‖)
      ≤ ρ * (2 * (‖δb‖ ^ 2 + ‖δs‖ ^ 2) + ‖x' - x‖ ^ 2)
        + (2 + 2 * Cg) / ρ * ‖T‖ ^ 2 * w := by
    have e1 : (‖T‖ * ‖c.b x y k‖) ^ 2 / ρ + (‖T‖ * ‖c.b x y k‖) ^ 2 / ρ
        + (‖T‖ * ‖c.s x y k‖) ^ 2 / ρ
        ≤ 2 * ‖T‖ ^ 2 / ρ * (‖c.b x y k‖ ^ 2 + ‖c.s x y k‖ ^ 2) := by
      have e : 2 * ‖T‖ ^ 2 / ρ * (‖c.b x y k‖ ^ 2 + ‖c.s x y k‖ ^ 2)
          - ((‖T‖ * ‖c.b x y k‖) ^ 2 / ρ + (‖T‖ * ‖c.b x y k‖) ^ 2 / ρ
            + (‖T‖ * ‖c.s x y k‖) ^ 2 / ρ) = (‖T‖ * ‖c.s x y k‖) ^ 2 / ρ := by ring
      have : 0 ≤ (‖T‖ * ‖c.s x y k‖) ^ 2 / ρ := by positivity
      linarith
    have e2 : (2 + 2 * Cg) / ρ * ‖T‖ ^ 2 * w
        = 2 * ‖T‖ ^ 2 * w / ρ + 2 * ‖T‖ ^ 2 / ρ * (Cg * w) := by ring
    have e3 : 0 ≤ ρ * ‖δs‖ ^ 2 := by positivity
    rw [e2]
    linarith
  have key' := mul_le_mul_of_nonneg_left key hτ
  linarith

end CellNoise

/-! ### The difference of two solutions -/

namespace StepConst

variable (S : StepConst Λ L T₀ β γ a)

/-- The constant `4 C_v² + 2` of the bound of the coefficients. -/
noncomputable def varConst (G : X →L[ℝ] Y) : ℝ := 4 * S.Cv G ^ 2 + 2

/-- The weight `ε / (32 (Λ + 1))`. -/
noncomputable def ρT : ℝ := S.ε / (32 * (Λ + 1))

/-- The constant of the energy inequality with a template, for coefficients with
`|b|² + ‖s‖² ≤ C_g (1 + |x|²)`. -/
noncomputable def CT (G : X →L[ℝ] Y) (Cg : ℝ) : ℝ :=
  S.CE G + S.ρT * (2 * Λ * S.varConst G + 1) + (2 + 2 * Cg) / S.ρT

variable {S}

omit [CompleteSpace X] [CompleteSpace Y] in
theorem varConst_nonneg : 0 ≤ S.varConst G := by unfold varConst; positivity

theorem ρT_pos (hΛ : 0 ≤ Λ) : 0 < S.ρT := by have := S.ε_pos; unfold ρT; positivity

omit [CompleteSpace X] [CompleteSpace Y] in
theorem CT_nonneg (hΛ : 0 ≤ Λ) {Cg : ℝ} (hCg : 0 ≤ Cg) : 0 ≤ S.CT G Cg := by
  have := S.CE_nonneg hΛ G
  have := S.ρT_pos hΛ
  have := S.varConst_nonneg (G := G)
  unfold CT; positivity

omit [InnerProductSpace ℝ X] [CompleteSpace X] [CompleteSpace Y] [InnerProductSpace ℝ A]
  [InnerProductSpace ℝ B] in
/-- The value and the coefficients of the difference of two solutions, bounded by the difference
of the states and of the noise coefficients. -/
theorem coeff_sub_sq_le (hc : c.LipSq Λ) (hΛ : 0 ≤ Λ) (hτ : 0 < τ) (hτs : τ ≤ S.τ₀) {Cv : ℝ}
    (hl : ‖c.value τ x' y' k' - c.value τ x y k‖ ≤ Cv * ‖x' - x‖) :
    ‖c.b x' y' k' - c.b x y k‖ ^ 2 + ‖c.s x' y' k' - c.s x y k‖ ^ 2
        + ‖c.f x' y' k' - c.f x y k‖ ^ 2
      ≤ Λ * ((4 * Cv ^ 2 + 2) * ‖x' - x‖ ^ 2 + 2 * ‖k' - k‖ ^ 2) := by
  obtain ⟨hτ1, hτΛ, -⟩ := S.small hΛ hτ hτs
  refine (hc x' x y' y k' k).trans (mul_le_mul_of_nonneg_left ?_ hΛ)
  have h1 := hc.norm_sq_le_value (x := x') (x' := x) (y := y') (y' := y) (k := k') (k' := k)
    hτ.le hτ1 hτΛ
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hl 2
  have h3 : 4 * τ ^ 2 * Λ ≤ 1 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3
    (by positivity : 0 ≤ ‖x' - x‖ ^ 2 + ‖k' - k‖ ^ 2)
  rw [mul_pow] at h2
  linarith

/-- **The energy inequality with an affine template**: for two solutions of the one-step problem
for a good field, whose next values satisfy the bounds of a good field, and `T` a template,
`(ε / 8) D + 2 ⟪l_T(x), δx⟫ + Q(δx, δy⁰)
  ≤ E (2 ⟪l_T(U), δU⟫ + Q(δU, δV)) + C_T τ (|δx|² + ‖T‖² (1 + |x|²))`. -/
theorem energy_template_le {N : CellNoise P G A B τ} (hv : S.IsGood G v) (hc : c.LipSq Λ)
    (hΛ : 0 ≤ Λ) (hm : c.Mono G N.GK β γ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hτs : τ ≤ S.τ₀)
    (h' : IsOneStep N c v x' y' k') (h : IsOneStep N c v x y k)
    (hl : ‖c.value τ x' y' k' - c.value τ x y k‖ ≤ S.Cv G * ‖x' - x‖) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ‖c.b x y k‖ ^ 2 + ‖c.s x y k‖ ^ 2 ≤ Cg * (1 + ‖x‖ ^ 2)) (T : X × (X →L[ℝ] X)) :
    S.ε / 8 * N.pairEnergy (fieldLp hv.lipschitzWith (N.next c x' y' k'))
          (fieldLp hv.lipschitzWith (N.next c x y k)) y' y k' k
        + (2 * inner ℝ (affineEval T x) (x' - x)
          + energyQ G S.ε S.θ (x' - x) (c.value τ x' y' k' - c.value τ x y k))
      ≤ ∫ ω, (2 * inner ℝ (affineEval T (N.next c x y k ω))
              ((N.next c x' y' k' - N.next c x y k) ω)
            + energyQ G S.ε S.θ ((N.next c x' y' k' - N.next c x y k) ω)
              ((fieldLp hv.lipschitzWith (N.next c x' y' k')
                - fieldLp hv.lipschitzWith (N.next c x y k)) ω)) ∂P
        + S.CT G Cg * τ * (‖x' - x‖ ^ 2 + ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2)) := by
  have hτ := N.τ_pos
  have hε := S.ε_pos
  have hρ := S.ρT_pos hΛ
  obtain ⟨hτ1, -, -⟩ := S.small hΛ hτ hτs
  have h1 := energy_le hv hc hΛ hm hβ hγ hτs h' h hl
  have h2 := N.abs_inner_affine_next_sub_le (c := c) (x := x) (x' := x') (y := y) (y' := y')
    (k := k) (k' := k') hτ1 T hρ hg
  have h3 := S.coeff_sub_sq_le hc hΛ hτ hτs hl
  set U := N.next c x y k with hU
  set δU := N.next c x' y' k' - U with hδU
  set δV := fieldLp hv.lipschitzWith (N.next c x' y' k') - fieldLp hv.lipschitzWith U
  have e1 : ∫ ω, (2 * inner ℝ (affineEval T (U ω)) (δU ω)
        + energyQ G S.ε S.θ (δU ω) (δV ω)) ∂P
      = 2 * inner ℝ (CellNoise.affineLp P T U) δU
        + ∫ ω, energyQ G S.ε S.θ (δU ω) (δV ω) ∂P := by
    have e2 : (fun ω => inner ℝ (CellNoise.affineLp P T U ω) (δU ω))
        =ᵐ[P] fun ω => inner ℝ (affineEval T (U ω)) (δU ω) := by
      filter_upwards [CellNoise.coeFn_affineLp T U] with ω h
      rw [h]
    have i1 : Integrable (fun ω => inner ℝ (affineEval T (U ω)) (δU ω)) P :=
      (L2.integrable_inner (𝕜 := ℝ) (CellNoise.affineLp P T U) δU).congr e2
    rw [integral_add (i1.const_mul 2) (integral_energyQ S.ε S.θ _ _).1, integral_const_mul,
      L2.inner_def, integral_congr_ae e2]
  rw [e1]
  have hw : 0 ≤ ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2) := by positivity
  have hD := N.mul_norm_sub_sq_le_pairEnergy (y := y) (y' := y') (k := k) (k' := k')
    (fieldLp hv.lipschitzWith (N.next c x' y' k')) (fieldLp hv.lipschitzWith U)
  change S.ε / 4 * N.pairEnergy (fieldLp hv.lipschitzWith (N.next c x' y' k'))
    (fieldLp hv.lipschitzWith U) y' y k' k + _ ≤ _ at h1
  set D := N.pairEnergy (fieldLp hv.lipschitzWith (N.next c x' y' k'))
    (fieldLp hv.lipschitzWith U) y' y k' k
  -- the energy of the noise coefficients
  have e3 : 4 * S.ρT * Λ * (τ * ‖k' - k‖ ^ 2) ≤ S.ε / 8 * D := by
    have e4 : 4 * S.ρT * Λ ≤ S.ε / 8 := by
      have e5 : S.ε / 8 - 4 * S.ρT * Λ = S.ε / (8 * (Λ + 1)) := by
        unfold ρT; field_simp; ring
      have : 0 ≤ S.ε / (8 * (Λ + 1)) := by positivity
      linarith
    exact mul_le_mul e4 hD (by positivity) (by positivity)
  have h4 : S.ρT * (2 * (‖c.b x' y' k' - c.b x y k‖ ^ 2 + ‖c.s x' y' k' - c.s x y k‖ ^ 2)
        + ‖x' - x‖ ^ 2)
      ≤ S.ρT * (2 * (Λ * (S.varConst G * ‖x' - x‖ ^ 2 + 2 * ‖k' - k‖ ^ 2)) + ‖x' - x‖ ^ 2) := by
    have := sq_nonneg ‖c.f x' y' k' - c.f x y k‖
    refine mul_le_mul_of_nonneg_left ?_ hρ.le
    unfold varConst
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hτ.le
  have e6 : S.CT G Cg * τ * (‖x' - x‖ ^ 2 + ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2))
      = S.CE G * τ * ‖x' - x‖ ^ 2
        + τ * (S.ρT * (2 * Λ * S.varConst G + 1) * ‖x' - x‖ ^ 2)
        + τ * ((2 + 2 * Cg) / S.ρT * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2))
        + τ * ((2 + 2 * Cg) / S.ρT * ‖x' - x‖ ^ 2)
        + τ * ((S.CE G + S.ρT * (2 * Λ * S.varConst G + 1)) * (‖T‖ ^ 2 * (1 + ‖x‖ ^ 2))) := by
    unfold CT; ring
  have hCE := S.CE_nonneg hΛ G
  have hvc := S.varConst_nonneg (G := G)
  have e7 : 0 ≤ τ * ((2 + 2 * Cg) / S.ρT * ‖x' - x‖ ^ 2) := by positivity
  have e8 : 0 ≤ τ * ((S.CE G + S.ρT * (2 * Λ * S.varConst G + 1))
      * (‖T‖ ^ 2 * (1 + ‖x‖ ^ 2))) := by positivity
  rw [e6]
  linarith

end StepConst

end APosteriori.OneStep
