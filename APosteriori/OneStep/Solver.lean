/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.StepInequalities
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Solvability of the one-step problem

A pair `ζ = (y, k)` solves the one-step problem at `x` when `ζ = J(ζ)`, with `J(ζ)` the projection
of `v(x + τ b(x, ζ) + N_X s(x, ζ))` on the constants and the noise of the cell. For a Lipschitz
field with `⟪G δx, δv⟫ ≥ κ |δx|²`, the monotonicity of the coefficients gives, for every
`λ ∈ [0, 1]`,

`‖δζ‖ ≤ C ‖δζ − λ δJ(ζ)‖`

as soon as `β > 0`, or `κ > 0`. A map `J` with this property has a fixed point, by continuation in
`λ`, so the one-step problem is uniquely solvable for every cell length `τ ≤ 1`.

## Main statements

* `exists_sub_smul_eq_of_norm_le` — continuation from the identity to `id − J`.
* `exists_aprioriConst`, `norm_sub_le_stepMap` — the a priori bound, uniform in `τ ≤ 1`.
* `exists_isOneStep` — the one-step problem is solvable.
* `IsOneStep.unique` — its solution is unique.
-/

namespace APosteriori.OneStep

open MeasureTheory WithLp

/-! ### Continuation -/

section Continuation

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- **Continuation**: if `J` is Lipschitz and `‖ζ − ζ'‖ ≤ C ‖(ζ − λ J ζ) − (ζ' − λ J ζ')‖` for
every `λ ∈ [0, 1]`, then `ζ − J ζ = r` is solvable for every `r`. -/
theorem exists_sub_smul_eq_of_norm_le {J : Z → Z} {K : NNReal} (hJ : LipschitzWith K J) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ ζ ζ',
      ‖ζ - ζ'‖ ≤ C * ‖(ζ - l • J ζ) - (ζ' - l • J ζ')‖) (r : Z) : ∃ ζ, ζ - J ζ = r := by
  obtain ⟨M, hM⟩ := exists_nat_gt (C * K)
  have hMpos : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have key : ∀ i : ℕ, i ≤ M → ∀ r, ∃ ζ, ζ - ((i : ℝ) / M) • J ζ = r := by
    intro i
    induction i with
    | zero => exact fun _ r => ⟨r, by simp⟩
    | succ i ih =>
      intro hi r
      have hl : (i : ℝ) / M ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hMpos).2 (by exact_mod_cast (Nat.le_of_succ_le hi))⟩
      choose S hS using ih (Nat.le_of_succ_le hi)
      have hSL : ∀ r r', ‖S r - S r'‖ ≤ C * ‖r - r'‖ := fun r r' => by
        simpa only [hS] using h _ hl (S r) (S r')
      have hc : ContractingWith (Real.toNNReal (C * K / M))
          fun ζ => S (r + (1 / M : ℝ) • J ζ) := by
        refine ⟨by rw [Real.toNNReal_lt_one]; rwa [div_lt_one hMpos],
          LipschitzWith.of_dist_le_mul fun ζ ζ' => ?_⟩
        rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
        refine (hSL _ _).trans ?_
        have e : r + (1 / M : ℝ) • J ζ - (r + (1 / M : ℝ) • J ζ')
            = (1 / M : ℝ) • (J ζ - J ζ') := by rw [smul_sub]; abel
        rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
        calc C * (1 / M * ‖J ζ - J ζ'‖) ≤ C * (1 / M * (K * ‖ζ - ζ'‖)) := by
              gcongr; exact hJ.norm_sub_le _ _
          _ = C * K / M * ‖ζ - ζ'‖ := by ring
      refine ⟨hc.fixedPoint _, ?_⟩
      have h1 := hS (r + (1 / M : ℝ) • J (hc.fixedPoint _))
      rw [show S (r + (1 / M : ℝ) • J (hc.fixedPoint _)) = hc.fixedPoint _ from
        hc.fixedPoint_isFixedPt] at h1
      have h2 : ((i + 1 : ℕ) : ℝ) / M = (i : ℝ) / M + 1 / M := by push_cast; ring
      rw [h2, add_smul, ← sub_sub, h1, add_sub_cancel_right]
  obtain ⟨ζ, hζ⟩ := key M le_rfl r
  exact ⟨ζ, by rwa [div_self hMpos.ne', one_smul] at hζ⟩

end Continuation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {X Y A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {P : Measure Ω} [IsProbabilityMeasure P] {G : X →L[ℝ] Y} {τ Λ β γ κ : ℝ}
  {c : PtCoeffs X Y A B} {K : NNReal} {v : X → Y}

/-- The monotonicity `⟪G δx, δv⟫ ≥ κ |δx|²` of a field. -/
def FieldMono (G : X →L[ℝ] Y) (κ : ℝ) (v : X → Y) : Prop :=
  ∀ x x', κ * ‖x - x'‖ ^ 2 ≤ inner ℝ (G (x - x')) (v x - v x')

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The monotonicity of a field in `L²`. -/
theorem FieldMono.le_inner (hm : FieldMono G κ v) (hv : LipschitzWith K v) (U U' : Lp X 2 P) :
    κ * ‖U - U'‖ ^ 2 ≤ inner ℝ (G.compLp (U - U')) (fieldLp hv U - fieldLp hv U') := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) _ _).const_mul κ)
    (L2.integrable_inner (𝕜 := ℝ) _ _) ?_
  filter_upwards [G.coeFn_compLp (U - U'), Lp.coeFn_sub U U',
    Lp.coeFn_sub (fieldLp hv U) (fieldLp hv U'), coeFn_fieldLp hv U, coeFn_fieldLp hv U']
    with ω h1 h2 h3 h4 h5
  simp only [h1, h2, h3, Pi.sub_apply, h4, h5, real_inner_self_eq_norm_sq]
  exact hm _ _

/-- `C` is a constant of the a priori bound: in real numbers, with `S = ‖δζ‖`,
`R = ‖δζ − l δJ‖`, `D = ‖δJ‖` and `M² = E|δU|²`, the inequalities `S ≤ l D + R`,
`τ D² ≤ K² M²` and `l κ M² ≤ τ (−β S² + g √Λ S R)` give `S ≤ C R`, for every `τ ≤ 1` and
`l ∈ [0, 1]`. -/
def AprioriConst (Λ β κ g K C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ l τ S R M D : ℝ, 0 ≤ l → l ≤ 1 → 0 < τ → τ ≤ 1 → 0 ≤ S → 0 ≤ R → 0 ≤ M →
    0 ≤ D → S ≤ l * D + R → τ * D ^ 2 ≤ K ^ 2 * M ^ 2 →
    l * (κ * M ^ 2) ≤ τ * (-β * S ^ 2 + g * Real.sqrt Λ * S * R) → S ≤ C * R

/-- A constant of the a priori bound exists when `β > 0` or `κ > 0`. -/
theorem exists_aprioriConst (Λ : ℝ) (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (hreg : 0 < β ∨ 0 < κ)
    {g : ℝ} (hg : 0 ≤ g) (K : ℝ) : ∃ C, AprioriConst Λ β κ g K C := by
  set q := g * Real.sqrt Λ with hq
  have hq0 : 0 ≤ q := by positivity
  rcases hreg with hβ' | hκ'
  · refine ⟨q / β, by positivity, fun l τ S R M D hl hl1 hτ hτ1 hS hR hM hD h1 h2 h3 => ?_⟩
    have h4 : 0 ≤ τ * (-β * S ^ 2 + q * S * R) := le_trans (by positivity) h3
    have h5 : 0 ≤ -β * S ^ 2 + q * S * R := nonneg_of_mul_nonneg_right h4 hτ
    rcases hS.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · rw [div_mul_eq_mul_div, le_div_iff₀ hβ']
      refine le_of_mul_le_mul_left ?_ h0
      nlinarith
  · refine ⟨K ^ 2 * q / κ + 2, by positivity,
      fun l τ S R M D hl hl1 hτ hτ1 hS hR hM hD h1 h2 h3 => ?_⟩
    have hSR : 0 ≤ S * R := by positivity
    have h4 : l * (κ * M ^ 2) ≤ τ * (q * (S * R)) := by
      nlinarith [mul_nonneg hτ.le (mul_nonneg hβ (sq_nonneg S))]
    -- `l² D² ≤ (K² q / κ) S R`
    have h5 : κ * (l * D) ^ 2 ≤ K ^ 2 * q * (S * R) := by
      have h6 : τ * (κ * (l * D) ^ 2) ≤ τ * (K ^ 2 * q * (S * R)) := by
        calc τ * (κ * (l * D) ^ 2) = κ * l * (l * (τ * D ^ 2)) := by ring
          _ ≤ κ * l * (l * (K ^ 2 * M ^ 2)) := by gcongr
          _ = l * K ^ 2 * (l * (κ * M ^ 2)) := by ring
          _ ≤ l * K ^ 2 * (τ * (q * (S * R))) := by gcongr
          _ ≤ 1 * K ^ 2 * (τ * (q * (S * R))) := by gcongr
          _ = τ * (K ^ 2 * q * (S * R)) := by ring
      exact le_of_mul_le_mul_left h6 hτ
    have h7 : (l * D) ^ 2 ≤ K ^ 2 * q / κ * (S * R) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ']; linarith
    set M' := K ^ 2 * q / κ
    have hM' : 0 ≤ M' := by positivity
    by_contra hcon
    push Not at hcon
    have hlD : 0 ≤ l * D := by positivity
    have h8 : S - R ≤ l * D := by linarith
    have h9 : 0 ≤ S - R := by nlinarith [mul_nonneg hM' hR]
    have h10 : (S - R) ^ 2 ≤ M' * (S * R) := (pow_le_pow_left₀ h9 h8 2).trans h7
    nlinarith [mul_nonneg hM' hSR, mul_nonneg hM' hR, sq_nonneg R]

variable [CompleteSpace B]

section Solve

variable (N : CellNoise P G A B τ) (hv : LipschitzWith K v)

/-- The projection of `v` at the state after one step, as a map of the pair `(y, k)`. -/
noncomputable def stepMap (N : CellNoise P G A B τ) (c : PtCoeffs X Y A B)
    (hv : LipschitzWith K v) (x : X) (ζ : WithLp 2 (Y × B)) : WithLp 2 (Y × B) :=
  toLp 2 ((N.exists_isProj (fieldLp hv (N.next c x ζ.fst ζ.snd))).choose,
    (N.exists_isProj (fieldLp hv (N.next c x ζ.fst ζ.snd))).choose_spec.choose)

omit [CompleteSpace X] in
theorem isProj_stepMap (x : X) (ζ : WithLp 2 (Y × B)) :
    N.IsProj (fieldLp hv (N.next c x ζ.fst ζ.snd)) (stepMap N c hv x ζ).fst
      (stepMap N c hv x ζ).snd :=
  (N.exists_isProj (fieldLp hv (N.next c x ζ.fst ζ.snd))).choose_spec.choose_spec

variable {N hv}

omit [CompleteSpace X] in
/-- `τ ‖δJ‖² ≤ E|δv(U)|²` for the step map `J`. -/
theorem mul_norm_stepMap_sub_sq_le (hτ1 : τ ≤ 1) (x : X) (ζ ζ' : WithLp 2 (Y × B)) :
    τ * ‖stepMap N c hv x ζ - stepMap N c hv x ζ'‖ ^ 2
      ≤ K ^ 2 * ‖N.next c x ζ.fst ζ.snd - N.next c x ζ'.fst ζ'.snd‖ ^ 2 := by
  have h1 := ((isProj_stepMap (c := c) N hv x ζ).sub (isProj_stepMap (c := c) N hv x ζ')).norm_sq
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fieldLp_sub_le hv
    (N.next c x ζ.fst ζ.snd) (N.next c x ζ'.fst ζ'.snd)) 2
  rw [mul_pow, h1] at h2
  rw [WithLp.prod_norm_sq_eq_of_L2, sub_fst, sub_snd]
  refine le_trans ?_ h2
  nlinarith [mul_nonneg (sub_nonneg.2 hτ1)
    (sq_nonneg ‖(stepMap N c hv x ζ).fst - (stepMap N c hv x ζ').fst‖),
    sq_nonneg ‖N.resid (fieldLp hv (N.next c x ζ.fst ζ.snd)
        - fieldLp hv (N.next c x ζ'.fst ζ'.snd))
      ((stepMap N c hv x ζ).fst - (stepMap N c hv x ζ').fst)
      ((stepMap N c hv x ζ).snd - (stepMap N c hv x ζ').snd)‖]

omit [CompleteSpace Y] [CompleteSpace B] in
theorem norm_next_sub_sq_le_self (hc : c.LipSq Λ) (hτ1 : τ ≤ 1) (x : X)
    (ζ ζ' : WithLp 2 (Y × B)) :
    ‖N.next c x ζ.fst ζ.snd - N.next c x ζ'.fst ζ'.snd‖ ^ 2 ≤ τ * (Λ * ‖ζ - ζ'‖ ^ 2) := by
  have hl := hc.b_add_s_le (x := x) (x' := x) (y := ζ.fst) (y' := ζ'.fst) (k := ζ.snd)
    (k' := ζ'.snd)
  have hτ := N.τ_pos.le
  rw [N.norm_next_sub_sq, sub_self, zero_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    WithLp.prod_norm_sq_eq_of_L2, sub_fst, sub_snd]
  rw [sub_self, norm_zero] at hl
  have h1 := mul_le_mul_of_nonneg_left hl hτ
  nlinarith [mul_nonneg (mul_nonneg hτ (sub_nonneg.2 hτ1))
    (sq_nonneg ‖c.b x ζ.fst ζ.snd - c.b x ζ'.fst ζ'.snd‖)]

theorem lipschitzWith_stepMap (hc : c.LipSq Λ) (hΛ : 0 ≤ Λ) (hτ1 : τ ≤ 1) (x : X) :
    LipschitzWith (Real.toNNReal (K * Real.sqrt Λ)) (stepMap N c hv x) := by
  refine LipschitzWith.of_dist_le_mul fun ζ ζ' => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hΛ]
  refine le_of_mul_le_mul_left ?_ N.τ_pos
  calc _ ≤ K ^ 2 * ‖N.next c x ζ.fst ζ.snd - N.next c x ζ'.fst ζ'.snd‖ ^ 2 :=
        mul_norm_stepMap_sub_sq_le hτ1 x ζ ζ'
    _ ≤ K ^ 2 * (τ * (Λ * ‖ζ - ζ'‖ ^ 2)) := by
        gcongr; exact norm_next_sub_sq_le_self hc hτ1 x ζ ζ'
    _ = _ := by ring

omit [CompleteSpace X] in
/-- **The a priori bound** `‖δζ‖ ≤ C ‖δζ − l δJ(ζ)‖` along the continuation. -/
theorem norm_sub_le_stepMap (hc : c.LipSq Λ) (hΛ : 0 ≤ Λ) (hm : c.Mono G N.GK β γ)
    (hvm : FieldMono G κ v) (hτ1 : τ ≤ 1) {C : ℝ} (hC : AprioriConst Λ β κ ‖G‖ K C) (x : X)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) (ζ ζ' : WithLp 2 (Y × B)) :
    ‖ζ - ζ'‖ ≤ C * ‖(ζ - l • stepMap N c hv x ζ) - (ζ' - l • stepMap N c hv x ζ')‖ := by
  obtain ⟨-, H⟩ := hC
  set J := stepMap N c hv x ζ with hJ
  set J' := stepMap N c hv x ζ' with hJ'
  set r := (ζ - l • J) - (ζ' - l • J') with hr
  set U := N.next c x ζ.fst ζ.snd with hU
  set U' := N.next c x ζ'.fst ζ'.snd with hU'
  have hp := (isProj_stepMap (c := c) N hv x ζ).sub (isProj_stepMap (c := c) N hv x ζ')
  have e : ζ - ζ' = l • (J - J') + r := by rw [hr, smul_sub]; abel
  refine H l τ _ _ ‖U - U'‖ ‖J - J'‖ hl.1 hl.2 N.τ_pos hτ1 (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) ?_ (mul_norm_stepMap_sub_sq_le hτ1 x ζ ζ') ?_
  · conv_lhs => rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hl.1]
  · have h1 := hvm.le_inner hv U U'
    rw [hU, hU', N.next_sub, hp.inner_comp, ← N.next_sub, ← hU, ← hU', sub_self, zero_add,
      map_smul, inner_smul_left, RCLike.conj_to_real, ← hJ, ← hJ', ← mul_add] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hl.1
    set db := c.b x ζ.fst ζ.snd - c.b x ζ'.fst ζ'.snd
    set ds := c.s x ζ.fst ζ.snd - c.s x ζ'.fst ζ'.snd
    have e1 : l • (J.fst - J'.fst) = (ζ.fst - ζ'.fst) - r.fst := by
      have := congrArg WithLp.fst e
      simp only [sub_fst, add_fst, smul_fst] at this
      rw [this]; abel
    have e2 : l • (J.snd - J'.snd) = (ζ.snd - ζ'.snd) - r.snd := by
      have := congrArg WithLp.snd e
      simp only [sub_snd, add_snd, smul_snd] at this
      rw [this]; abel
    have h3 : l * (inner ℝ (G db) (J.fst - J'.fst) + inner ℝ (N.GK ds) (J.snd - J'.snd))
        = inner ℝ (G db) (ζ.fst - ζ'.fst) + inner ℝ (N.GK ds) (ζ.snd - ζ'.snd)
          - (inner ℝ (G db) r.fst + inner ℝ (N.GK ds) r.snd) := by
      rw [mul_add, ← inner_smul_right, ← inner_smul_right, e1, e2,
        inner_sub_right _ (ζ.fst - ζ'.fst), inner_sub_right _ (ζ.snd - ζ'.snd)]
      ring
    have h4 := hm x x ζ.fst ζ'.fst ζ.snd ζ'.snd
    rw [sub_self, map_zero, norm_zero] at h4
    simp only [inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero] at h4
    have hS : ‖ζ.fst - ζ'.fst‖ ^ 2 + ‖ζ.snd - ζ'.snd‖ ^ 2 = ‖ζ - ζ'‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, sub_fst, sub_snd]
    rw [hS] at h4
    have h5 : -(inner ℝ (G db) r.fst + inner ℝ (N.GK ds) r.snd)
        ≤ ‖G‖ * Real.sqrt Λ * ‖ζ - ζ'‖ * ‖r‖ := by
      have hl' := hc.b_add_s_le (x := x) (x' := x) (y := ζ.fst) (y' := ζ'.fst) (k := ζ.snd)
        (k' := ζ'.snd)
      rw [sub_self, norm_zero] at hl'
      have a1 : -inner ℝ (G db) r.fst ≤ ‖G‖ * ‖db‖ * ‖r.fst‖ :=
        (neg_le_of_abs_le (abs_real_inner_le_norm _ _) |> neg_le.1).trans
          (mul_le_mul_of_nonneg_right (G.le_opNorm _) (norm_nonneg _))
      have a2 : -inner ℝ (N.GK ds) r.snd ≤ ‖G‖ * ‖ds‖ * ‖r.snd‖ :=
        (neg_le_of_abs_le (abs_real_inner_le_norm _ _) |> neg_le.1).trans
          (mul_le_mul_of_nonneg_right (N.norm_GK_le _) (norm_nonneg _))
      have a3 : ‖db‖ * ‖r.fst‖ + ‖ds‖ * ‖r.snd‖ ≤ Real.sqrt Λ * ‖ζ - ζ'‖ * ‖r‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, mul_pow, Real.sq_sqrt hΛ, WithLp.prod_norm_sq_eq_of_L2 r, ← hS]
        have a4 : ‖db‖ ^ 2 + ‖ds‖ ^ 2 ≤ Λ * (‖ζ.fst - ζ'.fst‖ ^ 2 + ‖ζ.snd - ζ'.snd‖ ^ 2) := by
          linarith
        have a5 := mul_le_mul_of_nonneg_right a4
          (by positivity : 0 ≤ ‖r.fst‖ ^ 2 + ‖r.snd‖ ^ 2)
        nlinarith [sq_nonneg (‖db‖ * ‖r.snd‖ - ‖ds‖ * ‖r.fst‖)]
      have a6 := mul_le_mul_of_nonneg_left a3 (norm_nonneg G)
      linarith
    have h6 : l * (τ * (inner ℝ (G db) (J.fst - J'.fst) + inner ℝ (N.GK ds) (J.snd - J'.snd)))
        = τ * (l * (inner ℝ (G db) (J.fst - J'.fst)
          + inner ℝ (N.GK ds) (J.snd - J'.snd))) := by ring
    rw [h6, h3] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ N.τ_pos.le)
    linarith

end Solve

/-- **The one-step problem is solvable** for every cell length `τ ≤ 1`: for coefficients with a
Lipschitz bound and monotonicity constant `β ≥ 0`, a Lipschitz field with
`⟪G δx, δv⟫ ≥ κ |δx|²`, `κ ≥ 0`, and `β > 0` or `κ > 0`. -/
theorem exists_isOneStep (N : CellNoise P G A B τ) (hc : c.LipSq Λ) (hΛ : 0 ≤ Λ)
    (hm : c.Mono G N.GK β γ) (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (hreg : 0 < β ∨ 0 < κ)
    (hv : LipschitzWith K v) (hvm : FieldMono G κ v) (hτ1 : τ ≤ 1) (x : X) :
    ∃ y k, IsOneStep N c v x y k := by
  obtain ⟨C, hC⟩ := exists_aprioriConst Λ hβ hκ hreg (norm_nonneg G) K
  obtain ⟨ζ, hζ⟩ := exists_sub_smul_eq_of_norm_le (lipschitzWith_stepMap hc hΛ hτ1 x) hC.1
    (fun l hl ζ ζ' => norm_sub_le_stepMap (N := N) (hv := hv) hc hΛ hm hvm hτ1 hC x hl ζ ζ') 0
  refine ⟨ζ.fst, ζ.snd, (isOneStep_iff_isProj hv).2 ?_⟩
  have h := isProj_stepMap (c := c) N hv x ζ
  rwa [← sub_eq_zero.1 hζ] at h

omit [CompleteSpace X] in
/-- A solution of the one-step problem is a fixed point of the step map. -/
theorem IsOneStep.stepMap_eq {N : CellNoise P G A B τ} (hv : LipschitzWith K v) {x : X} {y : Y}
    {k : B} (h : IsOneStep N c v x y k) :
    stepMap N c hv x (toLp 2 (y, k)) = toLp 2 (y, k) := by
  obtain ⟨e1, e2⟩ := (isProj_stepMap (c := c) N hv x (toLp 2 (y, k))).unique
    ((isOneStep_iff_isProj hv).1 h)
  exact (WithLp.ofLp_injective 2) (Prod.ext e1 e2)

omit [CompleteSpace X] in
/-- The solution of the one-step problem is unique. -/
theorem IsOneStep.unique {N : CellNoise P G A B τ} (hc : c.LipSq Λ) (hΛ : 0 ≤ Λ)
    (hm : c.Mono G N.GK β γ) (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (hreg : 0 < β ∨ 0 < κ)
    (hv : LipschitzWith K v) (hvm : FieldMono G κ v) (hτ1 : τ ≤ 1) {x : X} {y y' : Y} {k k' : B}
    (h : IsOneStep N c v x y k) (h' : IsOneStep N c v x y' k') : y = y' ∧ k = k' := by
  obtain ⟨C, hC⟩ := exists_aprioriConst Λ hβ hκ hreg (norm_nonneg G) K
  have h1 := norm_sub_le_stepMap (N := N) (hv := hv) hc hΛ hm hvm hτ1 hC x
    ⟨zero_le_one, le_rfl⟩ (toLp 2 (y, k)) (toLp 2 (y', k'))
  rw [h.stepMap_eq hv, h'.stepMap_eq hv] at h1
  simp only [one_smul, sub_self, norm_zero, mul_zero] at h1
  have h2 := sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  exact ⟨congrArg WithLp.fst h2, congrArg WithLp.snd h2⟩

end APosteriori.OneStep
