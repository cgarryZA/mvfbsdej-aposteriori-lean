/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.FieldConstants

/-!
# The fields of the backward recursion

For a step `τ`, coefficients `c_j` and noises `N_j` of the cells with `j + 1` steps to go and a
terminal map `g`, the fields of the backward recursion are `v_0 = g` and
`v_{j+1}(x) = y + τ f_j(x, y, k)`, with `(y, k)` the solution at `x` of the one-step problem for the
field `ṽ_j`, an average of translates of `v_j`. With the constants of `StepConst` every field of
the recursion satisfies, with constants independent of the number of steps,

* `ε |δv|² ≤ ⟪G δx, δv⟫ + (θ − c_Q) |δx|²`, that is `Q(δx, δv) ≤ −c_Q |δx|²`;
* `⟪G δx, δv⟫ ≥ κ |δx|²`;
* `|δv| ≤ C_v |δx|`, `C_v = ‖G‖ / ε + (θ / ε)^{1/2}`,

and the energy of two solutions of the one-step problem is bounded below by
`(ε / 4) (τ ‖δk‖² + E|δΔM|²) − C_E τ |δx|²`. In particular the solution of the one-step problem is a
continuous function of `x`.

## Main definitions

* `StepConst.IsLevel`, `StepConst.IsGood` — the invariants of the field with `j` steps to go, and
  the bounds uniform in `j`.
* `StepConst.Cv`, `StepConst.CE` — the Lipschitz constant and the constant of the energy.

## Main statements

* `StepConst.isLevel_zero`, `StepConst.IsLevel.step`, `StepConst.IsLevel.average` — the invariant
  holds for the terminal map, passes to the next field and is kept by averages of translates.
* `StepConst.energy_le` — the energy inequality.
* `StepConst.norm_kernel_sub_sq_le`, `StepConst.continuous_kernel` — the solution of the one-step
  problem is Lipschitz in `x`.
* `StepConst.exists_fields` — the fields of the backward recursion exist.
-/

namespace APosteriori.OneStep

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {X Y A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {P : Measure Ω} {G : X →L[ℝ] Y} {v : X → Y}

/-- A map with `|δq|² ≤ D |δx|²` is continuous. -/
theorem continuous_of_norm_sub_sq_le {X Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z]
    {q : X → Z} {D : ℝ} (hD : 0 ≤ D) (hq : ∀ x x', ‖q x - q x'‖ ^ 2 ≤ D * ‖x - x'‖ ^ 2) :
    Continuous q := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.sqrt D))
    fun x x' => ?_).continuous
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hD]
  exact hq x x'

namespace StepConst

variable {Λ L T β γ a : ℝ} (S : StepConst Λ L T β γ a)

/-- The invariant of the field with `j` steps of size `τ` to go. -/
def IsLevel (G : X →L[ℝ] Y) (τ : ℝ) (j : ℕ) (v : X → Y) : Prop :=
  FieldInv G (S.k τ j) (S.e τ j) v ∧ FieldMono G S.κ v

/-- The bounds of the fields, uniform in the number of steps to go:
`Q(δx, δv) ≤ −c_Q |δx|²` and `⟪G δx, δv⟫ ≥ κ |δx|²`. -/
def IsGood (G : X →L[ℝ] Y) (v : X → Y) : Prop :=
  FieldInv G (S.θ - S.cQ) S.ε v ∧ FieldMono G S.κ v

/-- The Lipschitz constant `‖G‖ / ε + (θ / ε)^{1/2}` of the fields. -/
noncomputable def Cv (G : X →L[ℝ] Y) : ℝ := ‖G‖ / S.ε + Real.sqrt (S.θ / S.ε)

/-- The constant of the energy inequality. -/
noncomputable def CE (G : X →L[ℝ] Y) : ℝ :=
  (6 * Λ + 2) * S.ε + (1 + 2 * Λ) * S.θ
    + S.ε * (4 * (6 * Λ + 2) * S.Cv G ^ 2 + (6 * Λ + 2) + 1)

theorem Cv_nonneg (G : X →L[ℝ] Y) : 0 ≤ S.Cv G := by
  have := S.ε_pos; unfold Cv; positivity

theorem CE_nonneg (hΛ : 0 ≤ Λ) (G : X →L[ℝ] Y) : 0 ≤ S.CE G := by
  have := S.ε_pos; have := S.θ_nonneg; unfold CE; positivity

variable {S}

namespace IsGood

variable (h : S.IsGood G v)
include h

/-- `Q(δx, δv) ≤ −c_Q |δx|²`. -/
theorem energyQ_le (x x' : X) :
    energyQ G S.ε S.θ (x - x') (v x - v x') ≤ -S.cQ * ‖x - x'‖ ^ 2 := by
  have := h.1 x x'
  unfold energyQ
  linarith

theorem norm_sub_le (x x' : X) : ‖v x - v x'‖ ≤ S.Cv G * ‖x - x'‖ := by
  refine (h.1.lipschitz S.ε_pos x x').trans ?_
  have h1 := S.cQ_pos
  have h2 := S.ε_pos
  unfold Cv
  gcongr
  linarith

theorem lipschitzWith : LipschitzWith (Real.toNNReal (S.Cv G)) v :=
  LipschitzWith.of_dist_le_mul fun x x' => by
    rw [Real.coe_toNNReal _ (S.Cv_nonneg G), dist_eq_norm, dist_eq_norm]
    exact h.norm_sub_le x x'

/-- `−Q(δx, δv) ≤ (‖G‖ C_v + θ) |δx|²`. -/
theorem neg_energyQ_le (x x' : X) :
    -energyQ G S.ε S.θ (x - x') (v x - v x') ≤ (‖G‖ * S.Cv G + S.θ) * ‖x - x'‖ ^ 2 := by
  have h1 := (real_inner_le_norm (G (x - x')) (v x - v x')).trans
    (mul_le_mul (G.le_opNorm (x - x')) (h.norm_sub_le x x') (norm_nonneg _) (by positivity))
  have h2 : 0 ≤ S.ε * ‖v x - v x'‖ ^ 2 := by have := S.ε_pos; positivity
  unfold energyQ
  nlinarith

end IsGood

/-- The bounds uniform in the number of steps to go. -/
theorem IsLevel.isGood {τ : ℝ} {j : ℕ} (h : S.IsLevel G τ j v) (hτ : 0 < τ) (hj : j * τ ≤ T) :
    S.IsGood G v := by
  obtain ⟨h1, h2⟩ := S.level τ j hτ hj
  exact ⟨h.1.mono (by linarith) h1, h.2⟩

variable (S) in
/-- The invariant holds for the terminal map. -/
theorem isLevel_zero {g : X → Y} (hg : ∀ x x', ‖g x - g x'‖ ≤ L * ‖x - x'‖)
    (hgm : FieldMono G a g) (τ : ℝ) : S.IsLevel G τ 0 g := by
  obtain ⟨h1, h2⟩ := S.terminal τ
  refine ⟨fun x x' => ?_, fun x x' => (mul_le_mul_of_nonneg_right S.κ_le (sq_nonneg _)).trans
    (hgm x x')⟩
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (hg x x') 2
  have h4 := mul_le_mul_of_nonneg_left h3 h1
  have h5 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖x - x'‖)
  have h6 := hgm x x'
  nlinarith

/-- The invariant is kept by averages of translates. -/
theorem IsLevel.average {τ : ℝ} {j : ℕ} (h : S.IsLevel G τ j v) (hτ : 0 < τ) (hj : j * τ ≤ T)
    {R : Type*} [MeasurableSpace R] {μ : Measure R} [IsProbabilityMeasure μ] [CompleteSpace Y]
    (s : R → X) (hi : ∀ x, Integrable (fun r => v (x - s r)) μ) :
    S.IsLevel G τ j fun x => ∫ r, v (x - s r) ∂μ :=
  ⟨FieldInv.average (fun r => h.1.comp_sub (s r)) (S.ε_pos.le.trans (S.level τ j hτ hj).1) hi,
    FieldMono.average (fun r => h.2.comp_sub (s r)) hi⟩

/-- Averages of translates of a good field are good. -/
theorem IsGood.average (h : S.IsGood G v) {R : Type*} [MeasurableSpace R] {μ : Measure R}
    [IsProbabilityMeasure μ] [CompleteSpace Y] (s : R → X)
    (hi : ∀ x, Integrable (fun r => v (x - s r)) μ) : S.IsGood G fun x => ∫ r, v (x - s r) ∂μ :=
  ⟨FieldInv.average (fun r => h.1.comp_sub (s r)) S.ε_pos.le hi,
    FieldMono.average (fun r => h.2.comp_sub (s r)) hi⟩

/-- The smallness of the step used by the one-step inequalities. -/
theorem small (hΛ : 0 ≤ Λ) {τ : ℝ} (hτ : 0 < τ) (hτs : τ ≤ S.τ₀) :
    τ ≤ 1 ∧ 4 * Λ * τ ≤ 1 ∧ 16 * τ ^ 2 * Λ * (6 * Λ + 2) ≤ 1 := by
  have h1 := hτs.trans S.τ₀_le_one
  have h2 : 16 * (Λ + 1) * (6 * Λ + 2) * τ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hτs (by positivity)).trans S.τ₀_le
  have h3 : 0 ≤ Λ * τ := by positivity
  have h4 : 0 ≤ Λ * (Λ * τ) := by positivity
  refine ⟨h1, by nlinarith, ?_⟩
  have h5 : 16 * τ ^ 2 * Λ * (6 * Λ + 2) ≤ 16 * τ * Λ * (6 * Λ + 2) := by
    have : τ ^ 2 ≤ τ := by nlinarith
    gcongr
  nlinarith

section Step

variable [CompleteSpace X] [CompleteSpace Y] [IsProbabilityMeasure P] {τ : ℝ}
  {N : CellNoise P G A B τ} {c : PtCoeffs X Y A B}

/-- The one-step problem is uniquely solvable for a field of the recursion. -/
theorem IsGood.exists_isOneStep [CompleteSpace B] (hv : S.IsGood G v) (hc : c.LipSq Λ)
    (hΛ : 0 ≤ Λ) (hm : c.Mono G N.GK β γ) (hβ : 0 ≤ β) (hτs : τ ≤ S.τ₀) (x : X) :
    ∃ y k, IsOneStep N c v x y k ∧ ∀ y' k', IsOneStep N c v x y' k' → y' = y ∧ k' = k := by
  have hreg : 0 < β ∨ 0 < S.κ := S.regime.imp (fun h => h.2.1) fun h => h.1
  obtain ⟨y, k, h⟩ := OneStep.exists_isOneStep N hc hΛ hm hβ S.κ_nonneg hreg hv.lipschitzWith hv.2
    (hτs.trans S.τ₀_le_one) x
  exact ⟨y, k, h, fun y' k' h' => h'.unique hc hΛ hm hβ S.κ_nonneg hreg hv.lipschitzWith hv.2
    (hτs.trans S.τ₀_le_one) h⟩

/-- **The invariant passes to the next field.** -/
theorem IsLevel.step {j : ℕ} (hv : S.IsLevel G τ j v) (hc : c.LipSq Λ) (hΛ : 0 ≤ Λ)
    (hm : c.Mono G N.GK β γ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hτs : τ ≤ S.τ₀)
    (hj : (j + 1 : ℕ) * τ ≤ T) {y : X → Y} {k : X → B} (h : ∀ x, IsOneStep N c v x (y x) (k x)) :
    S.IsLevel G τ (j + 1) fun x => c.value τ x (y x) (k x) := by
  have hτ := N.τ_pos
  have hj' : j * τ ≤ T := by push_cast at hj; linarith
  have hL := (hv.isGood hτ hj').lipschitzWith
  obtain ⟨hτ1, hτΛ, -⟩ := S.small hΛ hτ hτs
  have he : 0 < S.e τ (j + 1) := S.ε_pos.trans_le (S.level τ (j + 1) hτ hj).1
  rcases S.regime with ⟨hκ, -, -, hs⟩ | ⟨hκ, -, hs⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hs τ j hτ hj
    refine ⟨fun x x' => ?_, fun x x' => ?_⟩
    · refine (fieldInv_step_backward hL (h x) (h x') hc hΛ hm hγ hτ1 h1 he.le h4
        (h2 ▸ hv.1)).trans ?_
      gcongr
    · rw [hκ, zero_mul]
      exact fieldMono_step hL (h x) (h x') hm hβ hγ (hκ ▸ hv.2)
  · obtain ⟨h1, h2, h3, h4⟩ := hs τ j hτ hj
    have key : FieldInv G (-S.κ) (S.e τ (j + 1)) fun x => c.value τ x (y x) (k x) := fun x x' =>
      fieldInv_step_forward hL (h x) (h x') hc hΛ hm hβ hτΛ hκ.le he h4 (h3 ▸ h1 ▸ hv.1)
    exact ⟨h2 ▸ key, key.fieldMono he.le⟩

variable {x x' : X} {y y' : Y} {k k' : B}

/-- **The energy inequality**: for two solutions of the one-step problem for a good field, whose
next values satisfy the bounds of a good field,
`(ε / 4) (τ ‖δk‖² + E|δΔM|²) + Q(δx, δy⁰) ≤ E Q(δU, δV) + C_E τ |δx|²`. -/
theorem energy_le (hv : S.IsGood G v) (hc : c.LipSq Λ) (hΛ : 0 ≤ Λ) (hm : c.Mono G N.GK β γ)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hτs : τ ≤ S.τ₀) (h : IsOneStep N c v x y k)
    (h' : IsOneStep N c v x' y' k')
    (hl : ‖c.value τ x y k - c.value τ x' y' k'‖ ≤ S.Cv G * ‖x - x'‖) :
    S.ε / 4 * (τ * ‖k - k'‖ ^ 2 + ‖N.resid (fieldLp hv.lipschitzWith (N.next c x y k)) y k
          - N.resid (fieldLp hv.lipschitzWith (N.next c x' y' k')) y' k'‖ ^ 2)
        + energyQ G S.ε S.θ (x - x') (c.value τ x y k - c.value τ x' y' k')
      ≤ ∫ ω, energyQ G S.ε S.θ ((N.next c x y k - N.next c x' y' k') ω)
          ((fieldLp hv.lipschitzWith (N.next c x y k)
            - fieldLp hv.lipschitzWith (N.next c x' y' k')) ω) ∂P
        + S.CE G * τ * ‖x - x'‖ ^ 2 := by
  have hτ := N.τ_pos
  have hε := S.ε_pos
  have hθ := S.θ_nonneg
  obtain ⟨hτ1, hτΛ, hτ2⟩ := S.small hΛ hτ hτs
  rw [(integral_energyQ S.ε S.θ _ _).2]
  have hX : 0 ≤ τ * ‖x - x'‖ ^ 2 := by positivity
  rcases S.regime with ⟨-, -, hs, -⟩ | ⟨-, hθ0, -⟩
  · refine (energy_step_backward hv.lipschitzWith h h' hc hΛ hm hγ hτ1 hτΛ hε.le hθ hs).trans ?_
    have h1 : 0 ≤ S.ε * (4 * (6 * Λ + 2) * S.Cv G ^ 2 + (6 * Λ + 2) + 1) := by positivity
    have h2 := mul_nonneg h1 hX
    unfold CE
    linarith
  · have h1 : 0 ≤ (6 * Λ + 2) * S.ε + (1 + 2 * Λ) * S.θ := by positivity
    have h2 := mul_nonneg h1 hX
    have h3 := energy_step_forward hv.lipschitzWith h h' hc hΛ hm hβ hγ hτ1 hτΛ hτ2 hε.le hl
    rw [← hθ0] at h3
    unfold CE
    have h4 : S.θ * ‖N.next c x y k - N.next c x' y' k'‖ ^ 2 = 0 := by rw [hθ0, zero_mul]
    linarith

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The energy of two states after one step is nonpositive. -/
theorem integral_energyQ_le (hv : S.IsGood G v) (U U' : Lp X 2 P) :
    ∫ ω, energyQ G S.ε S.θ ((U - U') ω)
        ((fieldLp hv.lipschitzWith U - fieldLp hv.lipschitzWith U') ω) ∂P
      ≤ -S.cQ * ‖U - U'‖ ^ 2 := by
  rw [(integral_energyQ S.ε S.θ _ _).2]
  have := hv.1.le_inner hv.lipschitzWith U U'
  linarith

/-- **The solution of the one-step problem is Lipschitz in `x`**, with constant of order
`τ^{-1/2}`: `(ε / 4) (τ ‖δk‖² + E|δΔM|²) ≤ (‖G‖ C_v + θ + C_E τ) |δx|²`. -/
theorem norm_kernel_sub_sq_le (hv : S.IsGood G v) (hc : c.LipSq Λ) (hΛ : 0 ≤ Λ)
    (hm : c.Mono G N.GK β γ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hτs : τ ≤ S.τ₀) {y : X → Y} {k : X → B}
    (h : ∀ x, IsOneStep N c v x (y x) (k x)) (hw : S.IsGood G fun x => c.value τ x (y x) (k x))
    (x x' : X) :
    S.ε / 4 * (τ * ‖k x - k x'‖ ^ 2
          + ‖N.resid (fieldLp hv.lipschitzWith (N.next c x (y x) (k x))) (y x) (k x)
          - N.resid (fieldLp hv.lipschitzWith (N.next c x' (y x') (k x'))) (y x') (k x')‖ ^ 2)
      ≤ (‖G‖ * S.Cv G + S.θ + S.CE G * τ) * ‖x - x'‖ ^ 2 := by
  have h1 := energy_le hv hc hΛ hm hβ hγ hτs (h x) (h x') (hw.norm_sub_le x x')
  have h2 := integral_energyQ_le hv (N.next c x (y x) (k x)) (N.next c x' (y x') (k x'))
  have h3 := hw.neg_energyQ_le x x'
  have h4 : 0 ≤ S.cQ * ‖N.next c x (y x) (k x) - N.next c x' (y x') (k x')‖ ^ 2 := by
    have := S.cQ_pos; positivity
  linarith

/-- The solution of the one-step problem depends continuously on `x`. -/
theorem continuous_kernel (hv : S.IsGood G v) (hc : c.LipSq Λ) (hΛ : 0 ≤ Λ)
    (hm : c.Mono G N.GK β γ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hτs : τ ≤ S.τ₀) {y : X → Y} {k : X → B}
    (h : ∀ x, IsOneStep N c v x (y x) (k x)) (hw : S.IsGood G fun x => c.value τ x (y x) (k x)) :
    Continuous y ∧ Continuous k := by
  have hτ := N.τ_pos
  have hε := S.ε_pos
  obtain ⟨hτ1, hτΛ, -⟩ := S.small hΛ hτ hτs
  set C := (‖G‖ * S.Cv G + S.θ + S.CE G * τ) / (S.ε / 4 * τ) with hC
  have hC0 : 0 ≤ C := by
    have := S.Cv_nonneg G; have := S.CE_nonneg hΛ G; have := S.θ_nonneg; positivity
  have hk : ∀ x x', ‖k x - k x'‖ ^ 2 ≤ C * ‖x - x'‖ ^ 2 := fun x x' => by
    rw [hC, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (norm_kernel_sub_sq_le hv hc hΛ hm hβ hγ hτs h hw x x')
    have : 0 ≤ S.ε / 4 * ‖N.resid (fieldLp hv.lipschitzWith (N.next c x (y x) (k x))) (y x) (k x)
        - N.resid (fieldLp hv.lipschitzWith (N.next c x' (y x') (k x'))) (y x') (k x')‖ ^ 2 := by
      positivity
    linarith
  have hy : ∀ x x', ‖y x - y x'‖ ^ 2
      ≤ (4 * S.Cv G ^ 2 + 4 * τ ^ 2 * Λ * (1 + C)) * ‖x - x'‖ ^ 2 := fun x x' => by
    refine (hc.norm_sq_le_value (x := x) (x' := x') (y := y x) (y' := y x') (k := k x)
      (k' := k x') hτ.le hτ1 hτΛ).trans ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hw.norm_sub_le x x') 2
    have h2 := mul_le_mul_of_nonneg_left (hk x x') (by positivity : 0 ≤ 4 * τ ^ 2 * Λ)
    nlinarith
  exact ⟨continuous_of_norm_sub_sq_le (by have := S.Cv_nonneg G; positivity) hy,
    continuous_of_norm_sub_sq_le hC0 hk⟩

/-- **The fields of the backward recursion.** For `M` steps of size `τ ≤ τ₀` with `M τ ≤ T`,
coefficients `c_j` and noises `N_j`, a terminal map `g` with Lipschitz constant `L` and
`⟪G δx, δg⟫ ≥ a |δx|²`, and operations `A_j` keeping the invariant, there are fields with
`v_0 = g` and `v_{j+1}(x) = y_j(x) + τ f_j(x, y_j(x), k_j(x))`, `(y_j(x), k_j(x))` the solution at
`x` of the one-step problem for `A_j v_j`. Every `v_j` satisfies the invariant. -/
theorem exists_fields [CompleteSpace B] (hΛ : 0 ≤ Λ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hτ : 0 < τ)
    (hτs : τ ≤ S.τ₀) {M : ℕ} (hM : M * τ ≤ T) (N : ℕ → CellNoise P G A B τ)
    (c : ℕ → PtCoeffs X Y A B) (hc : ∀ j < M, (c j).LipSq Λ)
    (hm : ∀ j < M, (c j).Mono G (N j).GK β γ) {g : X → Y}
    (hg : ∀ x x', ‖g x - g x'‖ ≤ L * ‖x - x'‖) (hgm : FieldMono G a g)
    (A : ℕ → (X → Y) → X → Y)
    (hA : ∀ j ≤ M, ∀ v, S.IsLevel G τ j v → S.IsLevel G τ j (A j v)) :
    ∃ (v : ℕ → X → Y) (y : ℕ → X → Y) (k : ℕ → X → B), v 0 = g ∧
      (∀ j < M, ∀ x, IsOneStep (N j) (c j) (A j (v j)) x (y j x) (k j x)) ∧
      (∀ j < M, ∀ x, v (j + 1) x = (c j).value τ x (y j x) (k j x)) ∧
      ∀ j ≤ M, S.IsLevel G τ j (v j) ∧ S.IsGood G (v j) ∧ S.IsGood G (A j (v j)) := by
  classical
  have hMj : ∀ j ≤ M, (j : ℝ) * τ ≤ T := fun j hj => by
    have : (j : ℝ) ≤ M := by exact_mod_cast hj
    nlinarith
  -- the solution of the one-step problem as a function of the field
  let sol : ℕ → (X → Y) → X → Y × B := fun j v x =>
    if h : ∃ p : Y × B, IsOneStep (N j) (c j) (A j v) x p.1 p.2 then h.choose else (0, 0)
  let v : ℕ → X → Y := fun j =>
    Nat.rec g (fun i w x => (c i).value τ x (sol i w x).1 (sol i w x).2) j
  have hsol : ∀ j < M, S.IsLevel G τ j (v j) → ∀ x,
      IsOneStep (N j) (c j) (A j (v j)) x (sol j (v j) x).1 (sol j (v j) x).2 :=
    fun j hj hv x => by
      obtain ⟨y, k, h, -⟩ := ((hA j hj.le _ hv).isGood hτ (hMj j hj.le)).exists_isOneStep
        (N := N j) (hc j hj) hΛ (hm j hj) hβ hτs x
      have hex : ∃ p : Y × B, IsOneStep (N j) (c j) (A j (v j)) x p.1 p.2 := ⟨(y, k), h⟩
      simp only [sol, dif_pos hex]
      exact hex.choose_spec
  have hlev : ∀ j ≤ M, S.IsLevel G τ j (v j) := by
    intro j
    induction j with
    | zero => exact fun _ => S.isLevel_zero hg hgm τ
    | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      exact (hA j (Nat.le_of_succ_le hj) _ h1).step (hc j hj) hΛ (hm j hj) hβ hγ hτs
        (hMj (j + 1) hj) (hsol j hj h1)
  exact ⟨v, fun j x => (sol j (v j) x).1, fun j x => (sol j (v j) x).2, rfl,
    fun j hj => hsol j hj (hlev j hj.le), fun j _ x => rfl, fun j hj =>
      ⟨hlev j hj, (hlev j hj).isGood hτ (hMj j hj), (hA j hj _ (hlev j hj)).isGood hτ (hMj j hj)⟩⟩

end Step

end StepConst

end APosteriori.OneStep
