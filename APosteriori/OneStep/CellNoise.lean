/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The noise of one cell and the one-step problem

Let `X` and `Y` be Hilbert spaces, `G : X → Y` a continuous linear map and `τ > 0` a cell length.
The noise of one cell consists of two linear maps `N_X : A → L²(P; X)` and `N_Y : B → L²(P; Y)`
defined on Hilbert spaces of deterministic noise coefficients, with centred values and
`⟪N a, N a'⟫ = τ ⟪a, a'⟫`, and of a map `G_K : A → B` with `G ∘ N_X a = N_Y (G_K a)`. For a Lévy
driver, `A = ℝ^{n×d} × L²(ν; ℝⁿ)`, `B = ℝ^{m×d} × L²(ν; ℝᵐ)` and
`N (σ, h) = σ ΔW + ∫ h dÑ` on the cell.

For coefficients `c = (b, s, f)` of a state `x ∈ X`, a value `y ∈ Y` and a noise coefficient
`k ∈ B`, and a field `v : X → Y`, the one-step problem at `x` asks for deterministic `(y, k)` with

`X' = x + τ b(x, y, k) + N_X s(x, y, k)`,   `v(X') = y + N_Y k + ΔM`,

where `ΔM` is centred and orthogonal to the noise. The value of the next field at `x` is
`y + τ f(x, y, k)`.

## Main definitions

* `CellNoise` — the noise of one cell.
* `PtCoeffs`, `PtCoeffs.LipSq`, `PtCoeffs.Mono` — coefficients without law dependence, their
  Lipschitz bound and their monotonicity.
* `CellNoise.next`, `IsOneStep` — the state after one step and the one-step problem.
* `CellNoise.IsProj`, `CellNoise.resid` — the projection of a square-integrable variable on the
  constants and the noise, and its residual.
* `fieldLp` — the composition `v ∘ U` in `L²`.

## Main statements

* `CellNoise.norm_const_add_NX_sq` — `E|x + N_X a|² = |x|² + τ ‖a‖²`.
* `CellNoise.IsProj.norm_sq` — `E|V|² = |y|² + τ ‖k‖² + E|ΔM|²`.
* `isOneStep_iff_isProj` — the one-step problem as a projection in `L²`.
-/

namespace APosteriori.OneStep

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {X Y A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-! ### Constants in `L²` -/

section Const

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- `⟪c, V⟫ = ⟪c, E V⟫` in `L²` for a constant `c`. -/
theorem inner_const_left (c : X) (V : Lp X 2 P) :
    inner ℝ (Lp.const 2 P c) V = inner ℝ c (∫ ω, V ω ∂P) := by
  rw [← integral_inner ((Lp.memLp V).integrable one_le_two), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const (p := 2) (μ := P) c] with ω h
  rw [h]; rfl

theorem integral_const_lp (c : X) : ∫ ω, Lp.const 2 P c ω ∂P = c := by
  rw [integral_congr_ae (Lp.coeFn_const (p := 2) (μ := P) c)]
  simp

theorem inner_const_const (c c' : X) :
    inner ℝ (Lp.const 2 P c) (Lp.const 2 P c') = inner ℝ c c' := by
  rw [inner_const_left, integral_const_lp]

theorem norm_const_sq (c : X) : ‖Lp.const 2 P c‖ ^ 2 = ‖c‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_const_const, real_inner_self_eq_norm_sq]

omit [CompleteSpace X] [CompleteSpace Y] in
theorem compLp_const (G : X →L[ℝ] Y) (c : X) : G.compLp (Lp.const 2 P c) = Lp.const 2 P (G c) := by
  refine Lp.ext ?_
  filter_upwards [G.coeFn_compLp (Lp.const 2 P c), Lp.coeFn_const (p := 2) (μ := P) c,
    Lp.coeFn_const (p := 2) (μ := P) (G c)] with ω h1 h2 h3
  rw [h1, h2, h3]; rfl

end Const

/-! ### The noise of one cell -/

/-- The noise of one cell of length `τ`, for a coupling map `G : X → Y`: linear maps `N_X`, `N_Y`
from Hilbert spaces `A`, `B` of deterministic noise coefficients to `L²(P; X)` and `L²(P; Y)`, with
centred values and `⟪N a, N a'⟫ = τ ⟪a, a'⟫`, and the coupling map `G_K : A → B` with
`G ∘ N_X a = N_Y (G_K a)`. -/
structure CellNoise (P : Measure Ω) (G : X →L[ℝ] Y) (A B : Type*) [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] (τ : ℝ) where
  /-- The noise with values in the forward space. -/
  NX : A →L[ℝ] Lp X 2 P
  /-- The noise with values in the backward space. -/
  NY : B →L[ℝ] Lp Y 2 P
  /-- The coupling map on the noise coefficients. -/
  GK : A →L[ℝ] B
  τ_pos : 0 < τ
  inner_NX : ∀ a a', inner ℝ (NX a) (NX a') = τ * inner ℝ a a'
  inner_NY : ∀ k k', inner ℝ (NY k) (NY k') = τ * inner ℝ k k'
  integral_NX : ∀ a, ∫ ω, NX a ω ∂P = 0
  integral_NY : ∀ k, ∫ ω, NY k ω ∂P = 0
  comp_NX : ∀ a, G.compLp (NX a) = NY (GK a)

/-- Coefficients of the one-step problem without law dependence: the drift `b`, the noise
coefficient `s` and the driver `f`, functions of the state, the value and the noise coefficient of
the value. -/
structure PtCoeffs (X Y A B : Type*) where
  /-- The drift. -/
  b : X → Y → B → X
  /-- The noise coefficient of the state. -/
  s : X → Y → B → A
  /-- The driver. -/
  f : X → Y → B → Y

/-- The Lipschitz bound `|δb|² + ‖δs‖² + |δf|² ≤ Λ (|δx|² + |δy|² + ‖δk‖²)`. -/
def PtCoeffs.LipSq (c : PtCoeffs X Y A B) (Λ : ℝ) : Prop :=
  ∀ x x' y y' k k', ‖c.b x y k - c.b x' y' k'‖ ^ 2 + ‖c.s x y k - c.s x' y' k'‖ ^ 2
      + ‖c.f x y k - c.f x' y' k'‖ ^ 2
    ≤ Λ * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2)

/-- The monotonicity
`⟪G δb, δy⟫ + ⟪G_K δs, δk⟫ − ⟪δf, G δx⟫ ≤ −β (|δy|² + ‖δk‖²) − γ |δx|²`. -/
def PtCoeffs.Mono (c : PtCoeffs X Y A B) (G : X →L[ℝ] Y) (GK : A →L[ℝ] B) (β γ : ℝ) : Prop :=
  ∀ x x' y y' k k', inner ℝ (G (c.b x y k - c.b x' y' k')) (y - y')
      + inner ℝ (GK (c.s x y k - c.s x' y' k')) (k - k')
      - inner ℝ (c.f x y k - c.f x' y' k') (G (x - x'))
    ≤ -β * (‖y - y'‖ ^ 2 + ‖k - k'‖ ^ 2) - γ * ‖x - x'‖ ^ 2

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : X →L[ℝ] Y} {τ : ℝ}

namespace CellNoise

variable (N : CellNoise P G A B τ)

omit [CompleteSpace X] [CompleteSpace Y] [IsProbabilityMeasure P] in
theorem norm_NX_sq (a : A) : ‖N.NX a‖ ^ 2 = τ * ‖a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, N.inner_NX, real_inner_self_eq_norm_sq]

omit [CompleteSpace X] [CompleteSpace Y] [IsProbabilityMeasure P] in
theorem norm_NY_sq (k : B) : ‖N.NY k‖ ^ 2 = τ * ‖k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, N.inner_NY, real_inner_self_eq_norm_sq]

omit [CompleteSpace Y] in
theorem inner_const_NX (c : X) (a : A) : inner ℝ (Lp.const 2 P c) (N.NX a) = 0 := by
  rw [inner_const_left, N.integral_NX, inner_zero_right]

omit [CompleteSpace X] in
theorem inner_const_NY (c : Y) (k : B) : inner ℝ (Lp.const 2 P c) (N.NY k) = 0 := by
  rw [inner_const_left, N.integral_NY, inner_zero_right]

omit [CompleteSpace Y] in
/-- `E|x + N_X a|² = |x|² + τ ‖a‖²`. -/
theorem norm_const_add_NX_sq (x : X) (a : A) :
    ‖Lp.const 2 P x + N.NX a‖ ^ 2 = ‖x‖ ^ 2 + τ * ‖a‖ ^ 2 := by
  rw [norm_add_sq_real, N.inner_const_NX, norm_const_sq, N.norm_NX_sq]; ring

omit [CompleteSpace X] [CompleteSpace Y] [IsProbabilityMeasure P] in
/-- The coupling map on the noise coefficients is bounded by `‖G‖`. -/
theorem norm_GK_le (a : A) : ‖N.GK a‖ ≤ ‖G‖ * ‖a‖ := by
  have h1 : ‖N.NY (N.GK a)‖ ≤ ‖G‖ * ‖N.NX a‖ := by
    rw [← N.comp_NX]; exact G.norm_compLp_le _
  have h2 : ‖N.NY (N.GK a)‖ ^ 2 ≤ (‖G‖ * ‖N.NX a‖) ^ 2 := by gcongr
  rw [mul_pow, N.norm_NY_sq, N.norm_NX_sq] at h2
  have h3 : ‖N.GK a‖ ^ 2 ≤ (‖G‖ * ‖a‖) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ N.τ_pos
    rw [mul_pow]; linarith
  exact le_of_sq_le_sq h3 (by positivity)

/-- The state `x + τ b(x, y, k) + N_X s(x, y, k)` after one step from `x`. -/
noncomputable def next (c : PtCoeffs X Y A B) (x : X) (y : Y) (k : B) : Lp X 2 P :=
  Lp.const 2 P (x + τ • c.b x y k) + N.NX (c.s x y k)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The difference of two states after one step. -/
theorem next_sub (c : PtCoeffs X Y A B) (x x' : X) (y y' : Y) (k k' : B) :
    N.next c x y k - N.next c x' y' k'
      = Lp.const 2 P (x - x' + τ • (c.b x y k - c.b x' y' k'))
        + N.NX (c.s x y k - c.s x' y' k') := by
  have h : x - x' + τ • (c.b x y k - c.b x' y' k')
      = (x + τ • c.b x y k) - (x' + τ • c.b x' y' k') := by rw [smul_sub]; abel
  rw [next, next, h, map_sub, map_sub]; abel

/-- `(y, k)` is the projection of `V ∈ L²(P; Y)` on the constants and the noise: `E V = y` and
`⟪N_Y κ, V⟫ = τ ⟪κ, k⟫` for every noise coefficient `κ`. -/
structure IsProj (V : Lp Y 2 P) (y : Y) (k : B) : Prop where
  mean : ∫ ω, V ω ∂P = y
  noise : ∀ κ, inner ℝ (N.NY κ) V = τ * inner ℝ κ k

/-- The residual `ΔM = V − y − N_Y k`. -/
noncomputable def resid (V : Lp Y 2 P) (y : Y) (k : B) : Lp Y 2 P :=
  V - Lp.const 2 P y - N.NY k

omit [CompleteSpace X] [CompleteSpace Y] in
theorem resid_sub (V V' : Lp Y 2 P) (y y' : Y) (k k' : B) :
    N.resid (V - V') (y - y') (k - k') = N.resid V y k - N.resid V' y' k' := by
  simp only [resid, map_sub]; abel

namespace IsProj

variable {N} {V V' : Lp Y 2 P} {y y' : Y} {k k' : B}

omit [CompleteSpace X] in
theorem inner_const (h : N.IsProj V y k) (c : Y) :
    inner ℝ (Lp.const 2 P c) V = inner ℝ c y := by rw [inner_const_left, h.mean]

omit [CompleteSpace X] [CompleteSpace Y] in
theorem sub (h : N.IsProj V y k) (h' : N.IsProj V' y' k') :
    N.IsProj (V - V') (y - y') (k - k') where
  mean := by
    rw [← h.mean, ← h'.mean, ← integral_sub ((Lp.memLp V).integrable one_le_two)
      ((Lp.memLp V').integrable one_le_two)]
    exact integral_congr_ae (Lp.coeFn_sub V V')
  noise κ := by rw [inner_sub_right, h.noise, h'.noise, inner_sub_right]; ring

omit [CompleteSpace X] in
/-- `E|V|² = |y|² + τ ‖k‖² + E|ΔM|²`. -/
theorem norm_sq (h : N.IsProj V y k) :
    ‖V‖ ^ 2 = ‖y‖ ^ 2 + τ * ‖k‖ ^ 2 + ‖N.resid V y k‖ ^ 2 := by
  have e1 : inner ℝ V (Lp.const 2 P y) = ‖y‖ ^ 2 := by
    rw [real_inner_comm, h.inner_const, real_inner_self_eq_norm_sq]
  have e2 : inner ℝ V (N.NY k) = τ * ‖k‖ ^ 2 := by
    rw [real_inner_comm, h.noise, real_inner_self_eq_norm_sq]
  rw [resid, norm_sub_sq_real, norm_sub_sq_real, inner_sub_left, e1, e2, N.inner_const_NY,
    norm_const_sq, N.norm_NY_sq]
  ring

omit [CompleteSpace X] [CompleteSpace Y] [IsProbabilityMeasure P] in
/-- The projection determines the value and the noise coefficient. -/
theorem unique (h : N.IsProj V y k) (h' : N.IsProj V y' k') : y = y' ∧ k = k' := by
  refine ⟨h.mean.symm.trans h'.mean, ?_⟩
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_right]
  have := (h.noise (k - k')).symm.trans (h'.noise (k - k'))
  have := mul_left_cancel₀ N.τ_pos.ne' this
  linarith

omit [CompleteSpace X] in
/-- For `U = x + N_X a`, `⟪G U, V⟫ = ⟪G x, y⟫ + τ ⟪G_K a, k⟫`. -/
theorem inner_comp (h : N.IsProj V y k) (x : X) (a : A) :
    inner ℝ (G.compLp (Lp.const 2 P x + N.NX a)) V
      = inner ℝ (G x) y + τ * inner ℝ (N.GK a) k := by
  have e : G.compLp (Lp.const 2 P x + N.NX a) = Lp.const 2 P (G x) + N.NY (N.GK a) := by
    rw [← N.comp_NX, ← compLp_const G x]
    exact (G.compLpL 2 P).map_add _ _
  rw [e, inner_add_left, h.inner_const, h.noise]

end IsProj

omit [CompleteSpace X] [IsProbabilityMeasure P] in
/-- Every square-integrable variable has a projection on the constants and the noise. -/
theorem exists_isProj [CompleteSpace B] (V : Lp Y 2 P) : ∃ y k, N.IsProj V y k := by
  refine ⟨∫ ω, V ω ∂P, τ⁻¹ • ContinuousLinearMap.adjoint N.NY V, rfl, fun κ => ?_⟩
  rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right, ← mul_assoc,
    mul_inv_cancel₀ N.τ_pos.ne', one_mul]

end CellNoise

/-! ### The one-step problem -/

section Field

variable {K : NNReal} {v : X → Y}

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
theorem memLp_comp_of_lipschitz (hv : LipschitzWith K v) (U : Lp X 2 P) :
    MemLp (fun ω => v (U ω)) 2 P := by
  have h1 : MemLp (fun ω => v (U ω) - v 0) 2 P := by
    refine (Lp.memLp U).of_le_mul (c := K)
      ((hv.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U)).sub
        aestronglyMeasurable_const) (Filter.Eventually.of_forall fun ω => ?_)
    simpa using hv.norm_sub_le (U ω) 0
  refine (h1.add (memLp_const (v 0))).ae_eq (Filter.Eventually.of_forall fun ω => ?_)
  simp

/-- The composition `v ∘ U` of a Lipschitz field with a square-integrable variable, in `L²`. -/
noncomputable def fieldLp (hv : LipschitzWith K v) (U : Lp X 2 P) : Lp Y 2 P :=
  (memLp_comp_of_lipschitz hv U).toLp _

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
theorem coeFn_fieldLp (hv : LipschitzWith K v) (U : Lp X 2 P) :
    fieldLp hv U =ᵐ[P] fun ω => v (U ω) := MemLp.coeFn_toLp _

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
theorem norm_fieldLp_sub_le (hv : LipschitzWith K v) (U U' : Lp X 2 P) :
    ‖fieldLp hv U - fieldLp hv U'‖ ≤ K * ‖U - U'‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (fieldLp hv U) (fieldLp hv U'), Lp.coeFn_sub U U',
    coeFn_fieldLp hv U, coeFn_fieldLp hv U'] with ω h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]
  exact hv.norm_sub_le _ _

end Field

/-- **The one-step problem** at `x`: for `X' = x + τ b(x, y, k) + N_X s(x, y, k)`, the pair `(y, k)`
is the projection of `v(X')` on the constants and the noise of the cell. -/
structure IsOneStep (N : CellNoise P G A B τ) (c : PtCoeffs X Y A B) (v : X → Y) (x : X) (y : Y)
    (k : B) : Prop where
  mean : ∫ ω, v (N.next c x y k ω) ∂P = y
  noise : ∀ κ, ∫ ω, inner ℝ (N.NY κ ω) (v (N.next c x y k ω)) ∂P = τ * inner ℝ κ k

omit [CompleteSpace X] [CompleteSpace Y] in
/-- For a Lipschitz field the one-step problem is a projection in `L²`. -/
theorem isOneStep_iff_isProj {N : CellNoise P G A B τ} {c : PtCoeffs X Y A B} {K : NNReal}
    {v : X → Y} (hv : LipschitzWith K v) {x : X} {y : Y} {k : B} :
    IsOneStep N c v x y k ↔ N.IsProj (fieldLp hv (N.next c x y k)) y k := by
  have e1 : ∫ ω, fieldLp hv (N.next c x y k) ω ∂P = ∫ ω, v (N.next c x y k ω) ∂P :=
    integral_congr_ae (coeFn_fieldLp hv _)
  have e2 : ∀ κ, inner ℝ (N.NY κ) (fieldLp hv (N.next c x y k))
      = ∫ ω, inner ℝ (N.NY κ ω) (v (N.next c x y k ω)) ∂P := fun κ => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fieldLp hv (N.next c x y k)] with ω h
    rw [h]
  exact ⟨fun h => ⟨e1.trans h.mean, fun κ => (e2 κ).trans (h.noise κ)⟩,
    fun h => ⟨e1.symm.trans h.mean, fun κ => (e2 κ).symm.trans (h.noise κ)⟩⟩

end APosteriori.OneStep
