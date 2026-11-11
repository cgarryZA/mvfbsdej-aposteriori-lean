/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecSolves

/-!
# The continuation step with the law argument

Let the drivers of the discrete scheme carry integrands in `ℝᵈ ⊕₂ L²(ν)` and let
`C_λ = (1 − λ) C₀ + λ C₁` be the homotopy between two coefficient systems on the tuple space. The
continuation step (Lemma A.1): if the scheme of `C_λ` has a solution for every square-integrable
adapted source and every square-integrable `ℱ₀`-measurable datum, and is stable between sources
with constant `C_s`, then the scheme of `C_{λ+κ}` has a solution for every such source and datum
as soon as

`κ² C_s L_hom² < 1`,   `L_hom² = (L₀ + L₁)² (10 max(1, T) + 4)`,

with `L₀, L₁` the Lipschitz constants of `C₀, C₁` at the nodes and in the terminal bound of
Assumption 2.3, on a grid of horizon `N τ ≤ T`. The step is independent of `λ`.

The step is a Banach fixed point on the state space of the continuation, whose norm is that of
`𝒮_π` without the martingale channel. A state `σ` is sent to the state of the solution of the
level `λ` driven by the source `s + κ δG(σ)`, `κ δG` the source read from `κ (C₁ − C₀)` along the
tuple of `σ`. By the continuation identity a fixed point solves the level `λ + κ`. The map is a
contraction with constant `κ (C_s L_hom²)^{1/2}`: the squared distance of the image states is at
most the stability left-hand side, hence at most `C_s` times the data of the source difference,
and the data of the source difference is at most `κ² L_hom² dist²`. For the last bound
`κ (C₁ − C₀)` has the Lipschitz constant `|κ| (L₀ + L₁)` at the nodes and in the terminal bound of
Assumption 2.3, so by Assumption 2.3 at the nodes and Lemma 2.6 the defect energy at a node is at
most `10 κ² (L₀ + L₁)²` times the node error energy and the terminal energy at most
`4 κ² (L₀ + L₁)²` times `E|δX_N|²`, while
`4 E|δX_N|² + 10 ∑ᵢ τ E|δΘᵢ|²_H ≤ (10 max(1, T) + 4) ‖δσ‖²` for `N τ ≤ T`. So `L_hom` is the
Lipschitz constant of the slot map `Θ' ↦ δG(Θ')` from the `𝒮_π` norm to the perturbation norm:
the Lipschitz constant `L₀ + L₁` of `C₁ − C₀` in Assumption 2.3 times `(10 max(1, T) + 4)^{1/2}`.

## Main definitions

* `homLip` — the squared Lipschitz constant `L_hom² = (L₀ + L₁)² (10 max(1, T) + 4)` of the slot
  map.
* `HVecTuple.WellPosedFor`, `HVecTuple.StableLevel` — solvability of the scheme for every source
  and datum, and stability between sources.

## Main statements

* `HVecTuple.data_sourceOf_stateTuple_le` — the data of the source difference through the state
  distance.
* `HVecTuple.continuation_step_at_of_le` — Lemma A.1 with the law argument at one initial
  datum, for any Lipschitz bound of the source read from the generator increment.
* `HVecTuple.continuation_step_at`, `HVecTuple.continuation_step` — Lemma A.1 with the law
  argument, at one initial datum and at every datum.
-/

open MeasureTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec APosteriori APosteriori.OneStep

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-- The squared Lipschitz constant `L_hom² = (L₀ + L₁)² (10 max(1, T) + 4)` of the slot map of the
continuation, for coefficient systems with the Lipschitz constants `L₀, L₁` at the nodes and in
the terminal bound of Assumption 2.3, on a horizon `T`. -/
noncomputable def homLip (L₀ L₁ T : ℝ) : ℝ := (L₀ + L₁) ^ 2 * (10 * max 1 T + 4)

theorem homLip_nonneg (L₀ L₁ T : ℝ) : 0 ≤ homLip L₀ L₁ T := by
  unfold homLip
  have := le_max_left 1 T
  positivity

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))} {T : ℝ}
  {ℱ : Filtration ℝ mΩ}

/-! ### The source difference through the state distance -/

/-- The real inequality behind the source bound: from `P ≤ 4 L² e + 10 L² S`, `e ≤ A` and
`S ≤ T (A + B) + C`, with `A, B, C ≥ 0`, `P ≤ L² (10 max(1, T) + 4) (A + B + C)`. -/
theorem le_homLip_mul_of_le {P e S A B C L T : ℝ} (h : P ≤ 4 * L ^ 2 * e + 10 * L ^ 2 * S)
    (he : e ≤ A) (hS : S ≤ T * (A + B) + C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    P ≤ L ^ 2 * (10 * max 1 T + 4) * (A + B + C) := by
  have hL : 0 ≤ L ^ 2 := sq_nonneg L
  have hM1 : 1 ≤ max 1 T := le_max_left 1 T
  have hMT : T ≤ max 1 T := le_max_right 1 T
  have e1 : 4 * L ^ 2 * e ≤ 4 * L ^ 2 * A := mul_le_mul_of_nonneg_left he (by positivity)
  have e2 : 10 * L ^ 2 * S ≤ 10 * L ^ 2 * (T * (A + B) + C) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have e3 : T * (A + B) ≤ max 1 T * (A + B) := mul_le_mul_of_nonneg_right hMT (by positivity)
  have e4 : C ≤ max 1 T * C := le_mul_of_one_le_left hC hM1
  have e5 : A ≤ max 1 T * A := le_mul_of_one_le_left hA hM1
  have e6 : 0 ≤ max 1 T * B := mul_nonneg (by linarith) hB
  have e7 : 10 * L ^ 2 * (T * (A + B) + C) ≤ 10 * L ^ 2 * (max 1 T * (A + B) + max 1 T * C) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e8 : 4 * L ^ 2 * A ≤ 4 * L ^ 2 * (A + B + C) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc P ≤ 4 * L ^ 2 * e + 10 * L ^ 2 * S := h
    _ ≤ 4 * L ^ 2 * (A + B + C) + 10 * L ^ 2 * (max 1 T * (A + B) + max 1 T * C) := by linarith
    _ = L ^ 2 * (10 * max 1 T + 4) * (A + B + C) := by ring

/-- **The data of the source difference through the state distance**: for coefficients `C'` with
the Lipschitz constant `L'` at the nodes and in the terminal bound of Assumption 2.3, on a grid of
horizon `N τ ≤ T`, the sources read from `C'` along the tuples of two states differ by
`E|δζ|² + P(δs) ≤ L'² (10 max(1, T) + 4) dist(σ, σ')²`. -/
theorem data_sourceOf_stateTuple_le (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)
    (hNT : (N : ℝ) * D.τ ≤ T) {C' : Coeffs ν n m d} {L : ℝ}
    (hC' : NodeLipschitz ℱ μ T N L C') (σ σ' : HVecStateSpace D n m) :
    (sourceOf hT hD hC' (stateTuple D σ) - sourceOf hT hD hC' (stateTuple D σ')).pζ
        + (sourceOf hT hD hC' (stateTuple D σ) - sourceOf hT hD hC' (stateTuple D σ')).normSq
      ≤ L ^ 2 * (10 * max 1 T + 4) * dist σ σ' ^ 2 := by
  rw [dist_sq_eq]
  exact le_homLip_mul_of_le (data_sourceOf_sub_le hT hD hC' (stateTuple D σ) (stateTuple D σ'))
    (eX_stateTuple_le σ σ' (Fin.last N)) (sum_errNode_stateTuple_le σ σ' hNT) (sq_nonneg _)
    (sq_nonneg _) (sq_nonneg _)

/-! ### Solvability and stability of a level -/

variable (D) in
/-- **The scheme of `C` is solvable for every source and datum**: for every square-integrable
adapted source `s` and every square-integrable `ℱ₀`-measurable datum `ξ₀` there is a vector tuple
solving the scheme of `C` with source `s` and initial value `ξ₀`. -/
def WellPosedFor (C : Coeffs ν n m d) (T : ℝ) : Prop :=
  ∀ (s : HVecPert D n m) (ξ₀ : Fin n → Ω → ℝ), (∀ a, MemLp (ξ₀ a) 2 μ) →
    (∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a)) →
    ∃ Θ : HVecTuple D n m, Θ.Solves C T s ∧ ∀ a, (Θ.fwd a).X 0 = ξ₀ a

variable (D) in
/-- **The scheme of `C` is stable between sources with constant `C_s`**: any two vector tuples
solving it with sources `s₁, s₂` and a common initial value satisfy
`max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|² ≤ C_s (E|ζ₂ − ζ₁|² + P(s₂ − s₁))`. -/
def StableLevel (C : Coeffs ν n m d) (T Cs : ℝ) : Prop :=
  ∀ (Θ Θ' : HVecTuple D n m) (s₁ s₂ : HVecPert D n m), Θ.Solves C T s₁ → Θ'.Solves C T s₂ →
    (∀ a, (Θ.fwd a).X 0 = (Θ'.fwd a).X 0) →
    Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ' ≤ Cs * ((s₂ - s₁).pζ + (s₂ - s₁).normSq)

/-! ### The continuation step -/

/-- **The continuation step at one datum for a source Lipschitz bound** (Lemma A.1, with the law
argument): for coefficient systems `C₀, C₁` with the Lipschitz constants `L₀, L₁` at the nodes and
in the terminal bound of Assumption 2.3, if the scheme of `C_λ = (1 − λ) C₀ + λ C₁` is solvable
with initial value `ξ₀` for every source and stable between sources with constant `C_s ≥ 0`, and
the sources read from `κ (C₁ − C₀)` along the tuples of two states have data at most `A` times
their squared distance, then the scheme of `C_{λ+κ}` is solvable with initial value `ξ₀` for
every source as soon as `C_s A < 1`. -/
theorem continuation_step_at_of_le (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)
    (C₀ C₁ : Coeffs ν n m d) {L₀ L₁ : ℝ} (hC₀ : NodeLipschitz ℱ μ T N L₀ C₀)
    (hC₁ : NodeLipschitz ℱ μ T N L₁ C₁) (l κ : ℝ) {Cs A : ℝ} (hCs : 0 ≤ Cs) (hA : 0 ≤ A)
    {ξ₀ : Fin n → Ω → ℝ}
    (hWP : ∀ s : HVecPert D n m, ∃ Θ : HVecTuple D n m,
      Θ.Solves (C₀.interp C₁ l) T s ∧ ∀ a, (Θ.fwd a).X 0 = ξ₀ a)
    (hSt : StableLevel D (C₀.interp C₁ l) T Cs)
    (hlip : ∀ σ σ' : HVecStateSpace D n m,
      (sourceOf hT hD (hC₀.lincomb hC₁ (-κ) κ) (stateTuple D σ)
          - sourceOf hT hD (hC₀.lincomb hC₁ (-κ) κ) (stateTuple D σ')).pζ
        + (sourceOf hT hD (hC₀.lincomb hC₁ (-κ) κ) (stateTuple D σ)
          - sourceOf hT hD (hC₀.lincomb hC₁ (-κ) κ) (stateTuple D σ')).normSq
      ≤ A * dist σ σ' ^ 2)
    (hsmall : Cs * A < 1) (s : HVecPert D n m) :
    ∃ Θ : HVecTuple D n m, Θ.Solves (C₀.interp C₁ (l + κ)) T s ∧ ∀ a, (Θ.fwd a).X 0 = ξ₀ a := by
  haveI : ∀ i, Fact (D.ℱ i ≤ mΩ) := fun i => ⟨D.le_ambient i⟩
  have hδ := hC₀.lincomb hC₁ (-κ) κ
  have hsol : ∀ σ : HVecStateSpace D n m, ∃ Θ : HVecTuple D n m,
      Θ.Solves (C₀.interp C₁ l) T (s + sourceOf hT hD hδ (stateTuple D σ))
        ∧ ∀ a, (Θ.fwd a).X 0 = ξ₀ a :=
    fun σ => hWP _
  choose sol hsol using hsol
  let Φ : HVecStateSpace D n m → HVecStateSpace D n m := fun σ => stateOf D (sol σ)
  set K : ℝ := Real.sqrt (Cs * A) with hK
  have hA0 : 0 ≤ Cs * A := mul_nonneg hCs hA
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K ^ 2 = Cs * A := Real.sq_sqrt hA0
  have hK1 : K < 1 := (Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact hsmall)
  have hΦ : ∀ σ₁ σ₂, dist (Φ σ₁) (Φ σ₂) ≤ K * dist σ₁ σ₂ := by
    intro σ₁ σ₂
    have hst := hSt (sol σ₁) (sol σ₂) _ _ (hsol σ₁).1 (hsol σ₂).1
      (fun a => by rw [(hsol σ₁).2, (hsol σ₂).2])
    rw [HVecPert.data_add_sub] at hst
    have hdata := hlip σ₂ σ₁
    rw [dist_comm σ₂ σ₁] at hdata
    have hd := dist_stateOf_sq_le (sol σ₁) (sol σ₂)
    have hM := (sol σ₁).eMN_nonneg (sol σ₂)
    have hbound : dist (Φ σ₁) (Φ σ₂) ^ 2 ≤ (K * dist σ₁ σ₂) ^ 2 := by
      rw [mul_pow, hKsq]
      have := mul_le_mul_of_nonneg_left hdata hCs
      calc dist (Φ σ₁) (Φ σ₂) ^ 2
          ≤ (sol σ₁).Xmax (sol σ₂) + (sol σ₁).Ymax (sol σ₂) + (sol σ₁).SZU (sol σ₂) := hd
        _ ≤ Cs * (A * dist σ₁ σ₂ ^ 2) := by linarith
        _ = Cs * A * dist σ₁ σ₂ ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg hK0 dist_nonneg) two_ne_zero).mp hbound
  have hcon : ContractingWith (Real.toNNReal K) Φ :=
    ⟨Real.toNNReal_lt_one.mpr hK1, LipschitzWith.of_dist_le' hΦ⟩
  haveI : Nonempty (HVecStateSpace D n m) := ⟨0⟩
  let σs : HVecStateSpace D n m := ContractingWith.fixedPoint Φ hcon
  have hfix : Φ σs = σs := hcon.fixedPoint_isFixedPt
  refine ⟨sol σs, ?_, (hsol σs).2⟩
  have hstate : (sol σs).StateAEEq (stateTuple D σs) := stateAEEq_of_stateOf_eq (sol σs) hfix
  have hsolve : (sol σs).Solves (C₀.interp C₁ l) T (s + sourceOf hT hD hδ (sol σs)) :=
    (hsol σs).1.congr_source ((sourceOf_congr hT hD hδ hstate).symm.add_left s)
  exact (solves_interp_add_iff hT hD C₀ C₁ l κ hδ).mpr hsolve

/-- **The continuation step at one datum** (Lemma A.1, with the law argument): on a grid of
horizon `N τ ≤ T`, for coefficient systems `C₀, C₁` with the Lipschitz constants `L₀, L₁` at the
nodes and in the terminal bound of Assumption 2.3, if the scheme of `C_λ = (1 − λ) C₀ + λ C₁` is
solvable with initial value `ξ₀` for every source and stable between sources with constant
`C_s ≥ 0`, then the scheme of `C_{λ+κ}` is solvable with initial value `ξ₀` for every source, for
every `κ` with `κ² C_s L_hom² < 1`, `L_hom² = (L₀ + L₁)² (10 max(1, T) + 4)`. -/
theorem continuation_step_at (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T) (hNT : (N : ℝ) * D.τ ≤ T)
    (C₀ C₁ : Coeffs ν n m d) {L₀ L₁ : ℝ} (hC₀ : NodeLipschitz ℱ μ T N L₀ C₀)
    (hC₁ : NodeLipschitz ℱ μ T N L₁ C₁) (l κ : ℝ) {Cs : ℝ} (hCs : 0 ≤ Cs)
    {ξ₀ : Fin n → Ω → ℝ}
    (hWP : ∀ s : HVecPert D n m, ∃ Θ : HVecTuple D n m,
      Θ.Solves (C₀.interp C₁ l) T s ∧ ∀ a, (Θ.fwd a).X 0 = ξ₀ a)
    (hSt : StableLevel D (C₀.interp C₁ l) T Cs)
    (hsmall : κ ^ 2 * (Cs * homLip L₀ L₁ T) < 1) (s : HVecPert D n m) :
    ∃ Θ : HVecTuple D n m, Θ.Solves (C₀.interp C₁ (l + κ)) T s ∧ ∀ a, (Θ.fwd a).X 0 = ξ₀ a := by
  have hLδ2 : (|-κ| * L₀ + |κ| * L₁) ^ 2 * (10 * max 1 T + 4) = κ ^ 2 * homLip L₀ L₁ T := by
    rw [abs_neg, homLip, ← mul_add, mul_pow, sq_abs]
    ring
  refine continuation_step_at_of_le hT hD C₀ C₁ hC₀ hC₁ l κ hCs
    (mul_nonneg (sq_nonneg κ) (homLip_nonneg L₀ L₁ T)) hWP hSt (fun σ σ' => ?_)
    (by linarith [show Cs * (κ ^ 2 * homLip L₀ L₁ T) = κ ^ 2 * (Cs * homLip L₀ L₁ T) by ring]) s
  have h := data_sourceOf_stateTuple_le hT hD hNT (hC₀.lincomb hC₁ (-κ) κ) σ σ'
  rwa [hLδ2] at h

/-- **The continuation step** (Lemma A.1, with the law argument): on a grid of horizon
`N τ ≤ T`, for coefficient systems `C₀, C₁` with the Lipschitz constants `L₀, L₁` at the nodes
and in the terminal bound of Assumption 2.3, if the scheme of `C_λ = (1 − λ) C₀ + λ C₁` is solvable
for every source and datum and stable between sources with constant `C_s ≥ 0`, then the scheme of
`C_{λ+κ}` is solvable for every source and datum, for every `κ` with `κ² C_s L_hom² < 1`,
`L_hom² = (L₀ + L₁)² (10 max(1, T) + 4)`. -/
theorem continuation_step (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T) (hNT : (N : ℝ) * D.τ ≤ T)
    (C₀ C₁ : Coeffs ν n m d) {L₀ L₁ : ℝ} (hC₀ : NodeLipschitz ℱ μ T N L₀ C₀)
    (hC₁ : NodeLipschitz ℱ μ T N L₁ C₁) (l κ : ℝ) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hWP : WellPosedFor D (C₀.interp C₁ l) T) (hSt : StableLevel D (C₀.interp C₁ l) T Cs)
    (hsmall : κ ^ 2 * (Cs * homLip L₀ L₁ T) < 1) :
    WellPosedFor D (C₀.interp C₁ (l + κ)) T := fun s ξ₀ hξ hξm =>
  continuation_step_at hT hD hNT C₀ C₁ hC₀ hC₁ l κ hCs (fun s => hWP s ξ₀ hξ hξm) hSt hsmall s

end HVecTuple

end APosteriori.CoupledFBSDEJ
