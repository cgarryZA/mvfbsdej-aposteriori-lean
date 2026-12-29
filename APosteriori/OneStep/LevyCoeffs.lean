/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.FrozenLaw.Pointwise
import APosteriori.OneStep.Fields
import APosteriori.OneStep.LevyCell
import MVFBSDEJ.WellPosedness.Remarks.Margin

/-!
# The one-step problem of the scheme of a Lévy driver

At a fixed time and law, coefficients satisfying the pointwise Lipschitz and `G`-monotonicity
conditions with constants `L, β₁, β₂` are coefficients of the one-step problem: with
`k = (z, u)` and `s = (σ, h)` they satisfy `LipSq` with `Λ = 4 L²`, and `Mono` with
`(β₁ / c_G, 0)` where `Gᵀ` is coercive and `(0, β₂ / c_G)` where `G` is. The admissible constant
patterns and the full rank of `G` leave no other case. So the backward recursion on the cells of
the driver has fields satisfying the invariant, with constants independent of the grid.

## Main definitions

* `ptCoeffs` — the coefficients of the one-step problem at a time and a law.

## Main statements

* `lipSq_ptCoeffs`, `mono_ptCoeffs_backward`, `mono_ptCoeffs_forward` — the hypotheses.
* `exists_regime` — the monotonicity constants from the admissible constants and full rank.
* `exists_levy_fields` — the fields of the scheme on the cells of a Lévy driver.
* `pointwiseHyps_linear` — a linear system satisfying the pointwise conditions.
-/

universe u v w

open MeasureTheory ProbabilityTheory WithLp MVFBSDEJ.Law MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.System APosteriori.CoupledFBSDEJ APosteriori.FrozenLaw
  LevyStochCalc.Driver

namespace APosteriori.OneStep

section Coefficients

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-- The coefficients of the one-step problem at the time `t` and the law `μ`, with
`k = (z, u)` and `s = (σ, h)`. -/
noncomputable def ptCoeffs (C : Coeffs ν n m d) (t : ℝ) (μ : P2 (TupleH ν n m d)) :
    PtCoeffs (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
      (WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
      (WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)) where
  b x y k := C.b t (x, y, k.fst, k.snd) μ
  s x y k := toLp 2 (C.σ t (x, y, k.fst, k.snd) μ, C.h t (x, y, k.fst, k.snd) μ)
  f x y k := C.f t (x, y, k.fst, k.snd) μ

variable {G : Matrix (Fin m) (Fin n) ℝ} {L α β₁ β₂ cG : ℝ} {C : Coeffs ν n m d}

/-- The Lipschitz bound with `Λ = 4 L²`. -/
theorem lipSq_ptCoeffs (h : PointwiseHyps G L α β₁ β₂ C) (t : ℝ) (μ : P2 (TupleH ν n m d)) :
    (ptCoeffs C t μ).LipSq (4 * L ^ 2) := by
  intro x x' y y' k k'
  have h1 := h.lip t (x, y, k.fst, k.snd) (x', y', k'.fst, k'.snd) μ μ
  have h2 := tupleNorm_sq_le ((x, y, k.fst, k.snd) - (x', y', k'.fst, k'.snd) : TupleH ν n m d)
  have ek : ‖k - k'‖ ^ 2 = ‖k.fst - k'.fst‖ ^ 2 + ‖k.snd - k'.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  have es : ‖(ptCoeffs C t μ).s x y k - (ptCoeffs C t μ).s x' y' k'‖ ^ 2
      = ‖C.σ t (x, y, k.fst, k.snd) μ - C.σ t (x', y', k'.fst, k'.snd) μ‖ ^ 2
        + ‖C.h t (x, y, k.fst, k.snd) μ - C.h t (x', y', k'.fst, k'.snd) μ‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  have h3 : channelSq ((x, y, k.fst, k.snd) - (x', y', k'.fst, k'.snd) : TupleH ν n m d)
      = ‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2 + ‖k.fst - k'.fst‖ ^ 2 + ‖k.snd - k'.snd‖ ^ 2 := rfl
  rw [h3] at h2
  have key : ∀ {p q r s M : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 ≤ s → p + q + r + s ≤ M →
      p ^ 2 + (q ^ 2 + r ^ 2) + s ^ 2 ≤ M ^ 2 := fun hp hq hr hs hM => by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hM 2)
    nlinarith [mul_nonneg hp hq, mul_nonneg hp hr, mul_nonneg hp hs, mul_nonneg hq hr,
      mul_nonneg hq hs, mul_nonneg hr hs]
  have h4 := key (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h1
  rw [es, ek]
  refine h4.trans ?_
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg L)]

/-- The pairing of the one-step problem is the interior pairing. -/
theorem pairing_ptCoeffs (h : PointwiseHyps G L α β₁ β₂ C) (t : ℝ) (μ : P2 (TupleH ν n m d))
    (x x' : EuclideanSpace ℝ (Fin n)) (y y' : EuclideanSpace ℝ (Fin m))
    (k k' : WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)) :
    inner ℝ (GX G ((ptCoeffs C t μ).b x y k - (ptCoeffs C t μ).b x' y' k')) (y - y')
        + inner ℝ (couplingWithLp ν d G ((ptCoeffs C t μ).s x y k - (ptCoeffs C t μ).s x' y' k'))
          (k - k')
        - inner ℝ ((ptCoeffs C t μ).f x y k - (ptCoeffs C t μ).f x' y' k') (GX G (x - x'))
      ≤ -β₁ * (‖ContinuousLinearMap.adjoint (GX G) (y - y')‖ ^ 2
          + ‖ContinuousLinearMap.adjoint (GZ G) (k.fst - k'.fst)‖ ^ 2
          + ‖ContinuousLinearMap.adjoint (GU G ν) (k.snd - k'.snd)‖ ^ 2)
        - β₂ * ‖GX G (x - x')‖ ^ 2 := by
  have h1 := h.mono t (x, y, k.fst, k.snd) (x', y', k'.fst, k'.snd) μ μ
  refine le_trans (le_of_eq ?_) h1
  rw [WithLp.prod_inner_apply]
  simp only [interiorPairing, diagDiff, ContinuousLinearMap.adjoint_inner_right, inner_neg_left]
  change _ + (inner ℝ (GZ G _) (k.fst - k'.fst) + inner ℝ (GU G ν _) (k.snd - k'.snd)) - _ = _
  change inner ℝ (GX G (C.b t (x, y, k.fst, k.snd) μ - C.b t (x', y', k'.fst, k'.snd) μ)) (y - y')
      + (inner ℝ (GZ G (C.σ t (x, y, k.fst, k.snd) μ - C.σ t (x', y', k'.fst, k'.snd) μ))
          (k.fst - k'.fst)
        + inner ℝ (GU G ν (C.h t (x, y, k.fst, k.snd) μ - C.h t (x', y', k'.fst, k'.snd) μ))
          (k.snd - k'.snd))
      - inner ℝ (C.f t (x, y, k.fst, k.snd) μ - C.f t (x', y', k'.fst, k'.snd) μ)
        (GX G (x - x')) = _
  ring

/-- The monotonicity with `(β₁ / c_G, 0)` where `|y|² ≤ c_G |Gᵀ y|²`. -/
theorem mono_ptCoeffs_backward (h : PointwiseHyps G L α β₁ β₂ C) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hcG : 0 < cG) (hG : GCoerciveBackward (GX G) cG) (t : ℝ) (μ : P2 (TupleH ν n m d)) :
    (ptCoeffs C t μ).Mono (GX G) (couplingWithLp ν d G) (β₁ / cG) 0 := by
  intro x x' y y' k k'
  refine (pairing_ptCoeffs h t μ x x' y y' k k').trans ?_
  have ek : ‖k - k'‖ ^ 2 = ‖k.fst - k'.fst‖ ^ 2 + ‖k.snd - k'.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  have h1 := hG (y - y')
  have h2 := gCoerciveBackward_GZ (d := d) hG (k.fst - k'.fst)
  have h3 := gCoerciveBackward_GU (ν := ν) hG (k.snd - k'.snd)
  have h4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3)
    (div_nonneg hβ₁ hcG.le)
  have h5 := mul_nonneg hβ₂ (sq_nonneg ‖GX G (x - x')‖)
  rw [← mul_add, ← mul_add, ← mul_assoc, div_mul_cancel₀ _ hcG.ne'] at h4
  rw [ek]
  linarith

/-- The monotonicity with `(0, β₂ / c_G)` where `|x|² ≤ c_G |G x|²`. -/
theorem mono_ptCoeffs_forward (h : PointwiseHyps G L α β₁ β₂ C) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hcG : 0 < cG) (hG : GCoerciveForward (GX G) cG) (t : ℝ) (μ : P2 (TupleH ν n m d)) :
    (ptCoeffs C t μ).Mono (GX G) (couplingWithLp ν d G) 0 (β₂ / cG) := by
  intro x x' y y' k k'
  refine (pairing_ptCoeffs h t μ x x' y y' k k').trans ?_
  have h4 := mul_le_mul_of_nonneg_left (hG (x - x')) (div_nonneg hβ₂ hcG.le)
  rw [← mul_assoc, div_mul_cancel₀ _ hcG.ne'] at h4
  have h5 := mul_nonneg hβ₁ (add_nonneg (add_nonneg
    (sq_nonneg ‖ContinuousLinearMap.adjoint (GX G) (y - y')‖)
    (sq_nonneg ‖ContinuousLinearMap.adjoint (GZ G) (k.fst - k'.fst)‖))
    (sq_nonneg ‖ContinuousLinearMap.adjoint (GU G ν) (k.snd - k'.snd)‖))
  linarith

/-- **The two regimes.** For a full-rank `G` and admissible constants there are `β, γ, a ≥ 0` with
`β > 0`, or `γ > 0` and `a > 0`, such that coefficients with the pointwise conditions satisfy the
monotonicity of the one-step problem with `(β, γ)` and the terminal one with `a`. -/
theorem exists_regime (ν : Measure E) (d : ℕ) (hc : Constants n m α β₁ β₂)
    (hG : G.rank = min m n) (L : ℝ) :
    ∃ β γ a : ℝ, 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ a ∧ (0 < β ∨ (0 < γ ∧ 0 < a)) ∧
      ∀ C : Coeffs ν n m d, PointwiseHyps G L α β₁ β₂ C →
        (∀ t μ, (ptCoeffs C t μ).Mono (GX G) (couplingWithLp ν d G) β γ) ∧
        ∀ ρ, FieldMono (GX G) a fun x => C.g x ρ := by
  set cG := (sMin G ^ 2)⁻¹ + 1 with hcGdef
  have hcG : 0 < cG := by positivity
  have h1 := hc.β₁_nonneg
  have h2 := hc.β₂_nonneg
  have hle : ∀ t : ℝ, 0 ≤ t → (sMin G ^ 2)⁻¹ * t ≤ cG * t := fun t ht => by
    rw [hcGdef]; nlinarith
  have hinner : ∀ C : Coeffs ν n m d, PointwiseHyps G L α β₁ β₂ C → ∀ x x' ρ,
      α * ‖GX G (x - x')‖ ^ 2 ≤ inner ℝ (GX G (x - x')) (C.g x ρ - C.g x' ρ) :=
    fun C h x x' ρ => by rw [real_inner_comm]; exact h.mono_g x x' ρ ρ
  by_cases hI : m ≤ n ∧ 0 < β₁
  · have hb : GCoerciveBackward (GX G) cG := fun y =>
      (gCoerciveBackward_of_rank hG hI.1 y).trans (hle _ (sq_nonneg _))
    refine ⟨β₁ / cG, 0, 0, by positivity, le_rfl, le_rfl, Or.inl (div_pos hI.2 hcG),
      fun C h => ⟨fun t μ => mono_ptCoeffs_backward h h1 h2 hcG hb t μ, fun ρ x x' => ?_⟩⟩
    rw [zero_mul]
    exact (mul_nonneg hc.α_nonneg (sq_nonneg _)).trans (hinner C h x x' ρ)
  · have h3 : n ≤ m ∧ 0 < α ∧ 0 < β₂ := by
      rcases lt_trichotomy m n with h | h | h
      · exact absurd ⟨h.le, hc.rank_lt h⟩ hI
      · have h0 : ¬ 0 < β₁ := fun h' => hI ⟨h.le, h'⟩
        rcases hc.dichotomy with h' | h'
        · exact absurd h' h0
        · exact ⟨h.ge, h'.2⟩
      · exact ⟨h.le, hc.rank_gt h⟩
    have hf : GCoerciveForward (GX G) cG := fun x =>
      (gCoerciveForward_of_rank hG h3.1 x).trans (hle _ (sq_nonneg _))
    refine ⟨0, β₂ / cG, α / cG, le_rfl, by positivity, div_nonneg hc.α_nonneg hcG.le,
      Or.inr ⟨div_pos h3.2.2 hcG, div_pos h3.2.1 hcG⟩,
      fun C h => ⟨fun t μ => mono_ptCoeffs_forward h h1 h2 hcG hf t μ, fun ρ x x' => ?_⟩⟩
    refine le_trans ?_ (hinner C h x x' ρ)
    have h4 := mul_le_mul_of_nonneg_left (hf (x - x')) (div_nonneg hc.α_nonneg hcG.le)
    rwa [← mul_assoc, div_mul_cancel₀ _ hcG.ne'] at h4

/-- The linear system `b = −y`, `σ = −z`, `h = −u`, `f = x`, `g = x` with `G = 1`. -/
noncomputable def linearCoeffs (ν : Measure E) (n d : ℕ) : Coeffs ν n n d where
  b _ θ _ := -θ.2.1
  σ _ θ _ := -θ.2.2.1
  h _ θ _ := -θ.2.2.2
  f _ θ _ := θ.1
  g x _ := x

end Coefficients

/-! ### The fields of the scheme -/

section Levy

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {n m : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
  {T L α β₁ β₂ : ℝ}

/-- **The fields of the scheme of a Lévy driver.** For a full-rank `G` and admissible constants
there are constants `S`, chosen before the grid and the coefficients, such that for every grid of
`N` cells of length `τ ≤ τ₀` with `N τ ≤ T`, coefficients `C i` with the pointwise conditions, and
operations `A i` keeping the invariant, there are fields with `v N = g` and
`v i (x) = y + τ f(x, y, k)`, `(y, k)` the solution at `x` of the one-step problem on the cell `i`
for `A (i + 1) (v (i + 1))`. Every `v i` and `A i (v i)` satisfies the invariant. -/
theorem exists_levy_fields (hc : Constants n m α β₁ β₂) (hG : G.rank = min m n) (hT : 0 ≤ T) :
    ∃ (β γ a : ℝ) (S : StepConst (4 * L ^ 2) L T β γ a), ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ S.τ₀ →
      ∀ N : ℕ, 0 < N → N * τ ≤ T → ∀ (C : ℕ → Coeffs ν n m d)
        (_ : ∀ i ≤ N, PointwiseHyps G L α β₁ β₂ (C i)) (t : ℕ → ℝ)
        (μ : ℕ → P2 (TupleH ν n m d)) (ρ : P2 (EuclideanSpace ℝ (Fin n)))
        (A : ℕ → (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) →
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
        (∀ i ≤ N, ∀ v, S.IsLevel (GX G) τ (N - i) v → S.IsLevel (GX G) τ (N - i) (A i v)) →
        ∃ (v y : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
          (k : ℕ → EuclideanSpace ℝ (Fin n) →
            WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)),
          (v N = fun x => (C N).g x ρ) ∧
          (∀ i : Fin N, ∀ x, IsOneStep (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i)
            (ptCoeffs (C i) (t i) (μ i)) (A (i + 1) (v (i + 1))) x (y i x) (k i x)) ∧
          (∀ i < N, ∀ x, v i x = (ptCoeffs (C i) (t i) (μ i)).value τ x (y i x) (k i x)) ∧
          ∀ i ≤ N, S.IsLevel (GX G) τ (N - i) (v i) ∧ S.IsGood (GX G) (v i) ∧
            S.IsGood (GX G) (A i (v i)) := by
  obtain ⟨β, γ, a, hβ, hγ, ha, hreg, H⟩ := exists_regime ν d hc hG L
  obtain ⟨S⟩ := nonempty_stepConst (L := L) (by positivity : 0 ≤ 4 * L ^ 2) hT ha hreg
  refine ⟨β, γ, a, S, fun {τ} hτ hτs N hN hNT C hC t μ ρ A hA => ?_⟩
  have hlt : ∀ j, N - 1 - j < N := fun j => by omega
  obtain ⟨v, y, k, h0, h1, h2, h3⟩ := StepConst.exists_fields (S := S) (G := GX G)
    (by positivity) hβ hγ hτ hτs hNT
    (fun j => levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G ⟨N - 1 - j, hlt j⟩)
    (fun j => ptCoeffs (C (N - 1 - j)) (t (N - 1 - j)) (μ (N - 1 - j)))
    (fun j _ => lipSq_ptCoeffs (hC _ (hlt j).le) _ _)
    (fun j _ => (H _ (hC _ (hlt j).le)).1 _ _)
    (g := fun x => (C N).g x ρ) (fun x x' => (hC N le_rfl).lip_g x x' ρ ρ)
    ((H _ (hC N le_rfl)).2 ρ) (fun j => A (N - j)) (fun j hj w hw => by
      have := hA (N - j) (Nat.sub_le _ _) w
      rw [Nat.sub_sub_self hj] at this
      exact this hw)
  refine ⟨fun i => v (N - i), fun i => y (N - 1 - i), fun i => k (N - 1 - i), ?_, ?_, ?_, ?_⟩
  · simpa using h0
  · intro i x
    have hi := i.2
    have h4 := h1 (N - 1 - i) (by omega) x
    have e1 : N - 1 - (N - 1 - (i : ℕ)) = i := by omega
    have e2 : N - (N - 1 - (i : ℕ)) = i + 1 := by omega
    have e3 : N - ((i : ℕ) + 1) = N - 1 - i := by omega
    simp only [e1, e2] at h4
    simpa only [e3] using h4
  · intro i hi x
    have h4 := h2 (N - 1 - i) (by omega) x
    have e1 : N - 1 - (N - 1 - i) = i := by omega
    have e3 : N - 1 - i + 1 = N - i := by omega
    simpa only [e1, e3] using h4
  · intro i hi
    have h4 := h3 (N - i) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hi] at h4

end Levy

/-! ### A linear system -/

section Linear

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n d : ℕ}

theorem inner_neg_sub_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p q : V) :
    inner ℝ (-p - -q) (p - q) = -‖p - q‖ ^ 2 := by
  rw [neg_sub_neg, ← neg_sub p q, inner_neg_left, real_inner_self_eq_norm_sq]

/-- The linear system satisfies the pointwise conditions with every constant equal to `1`. -/
theorem pointwiseHyps_linear :
    PointwiseHyps (1 : Matrix (Fin n) (Fin n) ℝ) 1 1 1 1 (linearCoeffs ν n d) := by
  constructor
  · intro t θ θ' μ μ'
    have e1 : ‖-θ.2.1 - -θ'.2.1‖ = ‖(θ - θ').2.1‖ := by rw [neg_sub_neg, norm_sub_rev]; rfl
    have e2 : ‖-θ.2.2.1 - -θ'.2.2.1‖ = ‖(θ - θ').2.2.1‖ := by
      rw [neg_sub_neg, norm_sub_rev]; rfl
    have e3 : ‖-θ.2.2.2 - -θ'.2.2.2‖ = ‖(θ - θ').2.2.2‖ := by
      rw [neg_sub_neg, norm_sub_rev]; rfl
    have e4 : ‖θ.1 - θ'.1‖ = ‖(θ - θ').1‖ := rfl
    simp only [linearCoeffs, tupleNorm]
    rw [e1, e2, e3, e4]
    linarith
  · intro t θ θ' μ μ'
    simp only [interiorPairing, dissipation, diagDiff, linearCoeffs, GX_one, GZ_one, GU_one,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, inner_neg_left,
      real_inner_self_eq_norm_sq]
    rw [inner_neg_sub_neg, inner_neg_sub_neg, inner_neg_sub_neg]
    linarith
  · intro x x' ρ ρ'
    simp [linearCoeffs]
  · intro x x' ρ ρ'
    simp only [linearCoeffs, GX_one, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    linarith

end Linear

end APosteriori.OneStep
