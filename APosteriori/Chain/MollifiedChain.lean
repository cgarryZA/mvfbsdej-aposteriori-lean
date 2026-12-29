/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.ChainResidual
import APosteriori.HVecEnlExistence

/-!
# The kicked chain of the mollified recursion

For coefficients with the pointwise conditions the backward recursion gives fields `v_j`, the
mollifications `ṽ_j` at a scale `r` and the solutions `(y_i, k_i)` of the one-step problems. The
kicks of the chain are chosen of size at most `r` so that `v_j` is differentiable at the kicked
state `X_j` almost surely and

`E 𝔣[ṽ_j](W_j) ≤ E 𝔣[v_j](X_j) + r (n / c_Q) (1 + E|W_j|²)`.

## Main definitions

* `MollifiedChain` — the fields, the solutions and the chain.

## Main statements

* `nonempty_mollifiedChain` — existence at every scale.
* `lawFree_of_pointwiseHyps` — the pointwise conditions exclude a dependence on the law.
-/

open MeasureTheory ProbabilityTheory Filter WithLp Module MVFBSDEJ.Law MVFBSDEJ.WellPosedness
open scoped ENNReal

universe u v w

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.System StepConst APosteriori.FrozenLaw

/-- The pointwise conditions exclude a dependence on the law. -/
theorem lawFree_of_pointwiseHyps {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
    {G : Matrix (Fin m) (Fin n) ℝ} {L α β₁ β₂ : ℝ} {C : Coeffs ν n m d}
    (h : PointwiseHyps G L α β₁ β₂ C) : LawFree C := by
  have key : ∀ t θ μ μ', ‖C.b t θ μ - C.b t θ μ'‖ + ‖C.σ t θ μ - C.σ t θ μ'‖
      + ‖C.h t θ μ - C.h t θ μ'‖ + ‖C.f t θ μ - C.f t θ μ'‖ ≤ 0 := fun t θ μ μ' => by
    refine (h.lip t θ θ μ μ').trans (le_of_eq ?_)
    rw [sub_self, tupleNorm_zero', mul_zero]
  refine ⟨fun t θ μ μ' => ?_, fun t θ μ μ' => ?_, fun t θ μ μ' => ?_, fun t θ μ μ' => ?_,
    fun x μ μ' => ?_⟩
  rotate_left 4
  · have h1 := h.lip_g x x μ μ'
    rw [sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  all_goals
    have h1 := key t θ μ μ'
    have a1 := norm_nonneg (C.b t θ μ - C.b t θ μ')
    have a2 := norm_nonneg (C.σ t θ μ - C.σ t θ μ')
    have a3 := norm_nonneg (C.h t θ μ - C.h t θ μ')
    have a4 := norm_nonneg (C.f t θ μ - C.f t θ μ')
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {T : ℝ} {N : ℕ} (hτ : 0 < T / N) {n m : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {L α β₁ β₂ β γ a : ℝ}

/-- The fields of the mollified recursion at the scale `r`, the solutions of the one-step problems
and a kicked chain along which the fields are differentiable. -/
structure MollifiedChain (S : StepConst (4 * L ^ 2) L T β γ a) (G : Matrix (Fin m) (Fin n) ℝ)
    (C : Coeffs ν n m d) (r : ℝ) (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)) where
  /-- The mollifiers. -/
  φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))
  /-- The fields. -/
  v : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  /-- The values of the one-step solutions. -/
  y : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  /-- The noise coefficients of the one-step solutions. -/
  k : ℕ → EuclideanSpace ℝ (Fin n) →
    WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)
  /-- The chain. -/
  Γ : KickedChain (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) (nodeCoeffs C T N) y k ξ₀
  rOut_eq : φ.rOut = r
  v_last : v N = fun x => C.g x (P2.dirac 0)
  good : ∀ i ≤ N, S.IsGood (GX G) (v i)
  step : ∀ i : Fin N, S.IsStep (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) (nodeCoeffs C T N i)
    (mollify φ (v (i + 1))) (y i) (k i)
  next : ∀ i : Fin N, v i = nextField (nodeCoeffs C T N i) (T / N) (y i) (k i)
  kick_le : ∀ j, ‖Γ.s j‖ ≤ r
  ae_diff : ∀ i : Fin N, ∀ᵐ ω ∂P, DifferentiableAt ℝ (v i) (Γ.X i.castSucc ω)
  potential_le : ∀ i : Fin N, ∫ ω, S.potential (GX G) (mollify φ (v i)) (Γ.W i.castSucc ω) ∂P
    ≤ ∫ ω, S.potential (GX G) (v i) (Γ.X i.castSucc ω) ∂P
      + r * (finrank ℝ (EuclideanSpace ℝ (Fin n)) / S.cQ) * (1 + ∫ ω, ‖Γ.W i.castSucc ω‖ ^ 2 ∂P)

/-- **The chain exists** for every scale `r > 0` and every grid with small mesh. -/
theorem nonempty_mollifiedChain (S : StepConst (4 * L ^ 2) L T β γ a)
    (hR : IsRegime ν d G L α β₁ β₂ β γ a) (hN : 0 < N) (hτs : T / N ≤ S.τ₀) {C : Coeffs ν n m d}
    (hC : PointwiseHyps G L α β₁ β₂ C) {r : ℝ} (hr : 0 < r)
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemLp ξ₀ 2 P)
    (hξm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀) :
    Nonempty (MollifiedChain 𝒢₀ D h𝒢₀ hind₀ hτ S G C r ξ₀) := by
  classical
  set φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨r / 2, r, by positivity, by linarith⟩
  have hNT : (N : ℝ) * (T / N) ≤ T := (mul_div_cancel₀ T (Nat.cast_ne_zero.2 hN.ne')).le
  obtain ⟨v, y, k, hvN, hgood, hstep⟩ := S.exists_mollified_fields 𝒢₀ D h𝒢₀ hind₀ hR hτ hτs hN hNT
    (fun _ => C) (fun _ _ => hC) (fun i => gridPt T N i) (fun _ => P2.dirac 0) (P2.dirac 0)
    fun _ => φ
  have hex : ∀ (j : Fin (N + 1)) (U : Ω → EuclideanSpace ℝ (Fin n)), MemLp U 2 P → _ :=
    fun j U hU => (hgood j (Nat.le_of_lt_succ j.isLt)).exists_shift φ hU
  set sh : Fin (N + 1) → (Ω → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) := fun j U =>
    if h : j ≠ Fin.last N ∧ MemLp U 2 P then (hex j U h.2).choose else 0 with hsh
  obtain ⟨Γ, hΓ⟩ := KickedChain.exists_of_kicks (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N)
    (nodeCoeffs C T N) y k ξ₀ sh fun U => dif_neg fun h => h.1 rfl
  have hst : ∀ i : Fin N, S.IsStep (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) (nodeCoeffs C T N i)
    (mollify φ (v (i + 1))) (y i) (k i) := fun i => (hstep i).1
  have hξm' : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀ := by
    rw [levyL2GridDriversEnl_ℱ_zero]
    exact hξm
  have hW := Γ.memLp_W (fun i => (hst i).exists_stepBound) hξ hξm'
  have hkey : ∀ i : Fin N, _ := fun i => (hex i.castSucc _ (hW i.castSucc)).choose_spec
  have hs : ∀ i : Fin N, Γ.s i.castSucc = (hex i.castSucc _ (hW i.castSucc)).choose := fun i => by
    rw [hΓ, hsh]
    exact dif_pos ⟨(Fin.castSucc_lt_last i).ne, hW i.castSucc⟩
  exact ⟨{
    φ := φ, v := v, y := y, k := k, Γ := Γ
    rOut_eq := rfl
    v_last := hvN
    good := hgood
    step := hst
    next := fun i => (hstep i).2
    kick_le := fun j => by
      induction j using Fin.lastCases with
      | last => rw [Γ.s_last, norm_zero]; exact hr.le
      | cast i =>
        rw [hs i]
        exact (mem_ball_zero_iff.1 (hkey i).1).le
    ae_diff := fun i => by
      have h := (hkey i).2.1
      rw [← hs i] at h
      exact h
    potential_le := fun i => by
      have h := (hkey i).2.2
      rw [← hs i] at h
      exact h }⟩

namespace MollifiedChain

variable {𝒢₀ D h𝒢₀ hind₀ hτ} {S : StepConst (4 * L ^ 2) L T β γ a} {C : Coeffs ν n m d} {r : ℝ}
  {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)} (Q : MollifiedChain 𝒢₀ D h𝒢₀ hind₀ hτ S G C r ξ₀)

/-- The mollified fields `ṽ_{i+1}` of the cells. -/
noncomputable def vt (i : ℕ) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
  mollify Q.φ (Q.v (i + 1))

/-- The defect of a kick and a mollification is at most `2 C_v r`. -/
theorem norm_kickDefect_le (j : Fin N) (ω : Ω) :
    ‖Q.Γ.kickDefect Q.v Q.vt j ω‖ ≤ 2 * S.Cv (GX G) * r := by
  have hg := Q.good (j + 1) j.isLt
  have h1 := hg.norm_mollify_sub_le Q.φ (Q.Γ.W j.succ ω)
  have h2 := hg.norm_sub_le (Q.Γ.X j.succ ω) (Q.Γ.W j.succ ω)
  have h3 : Q.Γ.X j.succ ω - Q.Γ.W j.succ ω = -Q.Γ.s j.succ := by
    unfold KickedChain.X; abel
  rw [h3, norm_neg] at h2
  rw [Q.rOut_eq, norm_sub_rev] at h1
  have h4 := mul_le_mul_of_nonneg_left (Q.kick_le j.succ) (S.Cv_nonneg (GX G))
  have h5 : Q.Γ.kickDefect Q.v Q.vt j ω = (Q.v (j + 1) (Q.Γ.X j.succ ω)
      - Q.v (j + 1) (Q.Γ.W j.succ ω)) + (Q.v (j + 1) (Q.Γ.W j.succ ω)
      - mollify Q.φ (Q.v (j + 1)) (Q.Γ.W j.succ ω)) := by
    unfold KickedChain.kickDefect vt; abel
  rw [h5]
  refine (norm_add_le _ _).trans ?_
  linarith

end MollifiedChain

end APosteriori.OneStep
