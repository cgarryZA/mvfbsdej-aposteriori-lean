/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.NodeIntegrand
import APosteriori.FrozenLaw.Scheme
import APosteriori.OneStep.LevyIncrement

/-!
# Constants of the one-step problem uniform in the noise and the mark space

The constants of the one-step problem — the linear growth of its solution, the monotonicity
constants and the bound of the frozen coefficients at the origin — are chosen from the structural
constants alone, before the probability space, the noise, the mark space and the coefficients.

## Main statements

* `exists_growth_le_uniform`, `StepConst.exists_growth_uniform` — linear growth.
* `exists_levy_constants_uniform` — the constants of the recursion, for every mark measure.
* `HVecTuple.origin_frozenCoeffs_sq_le` — the frozen coefficients at the origin.
-/

universe u v w x y

open MeasureTheory ProbabilityTheory WithLp MVFBSDEJ.Law MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
  APosteriori.WellPosedness.System APosteriori.CoupledFBSDEJ APosteriori.FrozenLaw

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

section Growth

variable {X : Type x} {Y : Type y} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {Λ L T₀ β κ γ a : ℝ}

/-- **Linear growth of the solution of the one-step problem**, uniformly in the noise and the cell
length: the constant depends on `Λ, β, κ, G` and the bounds `K, C₀, K₀` alone. -/
theorem exists_growth_le_uniform (hΛ : 0 ≤ Λ) (hβ : 0 ≤ β) (hκ : 0 ≤ κ)
    (hreg : 0 < β ∨ 0 < κ) (G : X →L[ℝ] Y) (K : NNReal) (C₀ K₀ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {Ω : Type u} {_ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {A : Type v} {B : Type w} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
      [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] {γ : ℝ} (τ : ℝ)
      (N : CellNoise P G A B τ) (c : PtCoeffs X Y A B) (v : X → Y), τ ≤ 1 →
      c.LipSq Λ → c.Mono G N.GK β γ →
      ‖c.b 0 0 0‖ ^ 2 + ‖c.s 0 0 0‖ ^ 2 + ‖c.f 0 0 0‖ ^ 2 ≤ K₀ → LipschitzWith K v →
      FieldMono G κ v → ‖v 0‖ ≤ C₀ → ∀ x y k, IsOneStep N c v x y k →
      ‖y‖ ^ 2 + ‖k‖ ^ 2 + (‖c.b x y k‖ ^ 2 + ‖c.s x y k‖ ^ 2 + ‖c.f x y k‖ ^ 2)
        ≤ C * (1 + ‖x‖ ^ 2) := by
  obtain ⟨C, hC⟩ := exists_aprioriConst Λ hβ hκ hreg (norm_nonneg G) K
  set V := 2 * C₀ ^ 2 + 2 * (K : ℝ) ^ 2 with hV
  set M₀ := 2 * Λ * (1 + V) + 2 * |K₀| with hM₀
  set Z₀ := 2 * C ^ 2 * K ^ 2 * M₀ + 2 * V with hZ₀
  have hV0 : 0 ≤ V := by positivity
  have hM0 : 0 ≤ M₀ := by positivity
  have hZ0 : 0 ≤ Z₀ := by positivity
  refine ⟨(1 + 2 * Λ) * Z₀ + 2 * Λ + 2 * |K₀|, by positivity,
    ?_⟩
  intro Ω mΩ P _ A B _ _ _ _ _ γ τ N c v hτ1 hc hm h0 hv hvm hv0 x y k h
  have hK₀ := le_abs_self K₀
  have hK₀0 := abs_nonneg K₀
  have hw : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  set w := 1 + ‖x‖ ^ 2 with hw'
  have h1 : ‖v x‖ ^ 2 ≤ V * w := by
    have e1 := norm_sq_le_two_mul_sub (v x) (v 0)
    have e2 : ‖v x - v 0‖ ^ 2 ≤ (K * ‖x‖) ^ 2 := by
      gcongr; simpa using hv.norm_sub_le x 0
    have e3 : ‖v 0‖ ^ 2 ≤ C₀ ^ 2 := by gcongr
    have e4 : 0 ≤ C₀ ^ 2 * ‖x‖ ^ 2 := by positivity
    have e5 : 0 ≤ (K : ℝ) ^ 2 := by positivity
    rw [hV, hw']
    nlinarith
  have h2 : ‖c.b x (v x) 0‖ ^ 2 + ‖c.s x (v x) 0‖ ^ 2 ≤ M₀ * w := by
    have e1 := hc.growth h0 x (v x) 0
    rw [norm_zero] at e1
    have e2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Λ)
    have e3 : 0 ≤ |K₀| * ‖x‖ ^ 2 := by positivity
    have e4 : ‖x‖ ^ 2 = w - 1 := by rw [hw']; ring
    rw [hM₀]
    nlinarith [sq_nonneg ‖c.f x (v x) 0‖]
  have h3 : ‖toLp 2 (y, k) - toLp 2 (v x, (0 : B))‖ ^ 2 ≤ C ^ 2 * (K ^ 2 * (M₀ * w)) := by
    have e1 := norm_sub_le_stepMap (N := N) (hv := hv) hc hΛ hm hvm hτ1 hC x
      ⟨zero_le_one, le_rfl⟩ (toLp 2 (y, k)) (toLp 2 (v x, (0 : B)))
    rw [h.stepMap_eq hv, one_smul, one_smul, sub_self, zero_sub, neg_sub] at e1
    have e2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    rw [mul_pow] at e2
    refine e2.trans ?_
    gcongr
    exact (norm_stepMap_sub_self_sq_le (c := c) N hv hτ1 x).trans (by gcongr)
  have h4 : ‖y‖ ^ 2 + ‖k‖ ^ 2 ≤ Z₀ * w := by
    have e1 := norm_sq_le_two_mul_sub (toLp 2 (y, k)) (toLp 2 (v x, (0 : B)))
    have e2 : ‖toLp 2 (y, k)‖ ^ 2 = ‖y‖ ^ 2 + ‖k‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
    have e3 : ‖toLp 2 (v x, (0 : B))‖ ^ 2 = ‖v x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    rw [e2, e3] at e1
    rw [hZ₀]
    linarith
  have h5 := hc.growth h0 x y k
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 + 2 * Λ)
  have h7 : 0 ≤ |K₀| * ‖x‖ ^ 2 := by positivity
  have e4 : ‖x‖ ^ 2 = w - 1 := by rw [hw']; ring
  nlinarith

/-- **Linear growth along the solutions**, with a constant uniform in the noise, the cell length and
the coefficients. -/
theorem StepConst.exists_growth_uniform (S : StepConst Λ L T₀ β γ a) (hΛ : 0 ≤ Λ) (hβ : 0 ≤ β)
    (G : X →L[ℝ] Y) (C₀ K₀ : ℝ) :
    ∃ Cg, 0 ≤ Cg ∧ ∀ {Ω : Type u} {_ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {A : Type v} {B : Type w} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
      [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] (τ : ℝ)
      (N : CellNoise P G A B τ) (c : PtCoeffs X Y A B) (v y : X → Y)
      (k : X → B), S.IsStep N c v y k →
      ‖c.b 0 0 0‖ ^ 2 + ‖c.s 0 0 0‖ ^ 2 + ‖c.f 0 0 0‖ ^ 2 ≤ K₀ → ‖v 0‖ ≤ C₀ → ∀ x,
      ‖y x‖ ^ 2 + ‖k x‖ ^ 2 + (‖c.b x (y x) (k x)‖ ^ 2 + ‖c.s x (y x) (k x)‖ ^ 2
          + ‖c.f x (y x) (k x)‖ ^ 2) ≤ Cg * (1 + ‖x‖ ^ 2) := by
  have hreg : 0 < β ∨ 0 < S.κ := S.regime.imp (fun h => h.2.1) fun h => h.1
  obtain ⟨C, hC, H⟩ := exists_growth_le_uniform.{u, v, w} hΛ hβ S.κ_nonneg hreg G
    (Real.toNNReal (S.Cv G)) C₀ K₀
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ A B _ _ _ _ _ τ N c v y k h h0 hv0 x
  exact H τ N c v (h.le_τ₀.trans S.τ₀_le_one) h.lipSq h.mono h0 h.good.lipschitzWith h.good.2 hv0 x
    (y x) (k x) (h.sol x)

end Growth

section Regime

variable {n m : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {T L α β₁ β₂ : ℝ}

/-- **The two regimes**, with constants serving every mark space and every number of Brownian
motions. -/
theorem exists_regime_uniform (hc : Constants n m α β₁ β₂) (hG : G.rank = min m n) (L : ℝ) :
    ∃ β γ a : ℝ, 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ a ∧ ((m ≤ n ∧ 0 < β₁ ∧ 0 < β) ∨ (β = 0 ∧ 0 < γ ∧ 0 < a)) ∧
      ∀ {E : Type v} [MeasurableSpace E] {ν : Measure E} {d : ℕ} (C : Coeffs ν n m d),
        PointwiseHyps G L α β₁ β₂ C →
        (∀ t μ, (ptCoeffs C t μ).Mono (GX G) (couplingWithLp ν d G) β γ) ∧
        ∀ ρ, FieldMono (GX G) a fun x => C.g x ρ := by
  set cG := (sMin G ^ 2)⁻¹ + 1 with hcGdef
  have hcG : 0 < cG := by positivity
  have h1 := hc.β₁_nonneg
  have h2 := hc.β₂_nonneg
  have hle : ∀ t : ℝ, 0 ≤ t → (sMin G ^ 2)⁻¹ * t ≤ cG * t := fun t ht => by
    rw [hcGdef]; nlinarith
  have hinner : ∀ {E : Type v} [MeasurableSpace E] {ν : Measure E} {d : ℕ} (C : Coeffs ν n m d),
      PointwiseHyps G L α β₁ β₂ C → ∀ x x' ρ,
      α * ‖GX G (x - x')‖ ^ 2 ≤ inner ℝ (GX G (x - x')) (C.g x ρ - C.g x' ρ) :=
    fun C h x x' ρ => by
      rw [real_inner_comm]; exact h.mono_g x x' ρ ρ
  by_cases hI : m ≤ n ∧ 0 < β₁
  · have hb : GCoerciveBackward (GX G) cG := fun y =>
      (gCoerciveBackward_of_rank hG hI.1 y).trans (hle _ (sq_nonneg _))
    refine ⟨β₁ / cG, 0, 0, by positivity, le_rfl, le_rfl, Or.inl ⟨hI.1, hI.2, div_pos hI.2 hcG⟩,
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
      Or.inr ⟨rfl, div_pos h3.2.2 hcG, div_pos h3.2.1 hcG⟩,
      fun C h => ⟨fun t μ => mono_ptCoeffs_forward h h1 h2 hcG hf t μ, fun ρ x x' => ?_⟩⟩
    refine le_trans ?_ (hinner C h x x' ρ)
    have h4 := mul_le_mul_of_nonneg_left (hf (x - x')) (div_nonneg hc.α_nonneg hcG.le)
    rwa [← mul_assoc, div_mul_cancel₀ _ hcG.ne'] at h4

/-- **The constants of the recursion with the regime**, serving every mark space: either `m ≤ n` and
`β₁ > 0`, or the fields are strongly monotone. -/
theorem exists_levy_constants_uniform (hc : Constants n m α β₁ β₂) (hG : G.rank = min m n)
    (hT : 0 ≤ T) :
    ∃ β γ a : ℝ, (∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) (d : ℕ),
        IsRegime ν d G L α β₁ β₂ β γ a) ∧
      ∃ S : StepConst (4 * L ^ 2) L T β γ a, (m ≤ n ∧ 0 < β₁) ∨ 0 < S.κ := by
  obtain ⟨β, γ, a, hβ, hγ, ha, hreg, H⟩ := exists_regime_uniform.{v} hc hG L
  obtain ⟨S⟩ := nonempty_stepConst (Λ := 4 * L ^ 2) (L := L) (T := T) (β := β) (by positivity) hT
    ha (hreg.imp (fun h => h.2.2) fun h => h.2)
  refine ⟨β, γ, a, fun ν d => ⟨hβ, hγ, fun C hC => (H C hC).1, fun C hC => (H C hC).2⟩, S, ?_⟩
  refine hreg.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ?_
  exact S.regime.elim (fun h' => absurd h'.2.1 (by rw [h.1]; exact lt_irrefl _)) fun h' => h'.1

end Regime

end APosteriori.OneStep

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-- **The origin values of the frozen coefficients** are bounded by the energies of the node states
with a constant depending on `L` and the bound `K₀` of the squared origin values alone:
`(Σ_ψ ‖ψ_i(0)‖)² ≤ K (1 + E‖Θ_i‖²)` and `|ĝ(0)|² ≤ K (1 + E|X_N|²)` with `K = 10 K₀ + 2 L²`. -/
theorem HVecTuple.origin_frozenCoeffs_sq_le {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {T L K₀ : ℝ}
    {C : Coeffs ν n m d} (hT : 0 < T) (hJ : JointBorel T C)
    (hreg : CoeffTimeRegular T C) (hB0 : 0 ≤ K₀)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖C.b t 0 (P2.dirac 0)‖ ^ 2 + ‖C.σ t 0 (P2.dirac 0)‖ ^ 2
      + ‖C.h t 0 (P2.dirac 0)‖ ^ 2 + ‖C.f t 0 (P2.dirac 0)‖ ^ 2 ≤ K₀)
    (hBg : ‖C.g 0 (P2.dirac 0)‖ ^ 2 ≤ K₀)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ mΩ} (hU : SupportsUniform ℱ P) (h23 : Assumption23 ℱ P T L C)
    {N : ℕ} {D : HGridDrivers P N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
    (Θ : HVecTuple D n m) :
    (∀ (i : Fin N) (η : P2 (TupleH ν n m d)),
        (‖(Θ.frozenCoeffs C T).b (gridPt T N i) 0 η‖ + ‖(Θ.frozenCoeffs C T).σ (gridPt T N i) 0 η‖
          + ‖(Θ.frozenCoeffs C T).h (gridPt T N i) 0 η‖
          + ‖(Θ.frozenCoeffs C T).f (gridPt T N i) 0 η‖) ^ 2
            ≤ (10 * K₀ + 2 * L ^ 2) * (1 + ∫ ω, channelSq (Θ.nodeState i ω) ∂P))
      ∧ ∀ η : P2 (EuclideanSpace ℝ (Fin n)), ‖(Θ.frozenCoeffs C T).g 0 η‖ ^ 2
          ≤ (10 * K₀ + 2 * L ^ 2) * (1 + ∫ ω, ‖Θ.xAt (Fin.last N) ω‖ ^ 2 ∂P) := by
  have sq : ∀ a A e : ℝ, 0 ≤ a → 0 ≤ e → a ≤ A + L * Real.sqrt e →
      a ^ 2 ≤ 2 * A ^ 2 + 2 * L ^ 2 * e := fun a A e ha he h => by
    have h1 := pow_le_pow_left₀ ha h 2
    nlinarith [sq_nonneg (A - L * Real.sqrt e), Real.sq_sqrt he]
  constructor
  · intro i η
    have he : 0 ≤ ∫ ω, channelSq (Θ.nodeState i ω) ∂P :=
      integral_nonneg fun ω => by unfold channelSq; positivity
    refine (sq _ _ _ (by positivity) he
      (sum_norm_frozenCoeffs_zero_le hT hJ hreg hU h23 i η)).trans ?_
    have h1 := hB _ (Set.Ico_subset_Icc_self (gridPt_mem_Ico hT i.isLt))
    set b := ‖C.b (gridPt T N i) 0 (P2.dirac 0)‖
    set σ := ‖C.σ (gridPt T N i) 0 (P2.dirac 0)‖
    set h := ‖C.h (gridPt T N i) 0 (P2.dirac 0)‖
    set f := ‖C.f (gridPt T N i) 0 (P2.dirac 0)‖
    have h2 : (b + σ + h + f) ^ 2 ≤ 4 * (b ^ 2 + σ ^ 2 + h ^ 2 + f ^ 2) := by
      nlinarith [sq_nonneg (b - σ), sq_nonneg (b - h), sq_nonneg (b - f), sq_nonneg (σ - h),
        sq_nonneg (σ - f), sq_nonneg (h - f)]
    nlinarith [mul_nonneg hB0 he, sq_nonneg L]
  · intro η
    have he : 0 ≤ ∫ ω, ‖Θ.xAt (Fin.last N) ω‖ ^ 2 ∂P := integral_nonneg fun ω => by positivity
    refine (sq _ _ _ (norm_nonneg _) he
      (norm_frozenCoeffs_g_zero_le hT hJ hU h23 η)).trans ?_
    nlinarith [mul_nonneg hB0 he, sq_nonneg L]

end APosteriori.CoupledFBSDEJ
