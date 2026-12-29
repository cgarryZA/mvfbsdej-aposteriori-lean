/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.CellResidual
import APosteriori.Chain.RandomStep
import APosteriori.OneStep.L2IncrementDensity
import APosteriori.OneStep.StateContinuity

/-!
# One step of the chain from a random starting point

Let `ξ` be square integrable and `ℱ_i`-measurable, and let `(y(x), k(x))` solve the one-step
problem at every `x` for the field `v`. The step from `ξ` is

`X' = ξ + τ b(ξ, y(ξ), k(ξ)) + N_X s(ξ, y(ξ), k(ξ))`,  `ΔM = v(X') − y(ξ) − N_Y k(ξ)`.

Freezing `ξ` identifies the energy of `ΔM` and the expected potential at `X'` with the averages of
their values for deterministic starting points, and shows that `ΔM` is centred given the past and
orthogonal to every increment of the cell.

## Main definitions

* `StepBound` — continuity and linear growth of the step functions.
* `stepX`, `stepM` — the state and the martingale increment of the step.

## Main statements

* `integral_norm_stepM_sq` — `E|ΔM|² = E[R(ξ)]` with `R(x)` the residual energy from `x`.
* `integral_potential_stepX` — the same for the potential at `X'`.
* `setIntegral_stepM`, `inner_step_I_stepM` — `ΔM` is a martingale increment orthogonal to the
  noise.
-/

open MeasureTheory ProbabilityTheory Filter WithLp Module
open scoped ENNReal

universe u v w

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.System StepConst

/-! ### The step functions -/

/-- Continuity and linear growth of the solutions and the forward coefficients of a step. -/
structure StepBound {X Y A B : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup A] [NormedAddCommGroup B] (c : PtCoeffs X Y A B) (y : X → Y) (k : X → B)
    (K : ℝ) : Prop where
  cont_y : Continuous y
  cont_k : Continuous k
  cont_b : Continuous fun x => c.b x (y x) (k x)
  cont_s : Continuous fun x => c.s x (y x) (k x)
  le_y : ∀ x, ‖y x‖ ≤ K * (1 + ‖x‖)
  le_k : ∀ x, ‖k x‖ ≤ K * (1 + ‖x‖)
  le_b : ∀ x, ‖c.b x (y x) (k x)‖ ≤ K * (1 + ‖x‖)
  le_s : ∀ x, ‖c.s x (y x) (k x)‖ ≤ K * (1 + ‖x‖)

/-- A continuous function of linear growth of a square-integrable variable is square integrable. -/
theorem memLp_comp_of_growth {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {q : V → W} (hq : Continuous q) {K : ℝ} (hK : ∀ x, ‖q x‖ ≤ K * (1 + ‖x‖)) {ξ : Ω → V}
    (hξ : MemLp ξ 2 P) : MemLp (fun ω => q (ξ ω)) 2 P :=
  (((memLp_const (1 : ℝ)).add hξ.norm).const_mul K).of_le (hq.comp_aestronglyMeasurable hξ.1)
    (ae_of_all _ fun _ => (hK _).trans (le_abs_self _))

/-- `|ξ|²` is integrable for `ξ ∈ L²`. -/
theorem integrable_norm_sq_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {V : Type*} [NormedAddCommGroup V] {ξ : Ω → V} (hξ : MemLp ξ 2 P) :
    Integrable (fun ω => ‖ξ ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hξ.1).1 hξ

section Abstract

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {X Y A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {P : Measure Ω} [IsProbabilityMeasure P] {G : X →L[ℝ] Y} {Λ L T₀ β γ a : ℝ}
  {S : StepConst Λ L T₀ β γ a} {τ : ℝ} {N : CellNoise P G A B τ} {c : PtCoeffs X Y A B}
  {v y : X → Y} {k : X → B}

/-- The solutions of a step are continuous and of linear growth. -/
theorem StepConst.IsStep.exists_stepBound [CompleteSpace B] (h : S.IsStep N c v y k) :
    ∃ K, StepBound c y k K := by
  obtain ⟨hy, hk, -⟩ := h.continuous_state
  have hg : Continuous fun p : X × X =>
      Λ * (‖p.1 - p.2‖ ^ 2 + ‖y p.1 - y p.2‖ ^ 2 + ‖k p.1 - k p.2‖ ^ 2) := by fun_prop
  obtain ⟨Cg, hCg, H⟩ := S.exists_growth (P := P) (A := A) (B := B) h.Λ_nonneg h.β_nonneg G ‖v 0‖
    (‖c.b 0 0 0‖ ^ 2 + ‖c.s 0 0 0‖ ^ 2 + ‖c.f 0 0 0‖ ^ 2)
  have h1 := H τ N c v y k h le_rfl le_rfl
  have h2 : ∀ (r : ℝ) (x : X), r ^ 2 ≤ Cg * (1 + ‖x‖ ^ 2) → r ≤ Real.sqrt Cg * (1 + ‖x‖) :=
      fun r x hw => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hCg]
    exact hw.trans (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg x]) hCg)
  refine ⟨Real.sqrt Cg, hy, hk, continuous_of_sq_norm_sub_le hg (fun x => by simp)
    fun x x' => h.lipSq.b_le, continuous_of_sq_norm_sub_le hg (fun x => by simp) fun x x' => ?_,
    fun x => h2 _ x ?_, fun x => h2 _ x ?_, fun x => h2 _ x ?_, fun x => h2 _ x ?_⟩
  · have := h.lipSq.b_add_s_le (x := x) (x' := x') (y := y x) (y' := y x') (k := k x) (k' := k x')
    linarith [sq_nonneg ‖c.b x (y x) (k x) - c.b x' (y x') (k x')‖]
  all_goals
    have h3 := h1 x
    have e1 := sq_nonneg ‖y x‖
    have e2 := sq_nonneg ‖k x‖
    have e3 := sq_nonneg ‖c.b x (y x) (k x)‖
    have e4 := sq_nonneg ‖c.s x (y x) (k x)‖
    have e5 := sq_nonneg ‖c.f x (y x) (k x)‖
    linarith

end Abstract

/-! ### The step -/

section Step

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Type*} [MeasurableSpace E]
  {ν : Measure E} {N d n m : ℕ} (𝒟 : HGridDrivers P N (LevyL2Integrand d ν)) (i : Fin N)
  (c : PtCoeffs (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
    (WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
    (WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)))
  (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (k : EuclideanSpace ℝ (Fin n) →
    WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν))
  (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ξ : Ω → EuclideanSpace ℝ (Fin n))

/-- The state after one step from `ξ`. -/
noncomputable def stepX (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  ξ ω + 𝒟.τ • c.b (ξ ω) (y (ξ ω)) (k (ξ ω))
    + vecIncrFun 𝒟 i (fun ω => c.s (ξ ω) (y (ξ ω)) (k (ξ ω))) ω

/-- The martingale increment `v(X') − y(ξ) − N_Y k(ξ)` of the step from `ξ`. -/
noncomputable def stepM (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  v (stepX 𝒟 i c y k ξ ω) - y (ξ ω) - vecIncrFun 𝒟 i (fun ω => k (ξ ω)) ω

variable {𝒟 i c y k v ξ} [IsProbabilityMeasure P] {K : ℝ} (hc : StepBound c y k K)
  (hξ : MemLp ξ 2 P) (hξm : StronglyMeasurable[𝒟.ℱ i.castSucc] ξ)
include hc hξ hξm

theorem memLp_stepX : MemLp (stepX 𝒟 i c y k ξ) 2 P :=
  (hξ.add ((memLp_comp_of_growth hc.cont_b hc.le_b hξ).const_smul 𝒟.τ)).add
    (memLp_vecIncrFun (memLp_comp_of_growth hc.cont_s hc.le_s hξ)
      (hc.cont_s.comp_stronglyMeasurable hξm))

theorem stronglyMeasurable_stepX : StronglyMeasurable[𝒟.ℱ i.succ] (stepX 𝒟 i c y k ξ) := by
  have hle := 𝒟.mono (Fin.castSucc_lt_succ (i := i)).le
  exact ((hξm.mono hle).add
    (((hc.cont_b.comp_stronglyMeasurable hξm).mono hle).const_smul 𝒟.τ)).add
    (stronglyMeasurable_vecIncrFun (memLp_comp_of_growth hc.cont_s hc.le_s hξ)
      (hc.cont_s.comp_stronglyMeasurable hξm))

variable {Kv : NNReal} (hv : LipschitzWith Kv v)
include hv

theorem memLp_stepM : MemLp (stepM 𝒟 i c y k v ξ) 2 P := by
  have h1 := memLp_stepX hc hξ hξm
  have h2 : MemLp (fun ω => v (stepX 𝒟 i c y k ξ ω)) 2 P := by
    refine (memLp_comp_of_lipschitz hv (h1.toLp _)).ae_eq ?_
    filter_upwards [h1.coeFn_toLp] with ω h
    rw [h]
  exact (h2.sub (memLp_comp_of_growth hc.cont_y hc.le_y hξ)).sub
    (memLp_vecIncrFun (memLp_comp_of_growth hc.cont_k hc.le_k hξ)
      (hc.cont_k.comp_stronglyMeasurable hξm))

theorem stronglyMeasurable_stepM : StronglyMeasurable[𝒟.ℱ i.succ] (stepM 𝒟 i c y k v ξ) := by
  have hle := 𝒟.mono (Fin.castSucc_lt_succ (i := i)).le
  exact ((hv.continuous.comp_stronglyMeasurable (stronglyMeasurable_stepX hc hξ hξm)).sub
    ((hc.cont_y.comp_stronglyMeasurable hξm).mono hle)).sub
    (stronglyMeasurable_vecIncrFun (memLp_comp_of_growth hc.cont_k hc.le_k hξ)
      (hc.cont_k.comp_stronglyMeasurable hξm))

end Step

/-! ### Freezing the starting point -/

section Levy

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (i : Fin N) {n m : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {Λ L T₀ β γ a : ℝ} {S : StepConst Λ L T₀ β γ a}
  {c : PtCoeffs (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
    (WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
    (WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν))}
  {y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {k : EuclideanSpace ℝ (Fin n) →
    WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)}
  {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {ξ : Ω → EuclideanSpace ℝ (Fin n)}

/-- The freezing identity for functions of the starting point, the state after the step and the
backward noise. -/
theorem setIntegral_step_state {K : ℝ} (hc : StepBound c y k K) (hξ : MemLp ξ 2 P)
    (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] ξ)
    (h : LevyL2Integrand d ν)
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → ℝ}
    (hΦ : Measurable Φ)
    (hi : Integrable (fun ω => Φ (ξ ω,
      stepX (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i c y k ξ ω,
      vecIncrFun (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i (fun ω => k (ξ ω)) ω,
      (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr i (fun _ => h) ω)) P) {B : Set Ω}
    (hB : MeasurableSet[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] B) :
    IntegrableOn (fun ω => ∫ ω', Φ (ξ ω,
        state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k (ξ ω) ω',
        (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).NY (k (ξ ω)) ω',
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr h ω') ∂P) B P ∧
    ∫ ω in B, Φ (ξ ω, stepX (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i c y k ξ ω,
        vecIncrFun (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i (fun ω => k (ξ ω)) ω,
        (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr i (fun _ => h) ω) ∂P
      = ∫ ω in B, (∫ ω', Φ (ξ ω, state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k (ξ ω) ω',
        (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).NY (k (ξ ω)) ω',
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr h ω') ∂P) ∂P := by
  have hbm : Measurable fun x => c.b x (y x) (k x) := hc.cont_b.measurable
  have hΨ : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × ℝ =>
        Φ (p.1, p.1 + τ • c.b p.1 (y p.1) (k p.1) + p.2.1, p.2.2.1, p.2.2.2) :=
    hΦ.comp (measurable_fst.prodMk (((measurable_fst.add
      ((hbm.comp measurable_fst).const_smul τ)).add measurable_snd.fst).prodMk
        (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)))
  obtain ⟨h1, h2⟩ := setIntegral_step 𝒢₀ D h𝒢₀ hind₀ hτ i hξ hξm hc.cont_s hc.cont_k hc.le_s hc.le_k
    (memLp_comp_of_growth hc.cont_s hc.le_s hξ) (memLp_comp_of_growth hc.cont_k hc.le_k hξ) h hΨ hi
    hB
  have e : ∀ x, ∫ ω', Φ (x, x + τ • c.b x (y x) (k x)
        + vecIncr (Fin n) ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr
          (c.s x (y x) (k x)) ω',
        vecIncr (Fin m) ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (k x) ω',
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr h ω') ∂P
      = ∫ ω', Φ (x, state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k x ω',
        (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).NY (k x) ω',
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr h ω') ∂P := fun x => by
    refine integral_congr_ae ?_
    have e1 : state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k x
        = Lp.const 2 P (x + τ • c.b x (y x) (k x)) + vecIncr (Fin n)
          ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (c.s x (y x) (k x)) := rfl
    rw [e1]
    filter_upwards [Lp.coeFn_add (Lp.const 2 P (x + τ • c.b x (y x) (k x))) (vecIncr (Fin n)
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (c.s x (y x) (k x))),
      Lp.coeFn_const (p := 2) (μ := P) (x + τ • c.b x (y x) (k x))] with ω' h3 h4
    rw [h3, Pi.add_apply, h4]
    rfl
  exact ⟨h1.congr (ae_of_all _ fun ω => e (ξ ω)),
    h2.trans (integral_congr_ae (ae_of_all _ fun ω => e (ξ ω)))⟩

variable (hS : S.IsStep (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c v y k) (hξ : MemLp ξ 2 P)
  (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] ξ)
include hS

/-- The residual at a deterministic starting point in coordinates. -/
theorem coeFn_resid (x : EuclideanSpace ℝ (Fin n)) :
    (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).resid (fieldLp hS.good.lipschitzWith
        (state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k x)) (y x) (k x)
      =ᵐ[P] fun ω => v (state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k x ω) - y x
        - (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).NY (k x) ω := by
  set M := levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i
  set F := fieldLp hS.good.lipschitzWith (state M c y k x)
  have e1 : M.resid F (y x) (k x) = F - Lp.const 2 P (y x) - M.NY (k x) := rfl
  rw [e1]
  filter_upwards [Lp.coeFn_sub (F - Lp.const 2 P (y x)) (M.NY (k x)),
    Lp.coeFn_sub F (Lp.const 2 P (y x)), coeFn_fieldLp hS.good.lipschitzWith (state M c y k x),
    Lp.coeFn_const (p := 2) (μ := P) (y x)] with ω h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4]
  rfl

include hξ hξm

/-- **The energy of the martingale increment** is the average of the residual energies. -/
theorem integral_norm_stepM_sq :
    Integrable (fun ω => ‖(levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).resid
      (fieldLp hS.good.lipschitzWith (state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k (ξ ω)))
        (y (ξ ω)) (k (ξ ω))‖ ^ 2) P ∧
    ∫ ω, ‖stepM (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i c y k v ξ ω‖ ^ 2 ∂P
      = ∫ ω, ‖(levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).resid (fieldLp hS.good.lipschitzWith
        (state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k (ξ ω))) (y (ξ ω)) (k (ξ ω))‖ ^ 2
          ∂P := by
  obtain ⟨K, hc⟩ := hS.exists_stepBound
  have hvc := hS.good.lipschitzWith.continuous
  have hΦ : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × ℝ => ‖v p.2.1 - y p.1 - p.2.2.1‖ ^ 2 := by
    have := hc.cont_y
    fun_prop
  obtain ⟨h1, h2⟩ := setIntegral_step_state (G := G) 𝒢₀ D h𝒢₀ hind₀ hτ i hc hξ hξm 0 hΦ
    (integrable_norm_sq_of_memLp (memLp_stepM hc hξ hξm hS.good.lipschitzWith)) MeasurableSet.univ
  have e : ∀ x, ∫ ω', ‖v (state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k x ω') - y x
      - (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).NY (k x) ω'‖ ^ 2 ∂P
      = ‖(levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).resid (fieldLp hS.good.lipschitzWith
        (state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k x)) (y x) (k x)‖ ^ 2 := fun x => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_resid 𝒢₀ D h𝒢₀ hind₀ hτ i hS x] with ω' h
    rw [h, real_inner_self_eq_norm_sq]
  rw [integrableOn_univ] at h1
  rw [setIntegral_univ, setIntegral_univ] at h2
  exact ⟨h1.congr (ae_of_all _ fun ω => e (ξ ω)),
    h2.trans (integral_congr_ae (ae_of_all _ fun ω => e (ξ ω)))⟩

/-- **The expected potential after the step** is the average over the starting point. -/
theorem integral_potential_stepX (hvd : Differentiable ℝ v) :
    Integrable (fun ω => ∫ ω', S.potential (GX G) v
      (state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k (ξ ω) ω') ∂P) P ∧
    ∫ ω, S.potential (GX G) v (stepX (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i c y k ξ ω) ∂P
      = ∫ ω, (∫ ω', S.potential (GX G) v
        (state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k (ξ ω) ω') ∂P) ∂P := by
  obtain ⟨K, hc⟩ := hS.exists_stepBound
  have hm : Measurable (S.potential (GX G) v) := S.measurable_potential
  have hi : Integrable (fun ω => S.potential (GX G) v
      (stepX (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i c y k ξ ω)) P := by
    have h1 := memLp_stepX hc hξ hξm
    refine (((integrable_const (1 : ℝ)).add (integrable_norm_sq_of_memLp h1)).const_mul
      (finrank ℝ (EuclideanSpace ℝ (Fin n)) / S.cQ)).mono'
      (hm.comp_aemeasurable h1.1.aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (S.potential_nonneg hS.good (hvd _))]
    exact S.potential_le hS.good (hvd _)
  obtain ⟨h1, h2⟩ := setIntegral_step_state (G := G) 𝒢₀ D h𝒢₀ hind₀ hτ i hc hξ hξm 0
    (Φ := fun p => S.potential (GX G) v p.2.1) (hm.comp measurable_snd.fst) hi MeasurableSet.univ
  rw [integrableOn_univ] at h1
  rw [setIntegral_univ, setIntegral_univ] at h2
  exact ⟨h1, h2⟩

/-- **The martingale increment is centred given the past.** -/
theorem setIntegral_stepM (b : Fin m) {B : Set Ω}
    (hB : MeasurableSet[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] B) :
    ∫ ω in B, stepM (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i c y k v ξ ω b ∂P = 0 := by
  obtain ⟨K, hc⟩ := hS.exists_stepBound
  have hvc := hS.good.lipschitzWith.continuous
  have hΦ : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × ℝ => (v p.2.1 - y p.1 - p.2.2.1) b := by
    have := hc.cont_y
    fun_prop
  obtain ⟨h1, h2⟩ := setIntegral_step_state (G := G) 𝒢₀ D h𝒢₀ hind₀ hτ i hc hξ hξm 0 hΦ
    ((memLp_piLp_iff.1 (memLp_stepM hc hξ hξm hS.good.lipschitzWith) b).integrable one_le_two) hB
  refine h2.trans (setIntegral_eq_zero_of_forall_eq_zero fun ω _ => ?_)
  have hp : (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).IsProj (fieldLp hS.good.lipschitzWith
      (state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k (ξ ω))) (y (ξ ω)) (k (ξ ω)) :=
    (isOneStep_iff_isProj hS.good.lipschitzWith).1 (hS.sol (ξ ω))
  let M := levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i
  let R := M.resid (fieldLp hS.good.lipschitzWith (state M c y k (ξ ω))) (y (ξ ω)) (k (ξ ω))
  have h4 : inner ℝ (Lp.const 2 P (EuclideanSpace.single b (1 : ℝ))) R = 0 := by
    change inner ℝ _ (fieldLp hS.good.lipschitzWith (state M c y k (ξ ω)) - Lp.const 2 P (y (ξ ω))
      - M.NY (k (ξ ω))) = 0
    rw [inner_sub_right, inner_sub_right, M.inner_const_NY, inner_const_const, sub_zero]
    exact sub_eq_zero.2 (hp.inner_const _)
  rw [L2.inner_def] at h4
  refine Eq.trans (integral_congr_ae ?_) h4
  filter_upwards [coeFn_resid 𝒢₀ D h𝒢₀ hind₀ hτ i hS (ξ ω),
    Lp.coeFn_const (p := 2) (μ := P) (EuclideanSpace.single b (1 : ℝ))] with ω' h5 h6
  rw [h5, h6]
  simp [EuclideanSpace.inner_single_left]

/-- The martingale increment is orthogonal to `1_B I(h)` for every event `B` of the past. -/
theorem setIntegral_stepM_mul (b : Fin m) (h : LevyL2Integrand d ν) {B : Set Ω}
    (hB : MeasurableSet[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] B) :
    ∫ ω in B, stepM (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i c y k v ξ ω b
      * (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr i (fun _ => h) ω ∂P = 0 := by
  obtain ⟨K, hc⟩ := hS.exists_stepBound
  have hvc := hS.good.lipschitzWith.continuous
  have hΦ : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × ℝ => (v p.2.1 - y p.1 - p.2.2.1) b * p.2.2.2 := by
    have := hc.cont_y
    fun_prop
  have hI : MemLp ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr i (fun _ => h)) 2 P :=
    (Lp.memLp _).ae_eq (incr_const 𝒢₀ D h𝒢₀ hind₀ hτ i h).symm
  obtain ⟨h1, h2⟩ := setIntegral_step_state (G := G) 𝒢₀ D h𝒢₀ hind₀ hτ i hc hξ hξm h hΦ
    ((memLp_piLp_iff.1 (memLp_stepM hc hξ hξm hS.good.lipschitzWith) b).integrable_mul hI) hB
  refine h2.trans (setIntegral_eq_zero_of_forall_eq_zero fun ω _ => ?_)
  have hp : (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).IsProj (fieldLp hS.good.lipschitzWith
      (state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k (ξ ω))) (y (ξ ω)) (k (ξ ω)) :=
    (isOneStep_iff_isProj hS.good.lipschitzWith).1 (hS.sol (ξ ω))
  set κ := (integrandCoordEquiv ν (Fin m) (Fin d)).symm (PiLp.single 2 b h) with hκ
  have h4 := hp.inner_NY_resid κ
  rw [L2.inner_def] at h4
  refine Eq.trans (integral_congr_ae ?_) h4
  filter_upwards [coeFn_resid 𝒢₀ D h𝒢₀ hind₀ hτ i hS (ξ ω),
    coeFn_vecIncr ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr κ] with ω' h5 h6
  have h8 : ∀ j, (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).NY κ ω' j = if j = b then
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr h ω' else 0 := fun j => by
    refine (h6 j).trans ?_
    rw [hκ, LinearIsometryEquiv.apply_symm_apply]
    split_ifs with hj
    · subst hj; simp
    · simp [hj]
  rw [h5, PiLp.inner_apply]
  simp [h8]

/-- **The martingale increment is orthogonal to every increment of the cell.** -/
theorem inner_step_I_stepM (b : Fin m)
    (hM : MemLp (fun ω => stepM (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i c y k v ξ ω b) 2 P)
    (U : lpMeas (LevyL2Integrand d ν) ℝ
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc) 2 P) :
    inner ℝ (((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).I U) (hM.toLp _) = 0 := by
  rw [real_inner_comm]
  refine apply_eq_zero_of_indicatorConstLp
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient i.castSucc)
    ((innerSL ℝ (hM.toLp _)).comp ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).I)
    (fun B hB hB' h => ?_) U
  change inner ℝ (hM.toLp _) (((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).I _) = 0
  rw [L2.inner_def, ← setIntegral_stepM_mul 𝒢₀ D h𝒢₀ hind₀ hτ i hS hξ hξm b h hB,
    ← integral_indicator ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _ B hB)]
  refine integral_congr_ae ?_
  filter_upwards [hM.coeFn_toLp, coeFn_step_I_indicatorConstLp 𝒢₀ D h𝒢₀ hind₀ hτ i hB hB' h,
    incr_const 𝒢₀ D h𝒢₀ hind₀ hτ i h] with ω h1 h2 h3
  rw [h1, h2]
  by_cases hω : ω ∈ B
  · simp [hω, h3, mul_comm]
  · simp [hω]

end Levy

end APosteriori.OneStep
