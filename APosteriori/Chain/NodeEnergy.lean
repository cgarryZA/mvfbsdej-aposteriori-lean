/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.NodeStep

/-!
# The energy of a martingale increment and the potential

For a finite mark measure the martingale increment of the step from `ξ` with a mollified field `v`
and next field `v'` satisfies

`E|ΔM|² ≤ τ C (E 𝔣[v](X') − E 𝔣[v'](ξ)) + τ² C' (1 + E|ξ|²)`,

so its energy is of second order up to a telescoping term.

## Main statements

* `norm_resid_step_sq_le` — the bound at a deterministic starting point.
* `integral_norm_stepM_sq_le` — the bound above.
-/

open MeasureTheory ProbabilityTheory Filter WithLp Module
open scoped ENNReal

universe u v w

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.System StepConst

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
  {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (i : Fin N) {n m : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {Λ L T₀ β γ a : ℝ} {S : StepConst Λ L T₀ β γ a}
  {c : PtCoeffs (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
    (WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
    (WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν))}
  {y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {k : EuclideanSpace ℝ (Fin n) →
    WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)}
  {v₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))}

/-- The constant of the second-order term. -/
noncomputable def StepConst.CM (S : StepConst Λ L T₀ β γ a) (G : Matrix (Fin m) (Fin n) ℝ)
    (Cg νE : ℝ) : ℝ :=
  S.CG (GX G) * Cg * S.CP (GX G) Cg + m * ((2 * S.Cv (GX G)) ^ 2 * νE * Cg)

variable (hd : 0 < d) (hv₁ : S.IsGood (GX G) v₁)
  (hS : S.IsStep (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c (mollify ρ v₁) y k) {Cg : ℝ}
  (hCg : 0 ≤ Cg) (hg : ∀ x, ‖y x‖ ^ 2 + ‖k x‖ ^ 2 + (‖c.b x (y x) (k x)‖ ^ 2
    + ‖c.s x (y x) (k x)‖ ^ 2 + ‖c.f x (y x) (k x)‖ ^ 2) ≤ Cg * (1 + ‖x‖ ^ 2))
include hd hv₁ hS hCg hg

/-- The residual energy at a deterministic starting point where the next field is
differentiable. -/
theorem norm_resid_step_sq_le {x : EuclideanSpace ℝ (Fin n)}
    (hx : DifferentiableAt ℝ (nextField c τ y k) x) :
    ‖(levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).resid (fieldLp hS.good.lipschitzWith
        (state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k x)) (y x) (k x)‖ ^ 2
      ≤ τ * (S.CG (GX G) * Cg * (∫ ω, S.potential (GX G) (mollify ρ v₁)
            (state (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) c y k x ω) ∂P
          - S.potential (GX G) (nextField c τ y k) x))
        + τ ^ 2 * (S.CM G Cg (ν.real Set.univ) * (1 + ‖x‖ ^ 2)) := by
  set M := levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i
  have hp : M.IsProj (fieldLp hS.good.lipschitzWith (state M c y k x)) (y x) (k x) :=
    (isOneStep_iff_isProj hS.good.lipschitzWith).1 (hS.sol x)
  have h1 := norm_resid_levyCell_sq_le 𝒢₀ D h𝒢₀ hind₀ hτ i hd G hS.good.lipschitzWith
    (hv₁.differentiable_mollify ρ) (x + τ • c.b x (y x) (k x)) x (c.s x (y x) (k x)) rfl hp
    fun j => fderiv ℝ (nextField c τ y k) x (sigmaCol (c.s x (y x) (k x)) j)
  have h2 := IsStep.sum_sigmaCol_defect_le hv₁ hS hx hCg (by
    linarith [hg x, sq_nonneg ‖y x‖, sq_nonneg ‖k x‖, sq_nonneg ‖c.f x (y x) (k x)‖])
  have hτ1 : τ ≤ 1 := hS.le_τ₀.trans S.τ₀_le_one
  have h3 : ∫ ω, ‖state M c y k x ω - x‖ ^ 2 ∂P ≤ τ * (Cg * (1 + ‖x‖ ^ 2)) := by
    have h4 := M.norm_next_sub_const_sq_le hτ1 (c := c) (x := x) (y := y x) (k := k x)
    have h5 : ‖M.next c x (y x) (k x) - Lp.const 2 P x‖ ^ 2
        = ∫ ω, ‖state M c y k x ω - x‖ ^ 2 ∂P := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (M.next c x (y x) (k x)) (Lp.const 2 P x),
        Lp.coeFn_const (p := 2) (μ := P) x] with ω h6 h7
      rw [h6, Pi.sub_apply, h7, real_inner_self_eq_norm_sq]
      rfl
    rw [← h5]
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ hτ.le)
    linarith [hg x, sq_nonneg ‖y x‖, sq_nonneg ‖k x‖, sq_nonneg ‖c.f x (y x) (k x)‖]
  rw [Real.coe_toNNReal _ (S.Cv_nonneg _)] at h1
  refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left h2 hτ.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3
      (by positivity)) (Nat.cast_nonneg m)) hτ.le)).trans (le_of_eq ?_))
  unfold CM
  ring

/-- **The energy of the martingale increment.** -/
theorem integral_norm_stepM_sq_le {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemLp ξ 2 P)
    (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] ξ)
    (hx : ∀ᵐ ω ∂P, DifferentiableAt ℝ (nextField c τ y k) (ξ ω)) :
    ∫ ω, ‖stepM (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i c y k (mollify ρ v₁) ξ ω‖ ^ 2 ∂P
      ≤ τ * (S.CG (GX G) * Cg * (∫ ω, S.potential (GX G) (mollify ρ v₁)
            (stepX (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i c y k ξ ω) ∂P
          - ∫ ω, S.potential (GX G) (nextField c τ y k) (ξ ω) ∂P))
        + τ ^ 2 * (S.CM G Cg (ν.real Set.univ) * (1 + ∫ ω, ‖ξ ω‖ ^ 2 ∂P)) := by
  obtain ⟨i1, e1⟩ := integral_norm_stepM_sq 𝒢₀ D h𝒢₀ hind₀ hτ i hS hξ hξm
  obtain ⟨i2, e2⟩ := integral_potential_stepX 𝒢₀ D h𝒢₀ hind₀ hτ i hS hξ hξm
    (hv₁.differentiable_mollify ρ)
  have hw : Integrable (fun ω => 1 + ‖ξ ω‖ ^ 2) P :=
    (integrable_const _).add (integrable_norm_sq_of_memLp hξ)
  have i3 : Integrable (fun ω => S.potential (GX G) (nextField c τ y k) (ξ ω)) P := by
    refine (hw.const_mul (finrank ℝ (EuclideanSpace ℝ (Fin n)) / S.cQ)).mono'
      (S.measurable_potential.comp_aemeasurable hξ.1.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hx] with ω h
    rw [Real.norm_of_nonneg (S.potential_nonneg hS.good_next h)]
    exact S.potential_le hS.good_next h
  rw [e1, e2]
  refine (integral_mono_ae i1 ((((i2.sub i3).const_mul (S.CG (GX G) * Cg)).const_mul τ).add
    ((hw.const_mul (S.CM G Cg (ν.real Set.univ))).const_mul (τ ^ 2))) ?_).trans (le_of_eq ?_)
  · filter_upwards [hx] with ω h
    exact norm_resid_step_sq_le 𝒢₀ D h𝒢₀ hind₀ hτ i hd hv₁ hS hCg hg h
  · refine (integral_add (((i2.sub i3).const_mul _).const_mul _)
      ((hw.const_mul _).const_mul _)).trans (congrArg₂ (· + ·) ?_ ?_)
    · rw [integral_const_mul, integral_const_mul]
      exact congrArg _ (congrArg _ (integral_sub i2 i3))
    · rw [integral_const_mul, integral_const_mul,
        integral_add (integrable_const _) (integrable_norm_sq_of_memLp hξ)]
      simp

end APosteriori.OneStep
