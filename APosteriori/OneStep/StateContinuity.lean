/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.MollifiedField
import APosteriori.OneStep.PotentialIncrement
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Continuity of the expected potential in the starting point

The state after one step from `x` is a continuous function of `x` with values in `L²`. For a
continuous bounded function `ψ` and a continuous family `U_x` in `L²`, the expectation
`E (1 + |U_x|²) ψ(U_x)` is continuous in `x`. The trace of `R_{∇ṽ}` is continuous and bounded for a
mollified field `ṽ`, so the expected potential `x ↦ E 𝔣[ṽ](U_x)` is continuous.

## Main statements

* `StepConst.IsStep.continuous_state` — continuity of the solution and of the state.
* `continuous_integral_mul_one_add_sq` — continuity of expectations of quadratic growth.
* `StepConst.IsStep.continuous_integral_potential` — continuity of the expected potential.
-/

namespace APosteriori.OneStep

open MeasureTheory Filter Topology Module

/-- A map with `|δq|² ≤ g(x, x')`, `g` continuous and zero on the diagonal, is continuous. -/
theorem continuous_of_sq_norm_sub_le {X Z : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Z] {q : X → Z}
    {g : X × X → ℝ} (hg : Continuous g) (hg0 : ∀ x, g (x, x) = 0)
    (hq : ∀ x x', ‖q x - q x'‖ ^ 2 ≤ g (x, x')) : Continuous q := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Filter.Tendsto (fun x' => g (x', x)) (nhds x) (nhds 0) := by
    have h2 := (hg.comp (Continuous.prodMk continuous_id (continuous_const (y := x)))).tendsto x
    simpa [hg0, Function.comp_def] using h2
  have h3 := (Real.continuous_sqrt.tendsto 0).comp
    (squeeze_zero (fun _ => sq_nonneg _) (fun x' => hq x' x) h1)
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h3

/-- Expectations of quadratic growth depend continuously on the variable in `L²`. -/
theorem continuous_integral_mul_one_add_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {ψ : X → ℝ} (hψ : Continuous ψ) {C : ℝ} (hC : ∀ u, |ψ u| ≤ C) :
    Continuous fun U : Lp X 2 P => ∫ ω, (1 + ‖U ω‖ ^ 2) * ψ (U ω) ∂P := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hm : ∀ U : Lp X 2 P, AEStronglyMeasurable (fun ω => ψ (U ω)) P := fun U =>
    hψ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U)
  have hw : ∀ U : Lp X 2 P, Integrable (fun ω => 1 + ‖U ω‖ ^ 2) P := fun U =>
    (integrable_const _).add (integrable_norm_sq_lp U).1
  have hi : ∀ U V : Lp X 2 P, Integrable (fun ω => (1 + ‖V ω‖ ^ 2) * ψ (U ω)) P := fun U V =>
    (hw V).mul_bdd (c := C) (hm U) (ae_of_all _ fun ω => hC _)
  refine continuous_iff_seqContinuous.2 fun Us U hU => tendsto_of_subseq_tendsto fun ns hns => ?_
  have hUn : Tendsto (fun j => Us (ns j)) atTop (𝓝 U) := hU.comp hns
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hUn).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hV : Tendsto (fun j => Us (ns (ms j))) atTop (𝓝 U) := hUn.comp hms.tendsto_atTop
  set V := fun j => Us (ns (ms j)) with hVdef
  -- the weight of the limit
  have h1 : Tendsto (fun j => ∫ ω, (1 + ‖U ω‖ ^ 2) * ψ (V j ω) ∂P) atTop
      (𝓝 (∫ ω, (1 + ‖U ω‖ ^ 2) * ψ (U ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => (1 + ‖U ω‖ ^ 2) * C)
      (fun j => (hi (V j) U).1) ((hw U).mul_const C) (fun j => ae_of_all _ fun ω => ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖U ω‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
    · filter_upwards [hae] with ω h
      exact ((hψ.tendsto _).comp h).const_mul _
  -- the difference of the weights
  have h2 : Tendsto (fun j => ∫ ω, (1 + ‖V j ω‖ ^ 2) * ψ (V j ω) ∂P
      - ∫ ω, (1 + ‖U ω‖ ^ 2) * ψ (V j ω) ∂P) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j => C * (2 * ‖V j - U‖ ^ 2 + 2 * (‖U‖ * ‖V j - U‖))) atTop (𝓝 0) := by
      have h4 := tendsto_iff_norm_sub_tendsto_zero.1 hV
      have h5 := (((h4.pow 2).const_mul 2).add ((h4.const_mul ‖U‖).const_mul 2)).const_mul C
      simpa using h5
    refine squeeze_zero_norm (fun j => ?_) h3
    obtain ⟨i1, e1⟩ := integrable_norm_sq_lp (V j - U)
    set f : Lp ℝ 2 P := (Lp.memLp U).norm.toLp _ with hf
    set g : Lp ℝ 2 P := (Lp.memLp (V j - U)).norm.toLp _ with hg
    have ef : ‖f‖ = ‖U‖ := by
      rw [hf, Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
    have eg : ‖g‖ = ‖V j - U‖ := by
      rw [hg, Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
    have e2 : (fun ω => inner ℝ (f ω) (g ω)) =ᵐ[P] fun ω => ‖U ω‖ * ‖(V j - U) ω‖ := by
      filter_upwards [(Lp.memLp U).norm.coeFn_toLp, (Lp.memLp (V j - U)).norm.coeFn_toLp]
        with ω a1 a2
      rw [a1, a2]; simp [mul_comm]
    have i2 : Integrable (fun ω => ‖U ω‖ * ‖(V j - U) ω‖) P :=
      (L2.integrable_inner (𝕜 := ℝ) f g).congr e2
    have b2 : ∫ ω, ‖U ω‖ * ‖(V j - U) ω‖ ∂P ≤ ‖U‖ * ‖V j - U‖ := by
      rw [← integral_congr_ae e2, ← L2.inner_def, ← ef, ← eg]
      exact real_inner_le_norm f g
    rw [← integral_sub (hi _ _) (hi _ _)]
    refine (norm_integral_le_of_norm_le
      (((i1.const_mul 2).add (i2.const_mul 2)).const_mul C) ?_).trans ?_
    · filter_upwards [Lp.coeFn_sub (V j) U] with ω a1
      rw [Pi.add_apply, a1, Pi.sub_apply, ← sub_mul, norm_mul, mul_comm C]
      refine mul_le_mul ?_ (hC _) (norm_nonneg _) (by positivity)
      rw [Real.norm_eq_abs, abs_le]
      have a2 : ‖V j ω‖ ≤ ‖U ω‖ + ‖V j ω - U ω‖ := norm_le_norm_add_norm_sub' _ _
      have a3 : ‖U ω‖ ≤ ‖V j ω‖ + ‖V j ω - U ω‖ := by
        rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub' _ _
      have a4 := norm_nonneg (V j ω)
      have a5 := norm_nonneg (U ω)
      have a6 := norm_nonneg (V j ω - U ω)
      constructor <;> nlinarith
    · rw [integral_const_mul]
      simp only [Pi.add_apply]
      rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul,
        e1]
      gcongr
  have h3 := h2.add h1
  simpa using h3

namespace StepConst

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {X Y A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {P : Measure Ω} [IsProbabilityMeasure P] {G : X →L[ℝ] Y} {Λ L T₀ β γ a : ℝ}
  {S : StepConst Λ L T₀ β γ a} {τ : ℝ} {N : CellNoise P G A B τ} {c : PtCoeffs X Y A B}
  {v y : X → Y} {k : X → B}

/-- The solution of the one-step problem and the state after one step depend continuously on
`x`. -/
theorem IsStep.continuous_state (h : S.IsStep N c v y k) :
    Continuous y ∧ Continuous k ∧ Continuous (state N c y k) := by
  obtain ⟨hy, hk⟩ := continuous_kernel h.good h.lipSq h.Λ_nonneg h.mono h.β_nonneg h.γ_nonneg
    h.le_τ₀ h.sol h.good_next
  have hg : Continuous fun p : X × X =>
      Λ * (‖p.1 - p.2‖ ^ 2 + ‖y p.1 - y p.2‖ ^ 2 + ‖k p.1 - k p.2‖ ^ 2) := by fun_prop
  have hb : Continuous fun x => c.b x (y x) (k x) := 
    continuous_of_sq_norm_sub_le hg (fun x => by simp) fun x x' => h.lipSq.b_le
  have hs : Continuous fun x => c.s x (y x) (k x) := 
    continuous_of_sq_norm_sub_le hg (fun x => by simp) fun x x' => by
      have := h.lipSq.b_add_s_le (x := x) (x' := x') (y := y x) (y' := y x') (k := k x)
        (k' := k x')
      linarith [sq_nonneg ‖c.b x (y x) (k x) - c.b x' (y x') (k x')‖]
  refine ⟨hy, hk, ?_⟩
  unfold state CellNoise.next
  exact ((Lp.constL 2 P ℝ).continuous.comp (continuous_id.add (hb.const_smul τ))).add
    (N.NX.continuous.comp hs)

/-- **The expected potential is continuous in the starting point** for a continuously
differentiable field `v`. -/
theorem IsStep.continuous_integral_potential [FiniteDimensional ℝ X] (h : S.IsStep N c v y k)
    (hv : ContDiff ℝ 1 v) :
    Continuous fun x => ∫ ω, S.potential G v (state N c y k x ω) ∂P := by
  have hd := hv.differentiable (by simp)
  have hco := fun u => h.good.energyCoer_fderiv (hd u).hasFDerivAt
  have hψ : Continuous fun u => energyTrace G S.ε S.θ (fderiv ℝ v u) := by
    unfold energyTrace
    refine continuous_finsetSum _ fun j _ => continuous_iff_continuousAt.2 fun u => ?_
    exact ((hco u).continuousAt_energyVal S.cQ_pos _).comp
      (hv.continuous_fderiv (by simp)).continuousAt
  exact (continuous_integral_mul_one_add_sq hψ (C := finrank ℝ X / S.cQ) fun u => by
    rw [abs_of_nonneg ((hco u).energyTrace_nonneg S.cQ_pos)]
    exact (hco u).energyTrace_le S.cQ_pos).comp h.continuous_state.2.2

end StepConst

end APosteriori.OneStep
