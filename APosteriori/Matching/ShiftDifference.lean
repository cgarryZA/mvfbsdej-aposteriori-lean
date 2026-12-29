/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridCoefficients
import APosteriori.Matching.DriftDifference
import MVFBSDEJ.WellPosedness.Stability.ForwardSupAt

/-!
# Shifted differences of the decoupling flow

Let `S = X + κ Gᵀ Y` along a solution of the system of matching data and let
`V^a_t = v_t(S_t + a) - v_t(S_t)` for a vector `a`. Then `|V^a| ≤ K|a|`, and the mean square of the
increments of `V^a` is bounded by the increments of the function `t ↦ 𝔼|V^a_t|² + C|a|² t`.

## Main definitions

* `MatchingData.shiftDiff` — the process `V^a`.
* `MatchingData.shiftConst` — the constant `C`.

## Main statements

* `MatchingData.IsFlow.abs_integral_inner_shiftDiff_le` — `|𝔼⟨V_0, V_r - V_0⟩| ≤ C|a|² r`.
* `MatchingData.IsFlow.integral_shiftDiff_sub_sq_le` — the bound of the increments.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.BrownianPoisson
open MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.Existence
open APosteriori.WellPosedness.System LevyStochCalc.BSDEJ.Solves

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {T L α β₁ β₂ : ℝ}
  {M : MatchingData ν n m d}

namespace MatchingData

/-- The process `v_t(S_t + a) - v_t(S_t)`, `S = X + κ Gᵀ Y`. -/
noncomputable def shiftDiff (M : MatchingData ν n m d)
    (v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (X : Fin n → ℝ → Ω → ℝ)
    (Y : Fin m → ℝ → Ω → ℝ) (a : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin m) :=
  v t (stateVec (M.stateS X Y) t ω + a) - v t (stateVec (M.stateS X Y) t ω)

/-- The constant of the first-order estimate, from the Lipschitz constant `K` of the flow and the
stability constant `A`. -/
noncomputable def shiftConst (M : MatchingData ν n m d) (L A : ℝ) (K : ℝ≥0) : ℝ :=
  K * (K * (n * ((1 + M.κ * ‖GX M.Gᵀ‖) * L * (2 * (√A * (1 + M.κ * ‖GX M.Gᵀ‖ * K)))))
    + m * (L * (2 * (√A * (1 + M.κ * ‖GX M.Gᵀ‖ * K)))))

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem Admissible.shiftConst_nonneg (h : M.Admissible T L α β₁ β₂) (A : ℝ) (K : ℝ≥0) :
    0 ≤ M.shiftConst L A K := by
  have := h.κ_nonneg
  have := h.L_nonneg
  unfold shiftConst
  positivity

omit [MeasurableSpace.CountablyGenerated E] in
/-- A function known at time `0` is known at every time. -/
theorem stronglyMeasurable_enlJoint_of_zero {F : Type*} [TopologicalSpace F] (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {f : Ω → F}
    (hf : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] f) (t : ℝ) :
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ t] f := by
  rcases le_total 0 t with ht0 | ht0
  · exact hf.mono ((enlJoint 𝒢₀ D h𝒢₀).mono ht0)
  · rw [enlJoint_of_nonpos h𝒢₀ hind₀ ht0]
    rwa [enlJoint_of_nonpos h𝒢₀ hind₀ le_rfl] at hf

namespace IsFlow

variable {K : ℝ≥0} {u v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {ξ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ} {r t A : ℝ}

theorem stronglyMeasurable_stateS (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (t : ℝ) :
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ t] (stateVec (M.stateS X Y) t) := by
  have e : stateVec (M.stateS X Y) t
      = fun ω => stateVec X t ω + M.κ • GX M.Gᵀ (stateVec Y t ω) :=
    funext fun ω => stateVec_stateS X Y t ω
  rw [e]
  exact (hsol.stronglyMeasurable_X t).add
    ((M.κ • GX M.Gᵀ).continuous.comp_stronglyMeasurable (hsol.stronglyMeasurable_Y t))

theorem stronglyMeasurable_shiftDiff (h : M.IsFlow D T K u v)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (ht : t ∈ Set.Icc 0 T)
    (a : EuclideanSpace ℝ (Fin n)) :
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ t] (M.shiftDiff v X Y a t) := by
  have hS := stronglyMeasurable_stateS hsol t
  exact ((h.lip_v t ht).continuous.comp_stronglyMeasurable
    (hS.add (@stronglyMeasurable_const _ _ (enlJoint 𝒢₀ D h𝒢₀ t) _ a))).sub
    ((h.lip_v t ht).continuous.comp_stronglyMeasurable hS)

theorem norm_shiftDiff_le (h : M.IsFlow D T K u v) (ht : t ∈ Set.Icc 0 T)
    (a : EuclideanSpace ℝ (Fin n)) (ω : Ω) : ‖M.shiftDiff v X Y a t ω‖ ≤ K * ‖a‖ := by
  simpa [shiftDiff] using (h.lip_v t ht).norm_sub_le (stateVec (M.stateS X Y) t ω + a)
    (stateVec (M.stateS X Y) t ω)

/-- **The mean of `⟨V_0, V_r - V_0⟩` is of first order in `r`**, for `V = v(S + a) - v(S)`. -/
theorem abs_integral_inner_shiftDiff_le (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (hflow : M.IsFlow D T K u v) (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ)
    (hA : Admissible.stabConst M T L α β₁ β₂ ≤ A) (hr : r ∈ Set.Icc 0 T)
    (a : EuclideanSpace ℝ (Fin n)) :
    |∫ ω, inner ℝ (M.shiftDiff v X Y a 0 ω) (M.shiftDiff v X Y a r ω - M.shiftDiff v X Y a 0 ω) ∂P|
      ≤ M.shiftConst L A K * ‖a‖ ^ 2 * r := by
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hκ := h.κ_nonneg
  have hL := h.L_nonneg
  set S := stateVec (M.stateS X Y)
  have hSm := stronglyMeasurable_stateS hsol
  -- the second solution, whose state starts from `S_0 + a`
  let ζ : Ω → EuclideanSpace ℝ (Fin n) := fun ω => S 0 ω + a - M.κ • GX M.Gᵀ (v 0 (S 0 ω + a))
  have hS0a : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] fun ω => S 0 ω + a :=
    (hSm 0).add (@stronglyMeasurable_const _ _ (enlJoint 𝒢₀ D h𝒢₀ 0) _ a)
  have hζm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ζ :=
    hS0a.sub ((M.κ • GX M.Gᵀ).continuous.comp_stronglyMeasurable
      ((hflow.lip_v 0 h0T).continuous.comp_stronglyMeasurable hS0a))
  have hS0 : ∀ᵐ ω ∂P, S 0 ω = stateVec X 0 ω + M.κ • GX M.Gᵀ (v 0 (S 0 ω)) := by
    filter_upwards [hflow.ae_eq_v hsol h0T] with ω hω
    rw [← stateVec_stateS] at hω
    rw [← hω]
    exact stateVec_stateS X Y 0 ω
  set R : ℝ := 1 + M.κ * ‖GX M.Gᵀ‖ * K
  have hR0 : 0 ≤ R := by positivity
  have hζX : ∀ᵐ ω ∂P, ‖ζ ω - stateVec X 0 ω‖ ≤ R * ‖a‖ := by
    filter_upwards [hS0] with ω hω
    have e : ζ ω - stateVec X 0 ω = a - M.κ • GX M.Gᵀ (M.shiftDiff v X Y a 0 ω) := by
      rw [eq_sub_of_add_eq hω.symm]
      simp only [ζ, shiftDiff, map_sub, smul_sub]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hκ]
    have h1 := (GX M.Gᵀ).le_opNorm (M.shiftDiff v X Y a 0 ω)
    have h2 := hflow.norm_shiftDiff_le (X := X) (Y := Y) h0T a ω
    have h3 : ‖GX M.Gᵀ (M.shiftDiff v X Y a 0 ω)‖ ≤ ‖GX M.Gᵀ‖ * (K * ‖a‖) :=
      h1.trans (by gcongr)
    calc _ ≤ ‖a‖ + M.κ * (‖GX M.Gᵀ‖ * (K * ‖a‖)) := by gcongr
      _ = _ := by ring
  have hX0 : MemLp (stateVec X 0) 2 P :=
    memLp_toLp_of_forall fun i => (hsol.linearFSDEJ i).memLp h0T
  have hζ' := (hζm.mono ((enlJoint 𝒢₀ D h𝒢₀).le 0)).aestronglyMeasurable (μ := P)
  have hζ2 : MemLp ζ 2 P := by
    have h1 : MemLp (fun ω => ζ ω - stateVec X 0 ω) 2 P :=
      MemLp.of_bound ((hζm.mono ((enlJoint 𝒢₀ D h𝒢₀).le 0)).sub
        ((hsol.stronglyMeasurable_X 0).mono ((enlJoint 𝒢₀ D h𝒢₀).le 0))).aestronglyMeasurable _ hζX
    refine (h1.add hX0).congr_norm hζ' (Eventually.of_forall fun ω => ?_)
    simp
  obtain ⟨X', Y', Z', U', γ', hsol'⟩ := h.exists_solves hT hind₀ hζm hζ2
  have hX0eq := hsol.initial_ae_eq hT.le
  have hX0' := hsol'.initial_ae_eq hT.le
  have hξ : ∀ᵐ ω ∂P,
      ‖(WithLp.toLp 2 fun i => ζ ω i - ξ i ω : EuclideanSpace ℝ (Fin n))‖ ≤ R * ‖a‖ := by
    filter_upwards [hζX, hX0eq] with ω h1 h2
    rw [h2] at h1
    exact h1
  have hρ : 0 ≤ R * ‖a‖ := by positivity
  have hf := h.lintegral_driver_sub_le hT hsol' hsol hA hρ hξ hr
  have hb := h.lintegral_stateDrift_sub_le hT hsol' hsol hA hρ hξ hr
  set If : Ω → EuclideanSpace ℝ (Fin m) := fun ω => WithLp.toLp 2 fun k => ∫ s in Set.Icc (0 : ℝ) r,
    (driverProc P T M.coeffs X' Y' Z' U' k ω s - driverProc P T M.coeffs X Y Z U k ω s) with hIf
  set Ib : Ω → EuclideanSpace ℝ (Fin n) := fun ω => WithLp.toLp 2 fun i => ∫ s in Set.Icc (0 : ℝ) r,
    (M.stateDrift T X' Y' i ω s - M.stateDrift T X Y i ω s) with hIb
  have hIfm : Measurable If := (MeasurableEquiv.toLp 2 _).measurable.comp <|
    measurable_pi_lambda _ fun k => (((hsol'.linearBSDEJ k).φ_meas.sub
      (hsol.linearBSDEJ k).φ_meas).stronglyMeasurable.integral_prod_right
        (ν := volume.restrict (Set.Icc 0 r))).measurable
  have hIbm : Measurable Ib := (MeasurableEquiv.toLp 2 _).measurable.comp <|
    measurable_pi_lambda _ fun i => (((linearFSDEJ_stateS hsol' hT.le i).b_meas.sub
      (linearFSDEJ_stateS hsol hT.le i).b_meas).stronglyMeasurable.integral_prod_right
        (ν := volume.restrict (Set.Icc 0 r))).measurable
  have hIfi : Integrable If P :=
    ⟨hIfm.aestronglyMeasurable, hf.trans_lt ENNReal.ofReal_lt_top⟩
  have hIbi : Integrable Ib P :=
    ⟨hIbm.aestronglyMeasurable, hb.trans_lt ENNReal.ofReal_lt_top⟩
  -- the values of the second solution
  set S' := stateVec (M.stateS X' Y')
  have hS'0 : ∀ᵐ ω ∂P, S' 0 ω = S 0 ω + a ∧ stateVec Y' 0 ω = v 0 (S 0 ω + a) := by
    filter_upwards [hX0', hflow.ae_eq_u hsol' h0T] with ω h1 h2
    have h3 : stateVec X' 0 ω = ζ ω := h1
    have h4 : stateVec Y' 0 ω = v 0 (S 0 ω + a) := by
      rw [h2, h3]
      exact hflow.u_apply 0 h0T (S 0 ω + a)
    refine ⟨?_, h4⟩
    rw [show S' 0 ω = _ from stateVec_stateS X' Y' 0 ω, h3, h4]
    exact sub_add_cancel _ _
  have hS'r : ∀ᵐ ω ∂P, S' r ω = S r ω + a + Ib ω := by
    have e1 := fun i => ae_mem_integrablePaths (linearFSDEJ_stateS hsol' hT.le i).b_meas
      (linearFSDEJ_stateS hsol' hT.le i).b_sq
    have e2 := fun i => ae_mem_integrablePaths (linearFSDEJ_stateS hsol hT.le i).b_meas
      (linearFSDEJ_stateS hsol hT.le i).b_sq
    filter_upwards [hS'0, ae_all_iff.2 fun i => (linearFSDEJ_stateS hsol' hT.le i).eqn r hr,
      ae_all_iff.2 fun i => (linearFSDEJ_stateS hsol hT.le i).eqn r hr,
      ae_all_iff.2 fun i => (linearFSDEJ_stateS hsol' hT.le i).initial_ae_eq hT.le,
      ae_all_iff.2 fun i => (linearFSDEJ_stateS hsol hT.le i).initial_ae_eq hT.le,
      ae_all_iff.2 e1, ae_all_iff.2 e2] with ω h1 h2 h3 h4 h5 h6 h7
    refine PiLp.ext fun i => ?_
    have h8 : M.stateS X' Y' i 0 ω = M.stateS X Y i 0 ω + a i :=
      congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h1.1
    have hsub : Set.Icc (0 : ℝ) r ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hr.2
    have h9 := integral_sub ((h6 i).mono_set hsub) ((h7 i).mono_set hsub)
    change M.stateS X' Y' i r ω = M.stateS X Y i r ω + a i
      + ∫ s in Set.Icc (0 : ℝ) r, (M.stateDrift T X' Y' i ω s - M.stateDrift T X Y i ω s)
    rw [h9, h2 i, h3 i]
    linear_combination h8 - h4 i + h5 i
  have hYv : ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ᵐ ω ∂P, stateVec Y t ω = v t (S t ω) := fun ht => by
    filter_upwards [hflow.ae_eq_v hsol ht] with ω hω
    rwa [← stateVec_stateS] at hω
  have hYv' : ∀ᵐ ω ∂P, stateVec Y' r ω = v r (S' r ω) := by
    filter_upwards [hflow.ae_eq_v hsol' hr] with ω hω
    rwa [← stateVec_stateS] at hω
  -- the remainder of the state and the martingale part
  let Q : Ω → EuclideanSpace ℝ (Fin m) := fun ω => v r (S r ω + a) - v r (S r ω + a + Ib ω)
  let N : Ω → EuclideanSpace ℝ (Fin m) := fun ω =>
    (stateVec Y' r ω - stateVec Y r ω) - (stateVec Y' 0 ω - stateVec Y 0 ω) + If ω
  have hvm : Measurable (v r) := (hflow.lip_v r hr).continuous.measurable
  have hSrm : Measurable (S r) := ((hSm r).mono ((enlJoint 𝒢₀ D h𝒢₀).le r)).measurable
  have hQm : Measurable Q := (hvm.comp (hSrm.add_const a)).sub
    (hvm.comp ((hSrm.add_const a).add hIbm))
  have hQle : ∀ ω, ‖Q ω‖ ≤ K * ‖Ib ω‖ := fun ω => by
    simpa using (hflow.lip_v r hr).norm_sub_le (S r ω + a) (S r ω + a + Ib ω)
  have hQi : Integrable Q P := (hIbi.norm.const_mul (K : ℝ)).mono' hQm.aestronglyMeasurable
    (Eventually.of_forall hQle)
  set V := M.shiftDiff v X Y a
  have hV0m : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] (V 0) :=
    hflow.stronglyMeasurable_shiftDiff hsol h0T a
  have hV0m' : Measurable (V 0) := (hV0m.mono ((enlJoint 𝒢₀ D h𝒢₀).le 0)).measurable
  have hVb : ∀ ω, ‖V 0 ω‖ ≤ K * ‖a‖ := hflow.norm_shiftDiff_le h0T a
  have hdec : ∀ᵐ ω ∂P, V r ω - V 0 ω = Q ω - If ω + N ω := by
    filter_upwards [hS'0, hS'r, hYv h0T, hYv hr, hYv'] with ω h1 h2 h3 h4 h5
    simp only [V, shiftDiff, Q, N]
    change (v r (S r ω + a) - v r (S r ω)) - (v 0 (S 0 ω + a) - v 0 (S 0 ω)) = _
    rw [h1.2, h3, h4, h5, h2]
    abel
  have hNi : ∀ k, Integrable (fun ω => N ω k) P := fun k => by
    have hm : ∀ {t : ℝ}, t ∈ Set.Icc 0 T → Integrable (Y' k t) P ∧ Integrable (Y k t) P :=
      fun ht => ⟨((((hsol'.linearBSDEJ k).linearFSDEJ (EventuallyEq.refl _ _) hT.le).memLp
        ht).integrable one_le_two), ((((hsol.linearBSDEJ k).linearFSDEJ (EventuallyEq.refl _ _)
        hT.le).memLp ht).integrable one_le_two)⟩
    exact (((hm hr).1.sub (hm hr).2).sub ((hm h0T).1.sub (hm h0T).2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hIfi)
  have hVk : ∀ k ω, |V 0 ω k| ≤ K * ‖a‖ := fun k ω => (PiLp.norm_apply_le (V 0 ω) k).trans (hVb ω)
  have hN0 : ∀ k, ∫ ω, V 0 ω k * N ω k ∂P = 0 := fun k => by
    have key := (((hsol'.linearBSDEJ k).linearFSDEJ (EventuallyEq.refl _ _) hT.le).sub
      ((hsol.linearBSDEJ k).linearFSDEJ (EventuallyEq.refl _ _) hT.le) hT.le).truncate hr.2
    have h1 := key.integral_mul_sub_eq_zero hr.1 (η := fun ω => V 0 ω k) (fun t =>
      stronglyMeasurable_enlJoint_of_zero h𝒢₀ hind₀
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable hV0m) t) (hVk k)
    refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans h1
    have h2 : ∫ s in Set.Icc (0 : ℝ) r, (Set.Icc (0 : ℝ) r).indicator (fun _ =>
          -driverProc P T M.coeffs X' Y' Z' U' k ω s - -driverProc P T M.coeffs X Y Z U k ω s) s
        = -If ω k := by
      change _ = -∫ s in Set.Icc (0 : ℝ) r, _
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      simp only [Set.indicator_of_mem hs]
      ring
    simp only [h2]
    simp only [N, PiLp.add_apply, PiLp.sub_apply, stateVec]
    ring
  have hVN : Integrable (fun ω => ∑ k, V 0 ω k * N ω k) P := integrable_finsetSum _ fun k _ =>
    (hNi k).bdd_mul ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp
      hV0m').aestronglyMeasurable (Eventually.of_forall (hVk k))
  have hI2 : Integrable (fun ω => inner ℝ (V 0 ω) (Q ω - If ω)) P := by
    refine ((hQi.sub hIfi).norm.const_mul (K * ‖a‖)).mono'
      (hV0m'.aestronglyMeasurable.inner (hQm.sub hIfm).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    gcongr
    · exact hVb ω
    · exact le_rfl
  have heq : ∫ ω, inner ℝ (V 0 ω) (V r ω - V 0 ω) ∂P = ∫ ω, inner ℝ (V 0 ω) (Q ω - If ω) ∂P := by
    have e1 : ∀ᵐ ω ∂P, inner ℝ (V 0 ω) (V r ω - V 0 ω)
        = inner ℝ (V 0 ω) (Q ω - If ω) + ∑ k, V 0 ω k * N ω k := by
      filter_upwards [hdec] with ω hω
      rw [hω, inner_add_right]
      congr 1
      simp [PiLp.inner_apply, mul_comm]
    rw [integral_congr_ae e1, integral_add hI2 hVN, integral_finsetSum _ fun k _ => ?_]
    · simp [hN0]
    · exact (hNi k).bdd_mul ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp
        hV0m').aestronglyMeasurable (Eventually.of_forall (hVk k))
  have hreal : ∀ {k : ℕ} {f : Ω → EuclideanSpace ℝ (Fin k)} {c : ℝ}, 0 ≤ c →
      Integrable f P → ∫⁻ ω, ‖f ω‖ₑ ∂P ≤ ENNReal.ofReal c → ∫ ω, ‖f ω‖ ∂P ≤ c := by
    intro k f c hc hf hle
    rw [integral_norm_eq_lintegral_enorm hf.1]
    exact ENNReal.toReal_le_of_le_ofReal hc hle
  have hr0 := hr.1
  have hfr := hreal (by positivity) hIfi hf
  have hbr := hreal (by positivity) hIbi hb
  rw [heq, ← Real.norm_eq_abs]
  calc ‖∫ ω, inner ℝ (V 0 ω) (Q ω - If ω) ∂P‖
      ≤ ∫ ω, K * ‖a‖ * (K * ‖Ib ω‖ + ‖If ω‖) ∂P := by
        refine norm_integral_le_of_norm_le (g := fun ω => K * ‖a‖ * (K * ‖Ib ω‖ + ‖If ω‖))
          (((hIbi.norm.const_mul _).add hIfi.norm).const_mul _) (Eventually.of_forall fun ω => ?_)
        refine (norm_inner_le_norm _ _).trans ?_
        gcongr
        · exact hVb ω
        · exact (norm_sub_le _ _).trans (by gcongr; exact hQle ω)
    _ = K * ‖a‖ * (K * ∫ ω, ‖Ib ω‖ ∂P + ∫ ω, ‖If ω‖ ∂P) := by
        rw [integral_const_mul, integral_add (hIbi.norm.const_mul _) hIfi.norm, integral_const_mul]
    _ ≤ K * ‖a‖ * (K * (n * ((1 + M.κ * ‖GX M.Gᵀ‖) * L * (2 * (√A * (R * ‖a‖)))) * r)
          + m * (L * (2 * (√A * (R * ‖a‖)))) * r) := by gcongr
    _ = _ := by
        unfold shiftConst
        ring

/-- **The increments of `V = v(S + a) - v(S)`**: `𝔼|V_r - V_t|²` is at most the increment over
`[t, r]` of `t ↦ 𝔼|V_t|² + 2C|a|² t`. -/
theorem integral_shiftDiff_sub_sq_le (h : M.Admissible T L α β₁ β₂)
    (hflow : M.IsFlow D T K u v) (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ)
    (hA : ∀ s ∈ Set.Icc 0 T, Admissible.stabConst M s L α β₁ β₂ ≤ A) (ht : 0 ≤ t) (htr : t ≤ r)
    (hrT : r ≤ T) (a : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, ‖M.shiftDiff v X Y a r ω - M.shiftDiff v X Y a t ω‖ ^ 2 ∂P
      ≤ (∫ ω, ‖M.shiftDiff v X Y a r ω‖ ^ 2 ∂P + 2 * (M.shiftConst L A K * ‖a‖ ^ 2) * r)
        - (∫ ω, ‖M.shiftDiff v X Y a t ω‖ ^ 2 ∂P + 2 * (M.shiftConst L A K * ‖a‖ ^ 2) * t) := by
  rcases htr.eq_or_lt with rfl | htr'
  · simp
  have htT : t < T := htr'.trans_le hrT
  have key := abs_integral_inner_shiftDiff_le (r := r - t) (h.shift ht) (sub_pos.2 htT)
    (hflow.shift ht) (hsol.restart ht htT.le)
    (hA (T - t) ⟨sub_nonneg.2 htT.le, sub_le_self _ ht⟩)
    ⟨sub_nonneg.2 htr, sub_le_sub_right hrT t⟩ a
  have e : ∀ s, 0 ≤ s → (M.shift t).shiftDiff (fun q => v (t + q)) (shiftState t X)
      (shiftState t Y) a s = M.shiftDiff v X Y a (t + s) := fun s hs => by
    funext ω
    simp only [shiftDiff, stateVec_stateS, stateVec_shiftState _ hs]
    rfl
  rw [e 0 le_rfl, e _ (sub_nonneg.2 htr), add_zero, add_sub_cancel] at key
  change _ ≤ M.shiftConst L A K * ‖a‖ ^ 2 * (r - t) at key
  set V := M.shiftDiff v X Y a
  have hV : ∀ s ∈ Set.Icc 0 T, MemLp (V s) 2 P := fun s hs =>
    MemLp.of_bound ((hflow.stronglyMeasurable_shiftDiff hsol hs a).mono
      ((enlJoint 𝒢₀ D h𝒢₀).le s)).aestronglyMeasurable _
      (Eventually.of_forall (hflow.norm_shiftDiff_le hs a))
  have hVr := hV r ⟨ht.trans htr, hrT⟩
  have hVt := hV t ⟨ht, htT.le⟩
  have hin : Integrable (fun ω => inner ℝ (V t ω) (V r ω - V t ω)) P :=
    CoupledFBSDEJ.integrable_inner_of_memLp hVt (hVr.sub hVt)
  have hr2 := (memLp_two_iff_integrable_sq_norm hVr.1).1 hVr
  have ht2 := (memLp_two_iff_integrable_sq_norm hVt.1).1 hVt
  have hid : ∫ ω, ‖V r ω - V t ω‖ ^ 2 ∂P
      = ∫ ω, ‖V r ω‖ ^ 2 ∂P - ∫ ω, ‖V t ω‖ ^ 2 ∂P
        - 2 * ∫ ω, inner ℝ (V t ω) (V r ω - V t ω) ∂P := by
    have h2 : Integrable (fun ω => ‖V r ω‖ ^ 2 - ‖V t ω‖ ^ 2) P := hr2.sub ht2
    rw [← integral_const_mul, ← integral_sub hr2 ht2, ← integral_sub h2 (hin.const_mul 2)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  rw [hid]
  have := (abs_le.1 key).1
  linarith

end IsFlow

end MatchingData

end APosteriori
