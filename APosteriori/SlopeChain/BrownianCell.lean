/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.RandomStep
import APosteriori.OneStep.L2IncrementDensity

/-!
# The noise of a cell without jumps

For a Lévy driver with one Brownian motion and mark measure `0`, the integrands of a cell are the
multiples of one unit integrand. Its increment `ΔW_i` is Gaussian with variance `τ`, the increment
of a square-integrable `ℱ_i`-measurable integrand `Z` is `Z ΔW_i`, and expectations of functions of
an `ℱ_i`-measurable variable and `ΔW_i` are computed by freezing the variable.

## Main definitions

* `cellNoise₁` — the increment `ΔW_i`.

## Main statements

* `map_cellNoise₁` — its law.
* `incr_eq_mul_cellNoise₁` — the increment of an integrand of the past.
* `setIntegral_freeze₁`, `condExp_freeze₁` — the freezing identities.
* `inner_step_I_eq_zero` — orthogonality to every increment from orthogonality to `ΔW_i`.
-/

open MeasureTheory ProbabilityTheory Filter WithLp
open scoped ENNReal NNReal

universe u v w

namespace APosteriori.SlopeChain

open MVFBSDEJ LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ APosteriori.OneStep
  MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.System

section Unit

variable {E : Type*} [MeasurableSpace E]

/-- The unit integrand `(1, 0)`. -/
noncomputable def unitIntegrand (E : Type*) [MeasurableSpace E] :
    LevyL2Integrand 1 (0 : Measure E) := toLp 2 (EuclideanSpace.single 0 1, 0)

instance subsingleton_lp_zero {F : Type*} [NormedAddCommGroup F] :
    Subsingleton (Lp F 2 (0 : Measure E)) :=
  ⟨fun f g => Lp.ext (by rw [ae_zero]; exact Filter.eventually_bot)⟩

/-- Every integrand is a multiple of the unit integrand. -/
theorem eq_smul_unitIntegrand (h : LevyL2Integrand 1 (0 : Measure E)) :
    h = h.fst 0 • unitIntegrand E := by
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ (Subsingleton.elim _ _))
  ext j
  rw [Subsingleton.elim j 0]
  change h.fst 0 = h.fst 0 * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  simp

end Unit

section Cell

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
  (D : LevyDriver.{u, v, w} P 1 (0 : Measure E)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (i : Fin N)

/-- The increment `ΔW_i` of the Brownian motion over the cell `i`. -/
noncomputable def cellNoise₁ : Ω → ℝ :=
  (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr i fun _ => unitIntegrand E

theorem memLp_cellNoise₁ : MemLp (cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i) 2 P :=
  (Lp.memLp _).ae_eq (incr_const 𝒢₀ D h𝒢₀ hind₀ hτ i (unitIntegrand E)).symm

theorem stronglyMeasurable_cellNoise₁ :
    StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.succ]
      (cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i) := by
  unfold cellNoise₁
  rw [HGridDrivers.incr_eq _ i (memLp_const _) stronglyMeasurable_const]
  exact L2IncrementStep.stronglyMeasurable_incrFun _ _

/-- **The increment is Gaussian** with variance `τ`. -/
theorem map_cellNoise₁ :
    P.map (cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i) = gaussianReal 0 τ.toNNReal := by
  have hs := gridNode_nonneg hτ.le (i : ℕ)
  have hst := gridNode_lt_succ hτ (i : ℕ)
  have h1 : cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i
      =ᵐ[P] fun ω => (D.W.W 0).W (gridNode τ (i + 1)) ω - (D.W.W 0).W (gridNode τ i) ω := by
    filter_upwards [incr_const 𝒢₀ D h𝒢₀ hind₀ hτ i (unitIntegrand E),
      coeFn_constIncr_levyStep 𝒢₀ D h𝒢₀ hind₀ hτ i (unitIntegrand E),
      compensatedProfileRepr_coe_zero D hs hst.le] with ω e1 e2 e3
    rw [cellNoise₁, e1, e2, levyCellMap]
    have e4 : (unitIntegrand E).snd = 0 := rfl
    have e5 : (unitIntegrand E).fst 0 = 1 := by simp [unitIntegrand]
    rw [e4, e3, Fin.sum_univ_one, e5]
    simp
  rw [Measure.map_congr h1, (D.W.W 0).increment_gaussian hs hst]
  congr 1
  refine NNReal.eq ?_
  rw [Real.coe_toNNReal _ hτ.le]
  change gridNode τ (i + 1) - gridNode τ i = τ
  simp only [gridNode, Nat.cast_add, Nat.cast_one]
  ring

/-- The increment of an integrand of the past is `Z ΔW_i`. -/
theorem incr_eq_mul_cellNoise₁ {U : Ω → LevyL2Integrand 1 (0 : Measure E)} (hU : MemLp U 2 P)
    (hUm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] U) :
    (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr i U
      =ᵐ[P] fun ω => (U ω).fst 0 * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω := by
  set 𝒟 := levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N with h𝒟
  set a : Ω → ℝ := fun ω => (U ω).fst 0 with ha
  let π : LevyL2Integrand 1 (0 : Measure E) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (Lp ℝ 2 (0 : Measure E)))
  have haL : MemLp a 2 P := π.comp_memLp' hU
  have ham : StronglyMeasurable[𝒟.ℱ i.castSucc] a := π.continuous.comp_stronglyMeasurable hUm
  have hUa : U = fun ω => a ω • unitIntegrand E := funext fun ω => eq_smul_unitIntegrand (U ω)
  let q : Bool → ℝ → LevyL2Integrand 1 (0 : Measure E) := fun b x =>
    cond b (x • unitIntegrand E) (unitIntegrand E)
  have hq : ∀ b, Continuous (q b) := by
    rintro (_ | _)
    · exact continuous_const
    · exact continuous_id.smul continuous_const
  have hK : ∀ b x, ‖q b x‖ ≤ ‖unitIntegrand E‖ * (1 + ‖x‖) := by
    rintro (_ | _) x
    · change ‖unitIntegrand E‖ ≤ _
      nlinarith [norm_nonneg (unitIntegrand E), norm_nonneg x,
        mul_nonneg (norm_nonneg (unitIntegrand E)) (norm_nonneg x)]
    · change ‖x • unitIntegrand E‖ ≤ _
      rw [norm_smul]
      nlinarith [norm_nonneg (unitIntegrand E), norm_nonneg x]
  have hu : ∀ b, MemLp (fun ω => q b (a ω)) 2 P := by
    rintro (_ | _)
    · exact memLp_const _
    · exact hUa ▸ hU
  have hum : ∀ b, StronglyMeasurable[𝒟.ℱ i.castSucc] fun ω => q b (a ω) := fun b =>
    (hq b).comp_stronglyMeasurable ham
  let φ : ℝ × (Bool → ℝ) → ℝ := fun p => min 1 |p.2 true - p.1 * p.2 false|
  have hφ : Measurable φ := by fun_prop
  have hφ0 : ∀ p, 0 ≤ φ p := fun p => le_min zero_le_one (abs_nonneg _)
  have hincr : ∀ b, AEStronglyMeasurable (𝒟.incr i fun ω => q b (a ω)) P := fun b => by
    rw [𝒟.incr_eq i (hu b) (hum b)]
    exact ((𝒟.step i).memLp_incrFun _).1
  have hi : Integrable (fun ω => φ (a ω, fun b => 𝒟.incr i (fun ω' => q b (a ω')) ω)) P := by
    refine Integrable.of_bound (hφ.comp_aemeasurable (haL.1.aemeasurable.prodMk
      (aemeasurable_pi_lambda _ fun b => (hincr b).aemeasurable))).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hφ0 _)]
    exact min_le_left _ _
  obtain ⟨-, h1⟩ := setIntegral_incr_freeze 𝒢₀ D h𝒢₀ hind₀ hτ i haL ham hq hK hu hφ hi
    MeasurableSet.univ
  have h2 : ∀ x : ℝ, ∫ ω', φ (x, fun b => (𝒟.step i).constIncr (q b x) ω') ∂P = 0 := fun x => by
    refine integral_eq_zero_of_ae ?_
    have e : (𝒟.step i).constIncr (q true x) = x • (𝒟.step i).constIncr (unitIntegrand E) :=
      map_smul _ _ _
    filter_upwards [Lp.coeFn_smul x ((𝒟.step i).constIncr (unitIntegrand E))] with ω' h3
    change min 1 |(𝒟.step i).constIncr (q true x) ω' - x * (𝒟.step i).constIncr
      (unitIntegrand E) ω'| = 0
    rw [e, h3]
    simp
  rw [setIntegral_univ, setIntegral_univ] at h1
  have h3 := h1.trans (integral_eq_zero_of_ae (ae_of_all _ fun ω => h2 (a ω)))
  have h4 := (integral_eq_zero_iff_of_nonneg (fun ω => hφ0 _) hi).1 h3
  filter_upwards [h4] with ω h5
  have h6 : |𝒟.incr i (fun ω' => a ω' • unitIntegrand E) ω
      - a ω * 𝒟.incr i (fun _ => unitIntegrand E) ω| = 0 := by
    have h7 : min 1 |𝒟.incr i (fun ω' => a ω' • unitIntegrand E) ω
      - a ω * 𝒟.incr i (fun _ => unitIntegrand E) ω| = 0 := h5
    rcases min_choice 1 |𝒟.incr i (fun ω' => a ω' • unitIntegrand E) ω
      - a ω * 𝒟.incr i (fun _ => unitIntegrand E) ω| with h8 | h8
    · rw [h8] at h7
      exact absurd h7 one_ne_zero
    · rwa [h8] at h7
  have h9 : 𝒟.incr i U = 𝒟.incr i fun ω' => a ω' • unitIntegrand E := congrArg _ hUa
  change 𝒟.incr i U ω = a ω * 𝒟.incr i (fun _ => unitIntegrand E) ω
  rw [h9]
  exact sub_eq_zero.1 (abs_eq_zero.1 h6)

section Freeze

variable {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P)
  (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] ξ)
  {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ)
  (hi : Integrable (fun ω => φ (ξ ω, cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω)) P)
include hξ hξm hφ hi

/-- **Freezing the past**: on an event of `ℱ_i` the expectation of `φ(ξ, ΔW_i)` is that of
`x ↦ E φ(x, n)`, `n ∼ N(0, τ)`, at `x = ξ`. -/
theorem setIntegral_freeze₁ {A : Set Ω}
    (hA : MeasurableSet[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] A) :
    IntegrableOn (fun ω => ∫ n, φ (ξ ω, n) ∂gaussianReal 0 τ.toNNReal) A P ∧
    ∫ ω in A, φ (ξ ω, cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω) ∂P
      = ∫ ω in A, (∫ n, φ (ξ ω, n) ∂gaussianReal 0 τ.toNNReal) ∂P := by
  set 𝒟 := levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N with h𝒟
  have hψ : Measurable fun p : ℝ × (Unit → ℝ) => φ (p.1, p.2 ()) :=
    hφ.comp (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))
  have h := setIntegral_incr_freeze 𝒢₀ D h𝒢₀ hind₀ hτ i hξ hξm
    (q := fun (_ : Unit) _ => unitIntegrand E) (K := ‖unitIntegrand E‖)
    (fun _ => continuous_const) (fun _ x => by
      nlinarith [norm_nonneg (unitIntegrand E), norm_nonneg x,
        mul_nonneg (norm_nonneg (unitIntegrand E)) (norm_nonneg x)])
    (fun _ => memLp_const _) hψ hi hA
  have e : ∀ x, ∫ ω', φ (x, (𝒟.step i).constIncr (unitIntegrand E) ω') ∂P
      = ∫ n, φ (x, n) ∂gaussianReal 0 τ.toNNReal := fun x => by
    rw [← map_cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i, integral_map (f := fun n => φ (x, n))
      (memLp_cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i).1.aemeasurable
      (hφ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [incr_const 𝒢₀ D h𝒢₀ hind₀ hτ i (unitIntegrand E)] with ω' h1
    rw [cellNoise₁, h1]
  exact ⟨h.1.congr (ae_of_all _ fun ω => e (ξ ω)),
    h.2.trans (integral_congr_ae (ae_of_all _ fun ω => e (ξ ω)))⟩

theorem integrable_freeze₁ :
    Integrable (fun ω => ∫ n, φ (ξ ω, n) ∂gaussianReal 0 τ.toNNReal) P :=
  integrableOn_univ.1
    (setIntegral_freeze₁ 𝒢₀ D h𝒢₀ hind₀ hτ i hξ hξm hφ hi MeasurableSet.univ).1

theorem integral_freeze₁ :
    ∫ ω, φ (ξ ω, cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω) ∂P
      = ∫ ω, (∫ n, φ (ξ ω, n) ∂gaussianReal 0 τ.toNNReal) ∂P := by
  have h := (setIntegral_freeze₁ 𝒢₀ D h𝒢₀ hind₀ hτ i hξ hξm hφ hi MeasurableSet.univ).2
  rwa [setIntegral_univ, setIntegral_univ] at h

/-- **The conditional law of the step**: `E[φ(ξ, ΔW_i) | ℱ_i] = E φ(x, n)` at `x = ξ`. -/
theorem condExp_freeze₁ :
    P[fun ω => φ (ξ ω, cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω)
        | (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc]
      =ᵐ[P] fun ω => ∫ n, φ (ξ ω, n) ∂gaussianReal 0 τ.toNNReal := by
  have hu : StronglyMeasurable (Function.uncurry fun x n => φ (x, n)) := hφ.stronglyMeasurable
  have hm : StronglyMeasurable fun x => ∫ n, φ (x, n) ∂gaussianReal 0 τ.toNNReal :=
    hu.integral_prod_right
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _) hi
    (fun A hA _ => (setIntegral_freeze₁ 𝒢₀ D h𝒢₀ hind₀ hτ i hξ hξm hφ hi hA).1)
    (fun A hA _ => (setIntegral_freeze₁ 𝒢₀ D h𝒢₀ hind₀ hτ i hξ hξm hφ hi hA).2.symm)
    (hm.comp_measurable hξm.measurable).aestronglyMeasurable).symm

end Freeze

/-- A square-integrable variable with `E[1_A F ΔW_i] = 0` for all events `A` of `ℱ_i` is
orthogonal to the increments over the cell of all integrands of the past. -/
theorem inner_step_I_eq_zero {F : Ω → ℝ} (hF : MemLp F 2 P)
    (h0 : ∀ A, MeasurableSet[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] A →
      ∫ ω in A, F ω * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω ∂P = 0)
    (U : lpMeas (LevyL2Integrand 1 (0 : Measure E)) ℝ
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc) 2 P) :
    inner ℝ (((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).I U) (hF.toLp F) = 0 := by
  rw [real_inner_comm]
  refine apply_eq_zero_of_indicatorConstLp
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient i.castSucc)
    ((innerSL ℝ (hF.toLp F)).comp ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).I)
    (fun A hA hA' h => ?_) U
  change inner ℝ (hF.toLp F) (((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).I _) = 0
  have hm := (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _ A hA
  have e : ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr h
      = h.fst 0 • ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr
        (unitIntegrand E) := by
    conv_lhs => rw [eq_smul_unitIntegrand h]
    exact map_smul _ _ _
  have h1 : ∫ ω, h.fst 0 * A.indicator (fun ω => F ω * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω) ω ∂P
      = 0 := by
    rw [integral_const_mul, integral_indicator hm, h0 A hA, mul_zero]
  rw [L2.inner_def, ← h1]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp, coeFn_step_I_indicatorConstLp 𝒢₀ D h𝒢₀ hind₀ hτ i hA hA' h,
    incr_const 𝒢₀ D h𝒢₀ hind₀ hτ i (unitIntegrand E), Lp.coeFn_smul (h.fst 0)
      (((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (unitIntegrand E))]
    with ω h2 h3 h4 h5
  rw [h2, h3]
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, e, h5, cellNoise₁, h4]
    simp only [RCLike.inner_apply, conj_trivial, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [hω]

end Cell

end APosteriori.SlopeChain
