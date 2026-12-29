/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Matching.BrownianRate

/-!
# The cell defect of the jump integrand

Along a solution of the system of matching data the cell defect of each coordinate `U^k`, as a
process in `L²(ν)`, on the uniform grid of step `τ` is of order `τ`: the conditional mean of `U^k`
on the cell `[p, q]` is close to the class of `e ↦ (v_p(S_p + H₀(e)) - v_p(S_p))_k`. The measure
`ν` may be infinite.

## Main definitions

* `MatchingData.jumpClass` — the class of `e ↦ (v_t(S_t + H₀(e)) - v_t(S_t))_k` in `L²(ν)`.

## Main statements

* `MatchingData.IsFlow.jump_cell_le` — the estimate of one cell.
* `MatchingData.IsFlow.exists_cellDefect_jump_le` — the rate.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc Topology
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.BrownianPoisson
open MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.Existence
open LevyStochCalc.BSDEJ.HilbertCell LevyStochCalc.Poisson.Compensated LevyStochCalc.Probability

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {T L α β₁ β₂ : ℝ}
  {M : MatchingData ν n m d}

/-- The class of the add-one-point difference is strongly measurable in the base point. -/
theorem stronglyMeasurable_addOnePointClass_base {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Continuous F) {a : E → EuclideanSpace ℝ (Fin n)} (ha : Measurable a) :
    StronglyMeasurable fun x => addOnePointClass ν F a x :=
  stronglyMeasurable_l2Class
    (w := fun (x : EuclideanSpace ℝ (Fin n)) e => F (x + a e) - F x)
    ((hF.measurable.comp (measurable_fst.add (ha.comp measurable_snd))).sub
      (hF.measurable.comp measurable_fst))

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- Truncated sums vanish: `∑_j δ ∫ min(x_j, y) dν → 0` when `∑_j x_j ≤ δ G` and `y` is
integrable, for `δ = T/N → 0`. -/
theorem tendsto_sum_min (hT : 0 ≤ T) {x : ℕ → ℕ → ℝ≥0∞} {G : ℝ≥0∞} (hG : G ≠ ⊤) {y : E → ℝ≥0∞}
    (hy : Measurable y) (hyi : ∫⁻ e, y e ∂ν ≠ ⊤)
    (hx : ∀ N : ℕ, N ≠ 0 → ∑ j ∈ Finset.range N, x N j ≤ ENNReal.ofReal (T / N) * G) :
    Tendsto (fun N : ℕ => ENNReal.ofReal (T / N)
      * ∑ j ∈ Finset.range N, ∫⁻ e, min (x N j) (y e) ∂ν) atTop (𝓝 0) := by
  have h0 : Tendsto (fun N : ℕ => ENNReal.ofReal (T / N)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat T)
  have h1 : Tendsto (fun N : ℕ => ENNReal.ofReal (T / N) * (ENNReal.ofReal (T / N) * G)) atTop
      (𝓝 0) := by
    have h2 := ENNReal.Tendsto.mul_const (b := G) h0 (Or.inr hG)
    rw [zero_mul] at h2
    simpa using ENNReal.Tendsto.mul h0 (Or.inr (by simp)) h2 (Or.inr (by simp))
  have hdom : Tendsto (fun N : ℕ => ∫⁻ e, min (ENNReal.ofReal (T / N)
      * (ENNReal.ofReal (T / N) * G)) (ENNReal.ofReal T * y e) ∂ν) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := ν) (f := fun _ => 0)
      (F := fun (N : ℕ) e => min (ENNReal.ofReal (T / N) * (ENNReal.ofReal (T / N) * G))
        (ENNReal.ofReal T * y e)) (fun e => ENNReal.ofReal T * y e)
      (fun N => measurable_const.min (hy.const_mul _))
      (fun N => Eventually.of_forall fun e => min_le_right _ _)
      (by rw [lintegral_const_mul _ hy]; finiteness)
      (Eventually.of_forall fun e => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun _ => zero_le) (fun _ => min_le_left _ _))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [← lintegral_finsetSum _ fun j _ => measurable_const.min hy,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun e => le_min ?_ ?_
  · exact mul_le_mul_right ((Finset.sum_le_sum fun j _ => min_le_left _ _).trans (hx N hN)) _
  · refine (mul_le_mul_right (Finset.sum_le_sum fun j _ => min_le_right _ _) _).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hN)]

namespace MatchingData

/-- The class of `e ↦ (v_t(S_t + H₀(e)) - v_t(S_t))_k` in `L²(ν)`. -/
noncomputable def jumpClass (M : MatchingData ν n m d)
    (v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (X : Fin n → ℝ → Ω → ℝ)
    (Y : Fin m → ℝ → Ω → ℝ) (k : Fin m) (t : ℝ) (ω : Ω) : Lp ℝ 2 ν :=
  l2Class ν fun e => M.shiftDiff v X Y (M.H₀ e) t ω k

namespace IsFlow

variable {K : ℝ≥0} {u v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {ξ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ} {p q : ℝ}


theorem memLp_shiftDiff_mark (h : M.IsFlow D T K u v) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Fin m)
    (ω : Ω) : MemLp (fun e => M.shiftDiff v X Y (M.H₀ e) t ω k) 2 ν :=
  memLp_addOnePoint_mark (h.lipschitzWith_apply ht k) (Lp.memLp M.H₀)
    (stateVec (M.stateS X Y) t ω)

theorem stronglyMeasurable_jumpClass (h : M.IsFlow D T K u v)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Fin m) :
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ t] (M.jumpClass v X Y k t) := by
  have h1 := stronglyMeasurable_addOnePointClass_base (ν := ν)
    (h.lipschitzWith_apply ht k).continuous (Lp.stronglyMeasurable M.H₀).measurable
  exact h1.comp_measurable (stronglyMeasurable_stateS hsol t).measurable

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem lintegral_mark_lt_top (M : MatchingData ν n m d) : ∫⁻ e, ‖M.H₀ e‖ₑ ^ 2 ∂ν < ⊤ := by
  rw [lintegral_enorm_sq_eq_ofReal (Lp.memLp M.H₀)]
  exact ENNReal.ofReal_lt_top

theorem memLp_addOnePointClass (h : M.IsFlow D T K u v) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (k : Fin m) {x : Ω → EuclideanSpace ℝ (Fin n)} (hx : Measurable x) :
    MemLp (fun ω => addOnePointClass ν (fun x => v t x k) M.H₀ (x ω)) 2 P := by
  have h1 := stronglyMeasurable_addOnePointClass_base (ν := ν)
    (h.lipschitzWith_apply ht k).continuous (Lp.stronglyMeasurable M.H₀).measurable
  refine memLp_two_of_lintegral_enorm_sq_lt_top (h1.comp_measurable hx).aestronglyMeasurable
    ((lintegral_mono fun ω => enorm_addOnePointClass_sq_le (h.lipschitzWith_apply ht k)
      M.H₀ (x ω)).trans_lt ?_)
  have := lintegral_mark_lt_top M
  rw [lintegral_const, measure_univ, mul_one]
  finiteness

/-- The mean square of a difference of classes, by Tonelli's theorem. -/
theorem lintegral_jumpClass_sub_sq_le (h : M.IsFlow D T K u v)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hp : p ∈ Set.Icc 0 T) (hq : q ∈ Set.Icc 0 T)
    (k : Fin m) :
    ∫⁻ ω, ‖M.jumpClass v X Y k q ω - M.jumpClass v X Y k p ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ e, ∫⁻ ω, ‖M.shiftDiff v X Y (M.H₀ e) q ω - M.shiftDiff v X Y (M.H₀ e) p ω‖ₑ ^ 2
        ∂P ∂ν := by
  have hH : Measurable fun x : Ω × E => ((M.H₀ x.2 : EuclideanSpace ℝ (Fin n)), x.1) :=
    ((Lp.stronglyMeasurable M.H₀).measurable.comp measurable_snd).prodMk measurable_fst
  have hm : Measurable fun x : Ω × E => ‖M.shiftDiff v X Y (M.H₀ x.2) q x.1
      - M.shiftDiff v X Y (M.H₀ x.2) p x.1‖ₑ ^ 2 :=
    (((h.measurable_shiftDiff_prod hsol hq).comp hH).sub
      ((h.measurable_shiftDiff_prod hsol hp).comp hH)).enorm.pow_const 2
  rw [← lintegral_lintegral_swap (f := fun ω e => ‖M.shiftDiff v X Y (M.H₀ e) q ω
    - M.shiftDiff v X Y (M.H₀ e) p ω‖ₑ ^ 2) hm.aemeasurable]
  refine lintegral_mono fun ω => ?_
  rw [jumpClass, jumpClass, l2Class_sub (h.memLp_shiftDiff_mark hq k ω)
    (h.memLp_shiftDiff_mark hp k ω)]
  refine (enorm_l2Class_sq_le _).trans (lintegral_mono fun e => ?_)
  gcongr
  exact PiLp.enorm_apply_le (M.shiftDiff v X Y (M.H₀ e) q ω - M.shiftDiff v X Y (M.H₀ e) p ω) k

/-- The mean square error of replacing `S_q` by the vector `L` in the class. -/
theorem lintegral_jumpClass_sub_frozen_sq_le (h : M.IsFlow D T K u v)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hT : 0 ≤ T) (hq : q ∈ Set.Icc 0 T)
    (k : Fin m) :
    ∫⁻ ω, ‖M.jumpClass v X Y k q ω
        - addOnePointClass ν (fun x => v q x k) M.H₀ (M.frozenState T X Y p q ω)‖ₑ ^ 2 ∂P
      ≤ 4 * K ^ 2 * ∫⁻ e, min (∫⁻ ω, ‖cellVec (M.stateDrift T X Y) p q ω‖ₑ ^ 2 ∂P)
        (‖M.H₀ e‖ₑ ^ 2) ∂ν := by
  have hIB : Measurable fun ω => ‖cellVec (M.stateDrift T X Y) p q ω‖ₑ ^ 2 :=
    ((stronglyMeasurable_cellVec (fun i => (linearFSDEJ_stateS hsol hT i).b_prog) p q).mono
      ((enlJoint 𝒢₀ D h𝒢₀).le q)).enorm.pow_const 2
  have hH : Measurable fun e => ‖M.H₀ e‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable M.H₀).measurable.enorm.pow_const 2
  have hmin : Measurable fun x : Ω × E =>
      min (‖cellVec (M.stateDrift T X Y) p q x.1‖ₑ ^ 2) (‖M.H₀ x.2‖ₑ ^ 2) :=
    (hIB.comp measurable_fst).min (hH.comp measurable_snd)
  calc _ ≤ ∫⁻ ω, 4 * K ^ 2 * ∫⁻ e, min (‖cellVec (M.stateDrift T X Y) p q ω‖ₑ ^ 2)
          (‖M.H₀ e‖ₑ ^ 2) ∂ν ∂P := by
        refine lintegral_mono fun ω => ?_
        dsimp only
        rw [jumpClass, addOnePointClass, l2Class_sub (h.memLp_shiftDiff_mark hq k ω)
          (memLp_addOnePoint_mark (h.lipschitzWith_apply hq k) (Lp.memLp M.H₀) _),
          ← lintegral_const_mul' _ _ (by finiteness)]
        refine (enorm_l2Class_sq_le _).trans (lintegral_mono fun e => ?_)
        refine (pow_le_pow_left' (h.enorm_shiftDiff_sub_frozen_le hq (M.H₀ e) k ω) 2).trans ?_
        rw [mul_pow, mul_pow]
        rw [show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
        exact mul_le_mul_right (le_min (pow_le_pow_left' (min_le_left _ _) 2)
          (pow_le_pow_left' (min_le_right _ _) 2)) _
    _ = 4 * K ^ 2 * ∫⁻ e, ∫⁻ ω, min (‖cellVec (M.stateDrift T X Y) p q ω‖ₑ ^ 2)
          (‖M.H₀ e‖ₑ ^ 2) ∂P ∂ν := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_lintegral_swap hmin.aemeasurable]
    _ ≤ _ := by
        gcongr with e
        refine le_min (lintegral_mono fun _ => min_le_left _ _) ?_
        exact (lintegral_mono fun _ => min_le_right _ _).trans_eq (by simp)

/-- **The jump integrand on one cell** against the class at `S_p`. -/
theorem jump_cell_le (h : M.IsFlow D T K u v) (hd : 0 < d)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ T)
    (k : Fin m) :
    ENNReal.ofReal (q - p) * ∫⁻ ω, ‖M.jumpClass v X Y k p ω
        - cellAvg (enlJoint 𝒢₀ D h𝒢₀) P (fun ω s => l2Class ν (U k s ω)) p q ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (q - p) * (4 * ∫⁻ e, ∫⁻ ω, ‖M.shiftDiff v X Y (M.H₀ e) q ω
            - M.shiftDiff v X Y (M.H₀ e) p ω‖ₑ ^ 2 ∂P ∂ν
          + 16 * K ^ 2 * ∫⁻ e, min (∫⁻ ω, ‖cellVec (M.stateDrift T X Y) p q ω‖ₑ ^ 2 ∂P)
            (‖M.H₀ e‖ₑ ^ 2) ∂ν)
        + 2 * M.cellErr P T K X Y Z U p q := by
  have hT : 0 ≤ T := hp.trans (hpq.le.trans hq)
  have hpT : p ∈ Set.Icc 0 T := ⟨hp, hpq.le.trans hq⟩
  have hqT : q ∈ Set.Icc 0 T := ⟨hp.trans hpq.le, hq⟩
  have hδ : 0 < q - p := sub_pos.2 hpq
  set ℱ := enlJoint 𝒢₀ D h𝒢₀
  set A := M.jumpClass v X Y k
  set CL : Ω → Lp ℝ 2 ν := fun ω =>
    addOnePointClass ν (fun x => v q x k) M.H₀ (M.frozenState T X Y p q ω)
  set IU : Ω → Lp ℝ 2 ν := fun ω => ∫ s in Set.Icc p q, l2Class ν (U k s ω)
  have key := h.lintegral_condExp_jump_cell_le hd hsol hp hpq hq k
  have hAm : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable (A t) := fun t ht =>
    (h.stronglyMeasurable_jumpClass hsol ht k).mono (ℱ.le t)
  have hA2 : ∀ t ∈ Set.Icc 0 T, MemLp (A t) 2 P := fun t ht =>
    h.memLp_addOnePointClass ht k ((stronglyMeasurable_stateS hsol t).mono (ℱ.le t)).measurable
  have hC2 : MemLp CL 2 P := h.memLp_addOnePointClass hqT k
    ((stronglyMeasurable_frozenState hsol hT p q).mono (ℱ.le q)).measurable
  have hm0 : Measurable fun ω => ‖A q ω - A p ω‖ₑ ^ 2 :=
    ((hAm q hqT).sub (hAm p hpT)).enorm.pow_const 2
  set I₁ := ∫⁻ e, ∫⁻ ω, ‖M.shiftDiff v X Y (M.H₀ e) q ω
            - M.shiftDiff v X Y (M.H₀ e) p ω‖ₑ ^ 2 ∂P ∂ν
  set I₂ := ∫⁻ e, min (∫⁻ ω, ‖cellVec (M.stateDrift T X Y) p q ω‖ₑ ^ 2 ∂P)
            (‖M.H₀ e‖ₑ ^ 2) ∂ν
  have h1 : ∫⁻ ω, ‖A p ω - (P[CL | ℱ p]) ω‖ₑ ^ 2 ∂P
      ≤ 2 * I₁
          + 8 * K ^ 2 * I₂ := by
    refine (lintegral_sub_condExp_sq_le (ℱ.le p) (h.stronglyMeasurable_jumpClass hsol hpT k)
      (hA2 p hpT) hC2).trans ?_
    calc _ ≤ ∫⁻ ω, (2 * ‖A q ω - A p ω‖ₑ ^ 2 + 2 * ‖A q ω - CL ω‖ₑ ^ 2) ∂P := by
          refine lintegral_mono fun ω => ?_
          have e : A p ω - CL ω = (A q ω - CL ω) - (A q ω - A p ω) := by abel
          dsimp only
          rw [e, add_comm]
          exact enorm_sub_sq_le _ _
      _ = 2 * ∫⁻ ω, ‖A q ω - A p ω‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖A q ω - CL ω‖ₑ ^ 2 ∂P := by
          rw [lintegral_add_left (hm0.const_mul 2),
            lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ 2 * I₁ + 2 * (4 * K ^ 2 * I₂) := add_le_add
          (mul_le_mul_right (h.lintegral_jumpClass_sub_sq_le hsol hpT hqT k) 2)
          (mul_le_mul_right (h.lintegral_jumpClass_sub_frozen_sq_le hsol hT hqT k) 2)
      _ = _ := by ring
  have hpt : ∀ᵐ ω ∂P, ‖A p ω - cellAvg ℱ P (fun ω s => l2Class ν (U k s ω)) p q ω‖ₑ ^ 2
      ≤ 2 * ‖A p ω - (P[CL | ℱ p]) ω‖ₑ ^ 2
        + 2 * (ENNReal.ofReal ((q - p) ^ 2)⁻¹
          * ‖(P[IU | ℱ p]) ω - (P[fun ω => (q - p) • CL ω | ℱ p]) ω‖ₑ ^ 2) := by
    filter_upwards [condExp_smul (μ := P) (q - p) CL (ℱ p)] with ω hω
    have hsm : ∀ x : Lp ℝ 2 ν, ‖(q - p)⁻¹ • x‖ₑ ^ 2
        = ENNReal.ofReal ((q - p) ^ 2)⁻¹ * ‖x‖ₑ ^ 2 := by
      intro x
      rw [enorm_smul, mul_pow, Real.enorm_of_nonneg (inv_pos.2 hδ).le,
        ← ENNReal.ofReal_pow (inv_pos.2 hδ).le, inv_pow]
    have hω' : (P[fun ω => (q - p) • CL ω | ℱ p]) ω = (q - p) • (P[CL | ℱ p]) ω := hω
    have e : A p ω - cellAvg ℱ P (fun ω s => l2Class ν (U k s ω)) p q ω
        = (A p ω - (P[CL | ℱ p]) ω)
          - (q - p)⁻¹ • ((P[IU | ℱ p]) ω - (P[fun ω => (q - p) • CL ω | ℱ p]) ω) := by
      rw [hω', smul_sub, inv_smul_smul₀ hδ.ne']
      change A p ω - (q - p)⁻¹ • (P[IU | ℱ p]) ω = _
      abel
    rw [e, ← hsm]
    exact enorm_sub_sq_le _ _
  have hm1 : Measurable fun ω => ‖A p ω - (P[CL | ℱ p]) ω‖ₑ ^ 2 :=
    ((hAm p hpT).sub (stronglyMeasurable_condExp.mono (ℱ.le p))).enorm.pow_const 2
  have e2 : ENNReal.ofReal (q - p)
      * (ENNReal.ofReal ((q - p) ^ 2)⁻¹ * ENNReal.ofReal (q - p)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_one]
    congr 1
    field_simp
  calc _ ≤ ENNReal.ofReal (q - p) * (2 * ∫⁻ ω, ‖A p ω - (P[CL | ℱ p]) ω‖ₑ ^ 2 ∂P
          + 2 * (ENNReal.ofReal ((q - p) ^ 2)⁻¹ * ∫⁻ ω, ‖(P[IU | ℱ p]) ω
            - (P[fun ω => (q - p) • CL ω | ℱ p]) ω‖ₑ ^ 2 ∂P)) := by
        gcongr
        refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
        rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (q - p) * (2 * (2 * I₁ + 8 * K ^ 2 * I₂)
          + 2 * (ENNReal.ofReal ((q - p) ^ 2)⁻¹
            * (ENNReal.ofReal (q - p) * M.cellErr P T K X Y Z U p q))) := by
        gcongr
    _ = ENNReal.ofReal (q - p) * (4 * I₁
          + 16 * K ^ 2 * I₂)
        + 2 * (ENNReal.ofReal (q - p)
          * (ENNReal.ofReal ((q - p) ^ 2)⁻¹ * ENNReal.ofReal (q - p)))
          * M.cellErr P T K X Y Z U p q := by ring
    _ = _ := by rw [e2, mul_one]

/-- **The cell defect of a coordinate of the jump integrand is of first order in the step, and so
is its energy on each cell.** -/
theorem exists_cellDefect_jump_le (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (hflow : M.IsFlow D T K u v) (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (k : Fin m) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℕ,
      cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (fun ω s => l2Class ν (U k s ω))
        ≤ C * ENNReal.ofReal (T / N)
      ∧ ∀ i < N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ‖l2Class ν (U k s ω)‖ₑ ^ 2 ∂volume ∂P ≤ C * ENNReal.ofReal (T / N) := by
  obtain ⟨A₀, -, hA⟩ := Admissible.exists_stabConst_le M T L α β₁ β₂
  set ℱ := enlJoint 𝒢₀ D h𝒢₀
  set Cs := M.shiftConst L A₀ K
  have hCs : 0 ≤ Cs := h.shiftConst_nonneg A₀ K
  have hHm : Measurable fun e => M.H₀ e := (Lp.stronglyMeasurable M.H₀).measurable
  have hH2 : Measurable fun e => ‖M.H₀ e‖ₑ ^ 2 := hHm.enorm.pow_const 2
  have hHi : ∫⁻ e, ‖M.H₀ e‖ₑ ^ 2 ∂ν ≠ ⊤ := (lintegral_mark_lt_top M).ne
  set C₀ : ℝ≥0∞ := (ENNReal.ofReal (K ^ 2 + 2 * Cs * T) + K ^ 2) * ∫⁻ e, ‖M.H₀ e‖ₑ ^ 2 ∂ν
  have hC₀ : C₀ ≠ ⊤ := by simp only [C₀]; finiteness
  have hmem : ∀ N i : ℕ, i ≤ N → gridPt T N i ∈ Set.Icc 0 T := fun N i hi =>
    ⟨gridPt_nonneg hT.le N i, gridPt_le hT.le hi⟩
  set GB : ℝ≥0∞ := ∑ i, ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖M.stateDrift T X Y i ω s‖ₑ ^ 2 ∂volume ∂P
  have hGB : GB ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => (linearFSDEJ_stateS hsol hT.le i).b_sq
  set G := M.driftEnergy P T K X Y Z U
  have hG : G ≠ ⊤ := driftEnergy_ne_top hsol hT.le K
  have hU := hsol.linearBSDEJ k
  have hUm : StronglyMeasurable (Function.uncurry fun ω s => l2Class ν (U k s ω)) :=
    stronglyMeasurable_l2Class (w := fun x : Ω × ℝ => U k x.2 x.1)
      (hU.U_meas.comp MeasurableEquiv.prodAssoc.measurable)
  have hUp := progressivelyMeasurable_l2Class (ν := ν) hU.U_prog
  have hUq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖l2Class ν (U k s ω)‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
    (lintegral_mono fun _ => lintegral_mono fun _ => enorm_l2Class_sq_le _).trans_lt hU.U_sq.lt_top
  set A : ℕ → ℕ → Ω → Lp ℝ 2 ν := fun N i => M.jumpClass v X Y k (gridPt T N i)
  set ψ : ℕ → ℕ → ℝ≥0∞ := fun N i => ∫⁻ e, M.shiftEnergy P v X Y Cs (M.H₀ e) (gridPt T N i) ∂ν
  have hAm : ∀ N, N ≠ 0 → ∀ i ≤ N, StronglyMeasurable[ℱ (gridPt T N i)] (A N i) :=
    fun N _ i hi => hflow.stronglyMeasurable_jumpClass hsol (hmem N i hi) k
  have hA2 : ∀ N, N ≠ 0 → ∀ i ≤ N, MemLp (A N i) 2 P := fun N _ i hi =>
    hflow.memLp_addOnePointClass (hmem N i hi) k
      ((stronglyMeasurable_stateS hsol _).mono (ℱ.le _)).measurable
  have hψC : ∀ N i : ℕ, i ≤ N → ψ N i
      ≤ ENNReal.ofReal (K ^ 2 + 2 * Cs * T) * ∫⁻ e, ‖M.H₀ e‖ₑ ^ 2 ∂ν := fun N i hi => by
    rw [← lintegral_const_mul _ hH2]
    exact lintegral_mono fun e => hflow.shiftEnergy_le (hmem N i hi) hCs (M.H₀ e)
  have hAC : ∀ N, N ≠ 0 → ∀ i ≤ N, ∫⁻ ω, ‖A N i ω‖ₑ ^ 2 ∂P ≤ C₀ := by
    intro N _ i hi
    refine (lintegral_mono fun ω => enorm_addOnePointClass_sq_le
      (hflow.lipschitzWith_apply (hmem N i hi) k) M.H₀ _).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact mul_le_mul_left le_add_self _
  have hψ : ∀ N, N ≠ 0 → ∀ i j, i ≤ j → j ≤ N → ∫⁻ e, ∫⁻ ω,
      ‖M.shiftDiff v X Y (M.H₀ e) (gridPt T N j) ω
        - M.shiftDiff v X Y (M.H₀ e) (gridPt T N i) ω‖ₑ ^ 2 ∂P ∂ν + ψ N i ≤ ψ N j := by
    intro N _ i j hij hj
    simp only [ψ]
    have hm : Measurable fun e => M.shiftEnergy P v X Y Cs (M.H₀ e) (gridPt T N i) :=
      (hflow.measurable_shiftEnergy hsol (hmem N i (hij.trans hj)) Cs).comp hHm
    rw [← lintegral_add_right _ hm]
    exact lintegral_mono fun e => lintegral_shiftDiff_sub_add_le h hflow hsol hA
      (gridPt_nonneg hT.le N i) (gridPt_mono hT.le N hij) (gridPt_le hT.le hj) (M.H₀ e)
  have hsum : ∀ N, N ≠ 0 → ∑ j ∈ Finset.range N, ∫⁻ e, ∫⁻ ω,
      ‖M.shiftDiff v X Y (M.H₀ e) (gridPt T N (j + 1)) ω
        - M.shiftDiff v X Y (M.H₀ e) (gridPt T N j) ω‖ₑ ^ 2 ∂P ∂ν ≤ C₀ := by
    intro N hN
    have key : ∀ l ≤ N, ∑ j ∈ Finset.range l, ∫⁻ e, ∫⁻ ω,
        ‖M.shiftDiff v X Y (M.H₀ e) (gridPt T N (j + 1)) ω
          - M.shiftDiff v X Y (M.H₀ e) (gridPt T N j) ω‖ₑ ^ 2 ∂P ∂ν ≤ ψ N l := by
      intro l
      induction l with
      | zero => simp
      | succ l ih =>
        intro hl
        rw [Finset.sum_range_succ, add_comm]
        exact (add_le_add_right (ih (Nat.le_of_succ_le hl)) _).trans
          (hψ N hN l (l + 1) l.le_succ hl)
    exact (key N le_rfl).trans ((hψC N N le_rfl).trans (mul_le_mul_left le_self_add _))
  have hAlim : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, ENNReal.ofReal (T / N)
      * ∫⁻ ω, ‖A N i ω - cellAvg ℱ P (fun ω s => l2Class ν (U k s ω)) (gridPt T N i)
        (gridPt T N (i + 1)) ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_sum_min (ν := ν) hT.le hGB hH2 hHi
      (x := fun N j => ∫⁻ ω, ‖cellVec (M.stateDrift T X Y) (gridPt T N j) (gridPt T N (j + 1))
        ω‖ₑ ^ 2 ∂P) fun N hN => sum_lintegral_cellVec_sq_le (P := P)
          (fun i => (linearFSDEJ_stateS hsol hT.le i).b_meas) hT.le hN
    have h0 : Tendsto (fun N : ℕ => ENNReal.ofReal (T / N)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat T)
    have h2 := (ENNReal.Tendsto.mul_const (b := 4 * C₀ + 2 * G) h0 (Or.inr (by finiteness))).add
      (ENNReal.Tendsto.const_mul (a := 16 * K ^ 2) h1 (Or.inr (by finiteness)))
    rw [zero_mul, mul_zero, add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hcell : ∀ i ∈ Finset.range N, _ := fun i hi =>
      hflow.jump_cell_le h.d_pos hsol (gridPt_nonneg hT.le N i)
        (by rw [← sub_pos, gridPt_succ_sub]; positivity)
        (gridPt_le hT.le (Finset.mem_range.1 hi)) k
    simp only [gridPt_succ_sub] at hcell
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    refine (add_le_add (mul_le_mul_right (add_le_add_left (mul_le_mul_right (hsum N hN) _) _) _)
      (mul_le_mul_right (sum_cellErr_le hsol hT.le hN K) _)).trans (le_of_eq ?_)
    ring
  refine ⟨2 * C₀, by finiteness, fun N => ⟨?_, fun i hi => ?_⟩⟩ <;> rw [mul_assoc]
  · refine cellDefect_le_of_tendsto (ℱ := ℱ) hT hUm hUp hUq hC₀ (ψ := ψ) hAm hA2 ?_
      (fun N _ => (hψC N N le_rfl).trans (mul_le_mul_left le_self_add _)) hAlim N
    intro N hN i j hij hj
    refine le_trans (add_le_add_left ?_ _) (hψ N hN i j hij hj)
    exact hflow.lintegral_jumpClass_sub_sq_le hsol (hmem N i (hij.trans hj)) (hmem N j hj) k
  · exact lintegral_cell_le_of_tendsto (ℱ := ℱ) hT hUm hUp hUq hAm hA2 hAC hAlim hi

end IsFlow

end MatchingData

end APosteriori
