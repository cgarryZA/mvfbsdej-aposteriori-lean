/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CellPythagoras
import APosteriori.Matching.FineCell
import APosteriori.RegIntegrand

/-!
# The energy of the shifted differences

For `V^a_t = v_t(S_t + a) - v_t(S_t)` let `ψ_a(t) = 𝔼|V^a_t|² + 2C|a|² t`. The function `ψ_a` is
nondecreasing on `[0, T]`, its increments dominate the mean square increments of `V^a`, and it is at
most a multiple of `|a|²`.

## Main definitions

* `MatchingData.shiftEnergy` — the function `ψ_a`.

## Main statements

* `MatchingData.IsFlow.lintegral_shiftDiff_sub_add_le` — the domination of the increments.
* `MatchingData.IsFlow.shiftEnergy_le` — the bound of `ψ_a`.
* `MatchingData.IsFlow.sum_cellErr_le` — the errors of the cells of a uniform grid add up to a
  multiple of its step.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.BrownianPoisson
open MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.Existence

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {T L α β₁ β₂ : ℝ}
  {M : MatchingData ν n m d}

omit [IsProbabilityMeasure P] in
/-- **The second moments of the vectors of time integrals over the cells of a uniform grid** add up
to at most the step times the energy. -/
theorem sum_lintegral_cellVec_sq_le {k : ℕ} {β : Fin k → Ω → ℝ → ℝ}
    (hβ : ∀ i, Measurable (Function.uncurry (β i))) (hT : 0 ≤ T) {N : ℕ} (hN : N ≠ 0) :
    ∑ j ∈ Finset.range N, ∫⁻ ω, ‖cellVec β (gridPt T N j) (gridPt T N (j + 1)) ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (T / N)
        * ∑ i, ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖β i ω s‖ₑ ^ 2 ∂volume ∂P := by
  calc _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (T / N) * ∑ i, ∫⁻ ω,
          ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)), ‖β i ω s‖ₑ ^ 2 ∂volume ∂P := by
        refine Finset.sum_le_sum fun j _ => ?_
        have := lintegral_cellVec_sq_le (P := P) hβ (gridPt T N j) (gridPt T N (j + 1))
        rwa [gridPt_succ_sub] at this
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        exact sum_lintegral_cells (G := fun ω s => ‖β i ω s‖ₑ ^ 2)
          ((hβ i).enorm.pow_const 2) hT hN

namespace MatchingData

/-- The energy of the drift of the state `S` and of the driver on `[0, T]`. -/
noncomputable def driftEnergy (M : MatchingData ν n m d) (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ) (K : ℝ≥0) (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
    (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ) : ℝ≥0∞ :=
  2 * K ^ 2 * ∑ i, ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖M.stateDrift T X Y i ω s‖ₑ ^ 2 ∂volume ∂P
    + 2 * ∑ k, ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖driverProc P T M.coeffs X Y Z U k ω s‖ₑ ^ 2
      ∂volume ∂P

/-- The function `t ↦ 𝔼|V^a_t|² + 2C|a|² t`. -/
noncomputable def shiftEnergy (M : MatchingData ν n m d) (P : Measure Ω)
    (v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (X : Fin n → ℝ → Ω → ℝ)
    (Y : Fin m → ℝ → Ω → ℝ) (C : ℝ) (a : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ‖M.shiftDiff v X Y a t ω‖ₑ ^ 2 ∂P + ENNReal.ofReal (2 * (C * ‖a‖ ^ 2) * t)

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem Admissible.exists_stabConst_le (M : MatchingData ν n m d) (T L α β₁ β₂ : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ s ∈ Set.Icc 0 T, Admissible.stabConst M s L α β₁ β₂ ≤ A :=
  exists_aprioriConst_le T _ _ _ _ _ _ _ _

namespace IsFlow

variable {K : ℝ≥0} {u v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {ξ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ} {r t A : ℝ}

theorem driftEnergy_ne_top (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hT : 0 ≤ T)
    (K : ℝ≥0) : M.driftEnergy P T K X Y Z U ≠ ⊤ := by
  have h1 : ∑ i, ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖M.stateDrift T X Y i ω s‖ₑ ^ 2 ∂volume ∂P ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (linearFSDEJ_stateS hsol hT i).b_sq
  have h2 : ∑ k, ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖driverProc P T M.coeffs X Y Z U k ω s‖ₑ ^ 2
      ∂volume ∂P ≠ ⊤ := ENNReal.sum_ne_top.2 fun k _ => (hsol.linearBSDEJ k).φ_sq
  unfold driftEnergy
  finiteness

/-- **The errors of the cells of a uniform grid** add up to at most the step times the energy of
the drifts. -/
theorem sum_cellErr_le (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hT : 0 ≤ T) {N : ℕ}
    (hN : N ≠ 0) (K : ℝ≥0) :
    ∑ j ∈ Finset.range N, M.cellErr P T K X Y Z U (gridPt T N j) (gridPt T N (j + 1))
      ≤ ENNReal.ofReal (T / N) * M.driftEnergy P T K X Y Z U := by
  have h1 := sum_lintegral_cellVec_sq_le (P := P)
    (fun i => (linearFSDEJ_stateS hsol hT i).b_meas) hT hN
  have h2 := sum_lintegral_cellVec_sq_le (P := P) (fun k => (hsol.linearBSDEJ k).φ_meas) hT hN
  simp only [cellErr]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)).trans (le_of_eq ?_)
  unfold driftEnergy
  ring

theorem measurable_shiftDiff_prod (h : M.IsFlow D T K u v)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (ht : t ∈ Set.Icc 0 T) :
    Measurable fun x : EuclideanSpace ℝ (Fin n) × Ω => M.shiftDiff v X Y x.1 t x.2 := by
  have hS := ((stronglyMeasurable_stateS hsol t).mono ((enlJoint 𝒢₀ D h𝒢₀).le t)).measurable
  have hv := (h.lip_v t ht).continuous.measurable
  exact (hv.comp ((hS.comp measurable_snd).add measurable_fst)).sub
    (hv.comp (hS.comp measurable_snd))

theorem measurable_shiftEnergy (h : M.IsFlow D T K u v)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (ht : t ∈ Set.Icc 0 T) (C : ℝ) :
    Measurable fun a => M.shiftEnergy P v X Y C a t := by
  refine (((h.measurable_shiftDiff_prod hsol ht).enorm.pow_const 2).lintegral_prod_right').add ?_
  fun_prop

/-- **The increments of `V^a` are dominated by those of its energy.** -/
theorem lintegral_shiftDiff_sub_add_le (h : M.Admissible T L α β₁ β₂)
    (hflow : M.IsFlow D T K u v) (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ)
    (hA : ∀ s ∈ Set.Icc 0 T, Admissible.stabConst M s L α β₁ β₂ ≤ A) (ht : 0 ≤ t) (htr : t ≤ r)
    (hrT : r ≤ T) (a : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ ω, ‖M.shiftDiff v X Y a r ω - M.shiftDiff v X Y a t ω‖ₑ ^ 2 ∂P
        + M.shiftEnergy P v X Y (M.shiftConst L A K) a t
      ≤ M.shiftEnergy P v X Y (M.shiftConst L A K) a r := by
  have key := integral_shiftDiff_sub_sq_le h hflow hsol hA ht htr hrT a
  have hC := h.shiftConst_nonneg A K
  have hV : ∀ s ∈ Set.Icc 0 T, MemLp (M.shiftDiff v X Y a s) 2 P := fun s hs =>
    MemLp.of_bound ((hflow.stronglyMeasurable_shiftDiff hsol hs a).mono
      ((enlJoint 𝒢₀ D h𝒢₀).le s)).aestronglyMeasurable _
      (Eventually.of_forall (hflow.norm_shiftDiff_le hs a))
  have hVr := hV r ⟨ht.trans htr, hrT⟩
  have hVt := hV t ⟨ht, htr.trans hrT⟩
  have hr0 := ht.trans htr
  have i1 : 0 ≤ ∫ ω, ‖M.shiftDiff v X Y a r ω - M.shiftDiff v X Y a t ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ => by positivity
  have i2 : 0 ≤ ∫ ω, ‖M.shiftDiff v X Y a t ω‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
  have i3 : 0 ≤ ∫ ω, ‖M.shiftDiff v X Y a r ω‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
  unfold shiftEnergy
  rw [lintegral_enorm_sq_eq_ofReal (f := fun ω => M.shiftDiff v X Y a r ω - M.shiftDiff v X Y a t ω)
      (hVr.sub hVt), lintegral_enorm_sq_eq_ofReal hVt, lintegral_enorm_sq_eq_ofReal hVr,
    ← ENNReal.ofReal_add i2 (by positivity), ← ENNReal.ofReal_add i1 (by positivity),
    ← ENNReal.ofReal_add i3 (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The energy of `V^a`** is at most `(K² + 2CT) |a|²`. -/
theorem shiftEnergy_le (h : M.IsFlow D T K u v) (ht : t ∈ Set.Icc 0 T) {C : ℝ} (hC : 0 ≤ C)
    (a : EuclideanSpace ℝ (Fin n)) :
    M.shiftEnergy P v X Y C a t ≤ ENNReal.ofReal (K ^ 2 + 2 * C * T) * ‖a‖ₑ ^ 2 := by
  have h1 : ∫⁻ ω, ‖M.shiftDiff v X Y a t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((K * ‖a‖) ^ 2) := by
    refine (lintegral_mono fun ω => ?_).trans_eq
      (by simp : ∫⁻ _, ENNReal.ofReal ((K * ‖a‖) ^ 2) ∂P = _)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h.norm_shiftDiff_le ht a ω) 2)
  have hT : 0 ≤ T := ht.1.trans ht.2
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine (add_le_add_left h1 _).trans ?_
  have := ht.1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : C * ‖a‖ ^ 2 * t ≤ C * ‖a‖ ^ 2 * T := by gcongr; exact ht.2
  nlinarith

/-- **The mean square increments of `V^a` over a uniform grid** add up to at most its energy. -/
theorem sum_lintegral_shiftDiff_sub_le (h : M.Admissible T L α β₁ β₂) (hT : 0 ≤ T)
    (hflow : M.IsFlow D T K u v) (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ)
    (hA : ∀ s ∈ Set.Icc 0 T, Admissible.stabConst M s L α β₁ β₂ ≤ A)
    (a : EuclideanSpace ℝ (Fin n)) {N : ℕ} (hN : N ≠ 0) :
    ∑ j ∈ Finset.range N, ∫⁻ ω, ‖M.shiftDiff v X Y a (gridPt T N (j + 1)) ω
        - M.shiftDiff v X Y a (gridPt T N j) ω‖ₑ ^ 2 ∂P
      ≤ M.shiftEnergy P v X Y (M.shiftConst L A K) a T := by
  have key : ∀ k ≤ N, ∑ j ∈ Finset.range k, ∫⁻ ω, ‖M.shiftDiff v X Y a (gridPt T N (j + 1)) ω
        - M.shiftDiff v X Y a (gridPt T N j) ω‖ₑ ^ 2 ∂P
      ≤ M.shiftEnergy P v X Y (M.shiftConst L A K) a (gridPt T N k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, add_comm]
      exact (add_le_add_right (ih (Nat.le_of_succ_le hk)) _).trans
        (lintegral_shiftDiff_sub_add_le h hflow hsol hA (gridPt_nonneg hT N k)
          (gridPt_mono hT N k.le_succ) (gridPt_le hT hk) a)
  simpa [gridPt_self T hN] using key N le_rfl

/-- The difference of `v_q` at the frozen state along `a` against `V^a_q`. -/
theorem enorm_shiftDiff_sub_frozen_le (h : M.IsFlow D T K u v) {p q : ℝ} (hq : q ∈ Set.Icc 0 T)
    (a : EuclideanSpace ℝ (Fin n)) (k : Fin m) (ω : Ω) :
    ‖M.shiftDiff v X Y a q ω k - (v q (M.frozenState T X Y p q ω + a) k
        - v q (M.frozenState T X Y p q ω) k)‖ₑ
      ≤ 2 * K * min ‖cellVec (M.stateDrift T X Y) p q ω‖ₑ ‖a‖ₑ := by
  set S := stateVec (M.stateS X Y) q ω
  set IB := cellVec (M.stateDrift T X Y) p q ω
  have hb : ∀ x y, ‖v q x k - v q y k‖ₑ ≤ K * ‖x - y‖ₑ := fun x y => by
    have := (h.lipschitzWith_apply hq k).edist_le_mul x y
    simpa [edist_eq_enorm_sub] using this
  have hmin : ∀ {x : ℝ≥0∞}, x ≤ K * ‖IB‖ₑ + K * ‖IB‖ₑ → x ≤ K * ‖a‖ₑ + K * ‖a‖ₑ →
      x ≤ 2 * K * min ‖IB‖ₑ ‖a‖ₑ := fun h1 h2 => by
    rcases min_cases ‖IB‖ₑ ‖a‖ₑ with h | h <;> rw [h.1, mul_assoc, two_mul]
    exacts [h1, h2]
  refine hmin ?_ ?_
  · have e : M.shiftDiff v X Y a q ω k - (v q (S - IB + a) k - v q (S - IB) k)
        = (v q (S + a) k - v q (S - IB + a) k) + (v q (S - IB) k - v q S k) := by
      simp only [shiftDiff, PiLp.sub_apply, S]
      ring
    change ‖M.shiftDiff v X Y a q ω k - (v q (S - IB + a) k - v q (S - IB) k)‖ₑ ≤ _
    rw [e]
    refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa using hb (S + a) (S - IB + a)
    · simpa using hb (S - IB) S
  · refine (enorm_sub_le).trans (add_le_add ?_ ?_)
    · simpa [shiftDiff, S] using hb (S + a) S
    · simpa using hb (M.frozenState T X Y p q ω + a) (M.frozenState T X Y p q ω)

end IsFlow

end MatchingData

end APosteriori
