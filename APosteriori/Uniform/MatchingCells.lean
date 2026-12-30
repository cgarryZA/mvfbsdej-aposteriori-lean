/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Matching.JumpRate

/-!
# The cell defects of the integrands with explicit constants

Along a solution of the system of admissible matching data the cell defects of the coordinates of
`Z` and of `U` on the uniform grid of step `τ`, and their energies on each cell, are at most `C τ`
with `C` an explicit function of the Lipschitz constant `K` of the decoupling flow, of a bound `A`
of the stability constants, of `T, L, κ, G`, the dimensions and the constant parts `σ₀` and `H₀` of
the noise coefficients. The solution does not enter.

## Main statements

* `MatchingData.IsFlow.cellDefect_brownian_le` — the Brownian integrand.
* `MatchingData.IsFlow.cellDefect_jump_le` — the jump integrand.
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

namespace MatchingData

namespace IsFlow

variable {K : ℝ≥0} {u v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {ξ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **The cell defect of a coordinate of the Brownian integrand is of first order in the step, and
so is its energy on each cell**, with an explicit constant. -/
theorem cellDefect_brownian_le (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (hflow : M.IsFlow D T K u v) (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) {A : ℝ}
    (hA : ∀ s ∈ Set.Icc 0 T, Admissible.stabConst M s L α β₁ β₂ ≤ A) (k : Fin m) (j : Fin d)
    (N : ℕ) :
      cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (fun ω s => Z k s ω j)
        ≤ 2 * (ENNReal.ofReal (K ^ 2 + 2 * M.shiftConst L A K * T) * ‖M.noiseCol j‖ₑ ^ 2)
          * ENNReal.ofReal (T / N)
      ∧ ∀ i < N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖Z k s ω j‖ₑ ^ 2
        ∂volume ∂P ≤ 2 * (ENNReal.ofReal (K ^ 2 + 2 * M.shiftConst L A K * T)
          * ‖M.noiseCol j‖ₑ ^ 2) * ENNReal.ofReal (T / N) := by
  set ℱ := enlJoint 𝒢₀ D h𝒢₀
  set σ := M.noiseCol j
  set Cs := M.shiftConst L A K
  have hCs : 0 ≤ Cs := h.shiftConst_nonneg A K
  set C₀ : ℝ≥0∞ := ENNReal.ofReal (K ^ 2 + 2 * Cs * T) * ‖σ‖ₑ ^ 2
  have hC₀ : C₀ ≠ ⊤ := by simp only [C₀]; finiteness
  let η : ℕ → ℝ := fun N => √(T / N * √(T / N))
  have hδ : ∀ N : ℕ, N ≠ 0 → 0 < T / N := fun N hN => by positivity
  have hη0 : ∀ N : ℕ, N ≠ 0 → 0 < η N := fun N hN => by
    have := hδ N hN
    simp only [η]
    positivity
  have hη2 : ∀ N : ℕ, η N ^ 2 = T / N * √(T / N) := fun N => Real.sq_sqrt (by positivity)
  have hsm : ∀ (c : ℝ), 0 < c → ∀ x : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (c ^ 2)⁻¹ * ‖c • x‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
    intro c hc x
    rw [enorm_smul, mul_pow, Real.enorm_of_nonneg hc.le, ← ENNReal.ofReal_pow hc.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one,
      one_mul]
  have hmem : ∀ N i : ℕ, i ≤ N → gridPt T N i ∈ Set.Icc 0 T := fun N i hi =>
    ⟨gridPt_nonneg hT.le N i, gridPt_le hT.le hi⟩
  set GB : ℝ≥0∞ := ∑ i, ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖M.stateDrift T X Y i ω s‖ₑ ^ 2 ∂volume ∂P
  have hGB : GB ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => (linearFSDEJ_stateS hsol hT.le i).b_sq
  set G := M.driftEnergy P T K X Y Z U
  have hG : G ≠ ⊤ := driftEnergy_ne_top hsol hT.le K
  set Sg : ℝ := K ^ 2 * ∑ j, ‖M.noiseCol j‖ ^ 2
  have hSg : 0 ≤ Sg := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hZ := hsol.linearBSDEJ k
  set A : ℕ → ℕ → Ω → ℝ := fun N i ω =>
    (η N)⁻¹ • M.shiftDiff v X Y (η N • σ) (gridPt T N i) ω k
  have hAm : ∀ N, N ≠ 0 → ∀ i ≤ N, StronglyMeasurable[ℱ (gridPt T N i)] (A N i) := by
    intro N _ i hi
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable
      (hflow.stronglyMeasurable_shiftDiff hsol (hmem N i hi) (η N • σ))
    exact h1.const_smul (η N)⁻¹
  have hA2 : ∀ N, N ≠ 0 → ∀ i ≤ N, MemLp (A N i) 2 P := by
    intro N _ i hi
    have h1 := (hflow.memLp_shiftDiff hsol (hmem N i hi) (η N • σ) 2).eval_piLp k
    exact h1.const_smul (η N)⁻¹
  have hAs : ∀ N, N ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin m),
      ‖(η N)⁻¹ • w k‖ₑ ^ 2 ≤ ENNReal.ofReal (η N ^ 2)⁻¹ * ‖w‖ₑ ^ 2 := by
    intro N hN w
    rw [enorm_smul, mul_pow, Real.enorm_of_nonneg (inv_pos.2 (hη0 N hN)).le,
      ← ENNReal.ofReal_pow (inv_pos.2 (hη0 N hN)).le, inv_pow]
    gcongr
    exact PiLp.enorm_apply_le w k
  have hψC : ∀ N, N ≠ 0 → ∀ i ≤ N, ENNReal.ofReal (η N ^ 2)⁻¹
      * M.shiftEnergy P v X Y Cs (η N • σ) (gridPt T N i) ≤ C₀ := by
    intro N hN i hi
    refine (mul_le_mul_right (hflow.shiftEnergy_le (hmem N i hi) hCs (η N • σ)) _).trans ?_
    rw [mul_left_comm, hsm _ (hη0 N hN)]
  have hAC : ∀ N, N ≠ 0 → ∀ i ≤ N, ∫⁻ ω, ‖A N i ω‖ₑ ^ 2 ∂P ≤ C₀ := by
    intro N hN i hi
    refine le_trans ?_ (hψC N hN i hi)
    refine (lintegral_mono fun ω => hAs N hN _).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right le_self_add _
  have hAlim : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, ENNReal.ofReal (T / N)
      * ∫⁻ ω, ‖A N i ω - cellAvg ℱ P (fun ω s => Z k s ω j) (gridPt T N i)
        (gridPt T N (i + 1)) ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (T / N) * (4 * C₀ + 4 * G)
        + ENNReal.ofReal √(T / N) * (16 * K ^ 2 * GB + ENNReal.ofReal (4 * Sg * T)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => T / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat T
      have h2 : Tendsto (fun N : ℕ => √(T / (N : ℝ))) atTop (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).comp h1
        rwa [Real.sqrt_zero] at this
      have h3 := ENNReal.Tendsto.mul_const (b := 4 * C₀ + 4 * G) (ENNReal.tendsto_ofReal h1)
        (Or.inr (by finiteness))
      have h4 := ENNReal.Tendsto.mul_const (b := 16 * K ^ 2 * GB + ENNReal.ofReal (4 * Sg * T))
        (ENNReal.tendsto_ofReal h2) (Or.inr (by finiteness))
      simpa using h3.add h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    have hle1 : ∀ᶠ N : ℕ in atTop, T / (N : ℝ) ≤ 1 :=
      (tendsto_const_div_atTop_nhds_zero_nat T).eventually_le_const one_pos
    filter_upwards [hle1, eventually_ne_atTop 0] with N hN1 hN
    have hd0 := hδ N hN
    have hη0' := hη0 N hN
    have hηle : η N ^ 2 ≤ T / N := by
      rw [hη2]
      exact mul_le_of_le_one_right hd0.le (Real.sqrt_le_one.2 hN1)
    have hcell : ∀ i ∈ Finset.range N, _ := fun i hi =>
      hflow.brownian_cell_le h.d_pos hsol (gridPt_nonneg hT.le N i)
        (by rw [← sub_pos, gridPt_succ_sub]; exact hd0)
        (gridPt_le hT.le (Finset.mem_range.1 hi)) k j hη0' (by rwa [gridPt_succ_sub])
    simp only [gridPt_succ_sub] at hcell
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have b1 := (sum_lintegral_shiftDiff_sub_le h hT.le hflow hsol hA (η N • σ) hN).trans
      (hflow.shiftEnergy_le ⟨hT.le, le_rfl⟩ hCs (η N • σ))
    have b2 := sum_lintegral_cellVec_sq_le (P := P)
      (fun i => (linearFSDEJ_stateS hsol hT.le i).b_meas) hT.le hN
    have b3 := sum_cellErr_le hsol hT.le hN K
    have c1 : ENNReal.ofReal (T / N / η N ^ 2)
        = ENNReal.ofReal (T / N) * ENNReal.ofReal (η N ^ 2)⁻¹ := by
      rw [← ENNReal.ofReal_mul hd0.le, div_eq_mul_inv]
    have c2 : ENNReal.ofReal (T / N / η N ^ 2) * ENNReal.ofReal (T / N)
        = ENNReal.ofReal √(T / N) := by
      rw [← ENNReal.ofReal_mul (by positivity), hη2]
      congr 1
      have h5 := Real.mul_self_sqrt hd0.le
      have h6 : 0 < √(T / N) := Real.sqrt_pos.2 hd0
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination -(T / N) * h5
    have c3 : (N : ℝ≥0∞) * ENNReal.ofReal (4 * Sg * η N ^ 2)
        = ENNReal.ofReal √(T / N) * ENNReal.ofReal (4 * Sg * T) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hη2]
      congr 1
      have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
      field_simp
    calc _ ≤ ENNReal.ofReal (T / N / η N ^ 2)
          * (4 * (ENNReal.ofReal (K ^ 2 + 2 * Cs * T) * ‖η N • σ‖ₑ ^ 2)
            + 16 * K ^ 2 * (ENNReal.ofReal (T / N) * GB))
          + 4 * (ENNReal.ofReal (T / N) * G) + N * ENNReal.ofReal (4 * Sg * η N ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (T / N) * (4 * (ENNReal.ofReal (K ^ 2 + 2 * Cs * T)
            * (ENNReal.ofReal (η N ^ 2)⁻¹ * ‖η N • σ‖ₑ ^ 2)))
          + (ENNReal.ofReal (T / N / η N ^ 2) * ENNReal.ofReal (T / N)) * (16 * K ^ 2 * GB)
          + 4 * (ENNReal.ofReal (T / N) * G) + N * ENNReal.ofReal (4 * Sg * η N ^ 2) := by
          rw [mul_add]
          nth_rewrite 1 [c1]
          ring
      _ = _ := by
          rw [c2, c3, hsm _ hη0']
          ring
  have hZm := (hZ.Z_meas j).stronglyMeasurable
  refine ⟨?_, fun i hi => ?_⟩ <;> rw [mul_assoc]
  · refine cellDefect_le_of_tendsto (ℱ := ℱ) hT hZm (hZ.Z_prog j) (hZ.Z_sq j).lt_top hC₀
      (ψ := fun N i => ENNReal.ofReal (η N ^ 2)⁻¹
        * M.shiftEnergy P v X Y Cs (η N • σ) (gridPt T N i)) hAm hA2 ?_
      (fun N hN => hψC N hN N le_rfl) hAlim N
    intro N hN i i' hii hi'
    refine le_trans ?_ (mul_le_mul_right (lintegral_shiftDiff_sub_add_le h hflow hsol hA
      (gridPt_nonneg hT.le N i) (gridPt_mono hT.le N hii) (gridPt_le hT.le hi') (η N • σ)) _)
    rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add_left (lintegral_mono fun ω => ?_) _
    simp only [A]
    rw [← smul_sub]
    exact hAs N hN (M.shiftDiff v X Y (η N • σ) (gridPt T N i') ω
      - M.shiftDiff v X Y (η N • σ) (gridPt T N i) ω)
  · exact lintegral_cell_le_of_tendsto (ℱ := ℱ) hT hZm (hZ.Z_prog j) (hZ.Z_sq j).lt_top hAm hA2 hAC
      hAlim hi

/-- **The cell defect of a coordinate of the jump integrand is of first order in the step, and so
is its energy on each cell**, with an explicit constant. -/
theorem cellDefect_jump_le (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (hflow : M.IsFlow D T K u v) (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) {A₀ : ℝ}
    (hA : ∀ s ∈ Set.Icc 0 T, Admissible.stabConst M s L α β₁ β₂ ≤ A₀) (k : Fin m) (N : ℕ) :
      cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (fun ω s => l2Class ν (U k s ω))
        ≤ 2 * ((ENNReal.ofReal (K ^ 2 + 2 * M.shiftConst L A₀ K * T) + K ^ 2)
          * ∫⁻ e, ‖M.H₀ e‖ₑ ^ 2 ∂ν) * ENNReal.ofReal (T / N)
      ∧ ∀ i < N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ‖l2Class ν (U k s ω)‖ₑ ^ 2 ∂volume ∂P
          ≤ 2 * ((ENNReal.ofReal (K ^ 2 + 2 * M.shiftConst L A₀ K * T) + K ^ 2)
            * ∫⁻ e, ‖M.H₀ e‖ₑ ^ 2 ∂ν) * ENNReal.ofReal (T / N) := by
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
  refine ⟨?_, fun i hi => ?_⟩ <;> rw [mul_assoc]
  · refine cellDefect_le_of_tendsto (ℱ := ℱ) hT hUm hUp hUq hC₀ (ψ := ψ) hAm hA2 ?_
      (fun N _ => (hψC N N le_rfl).trans (mul_le_mul_left le_self_add _)) hAlim N
    intro N hN i j hij hj
    refine le_trans (add_le_add_left ?_ _) (hψ N hN i j hij hj)
    exact hflow.lintegral_jumpClass_sub_sq_le hsol (hmem N i (hij.trans hj)) (hmem N j hj) k
  · exact lintegral_cell_le_of_tendsto (ℱ := ℱ) hT hUm hUp hUq hAm hA2 hAC hAlim hi

end IsFlow

end MatchingData

end APosteriori
