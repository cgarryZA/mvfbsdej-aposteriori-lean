/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CellCoords
import APosteriori.Matching.JumpRate
import APosteriori.MulDeterministicLegs
import APosteriori.TupleCoords
import LevyStochCalc.BSDEJ.HilbertCellAffine

/-!
# First-order path regularity for matching noise feedback

Along a solution of the system of admissible matching data the path-regularity modulus on the
uniform grid of step `τ` is of order `τ`.

## Main statements

* `MatchingData.Admissible.exists_cellDefect_le` — the cell defects of `Z` and of `U`.
* `MatchingData.Admissible.exists_regState_le` — the increments of `X` and `Y`.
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

open LevyStochCalc.Brownian.Ito LevyStochCalc.BSDEJ.Solves APosteriori.WellPosedness.Stability

omit [MeasurableSpace.CountablyGenerated E] in
/-- **The increments of a solution of the linear forward equation**: for `0 ≤ a ≤ t ≤ T`,
`𝔼|X_t - X_a|² ≤ 3 ((t - a) 𝔼 ∫_a^t |b|² + d ∑_j 𝔼 ∫_a^t |σ_j|² + 𝔼 ∫_a^t ∫_E |γ|² dν)`. -/
theorem _root_.MVFBSDEJ.WellPosedness.Stability.LinearFSDEJ.lintegral_increment_sq_le
    {ℱ : Filtration ℝ mΩ} {hℱW : ∀ j : Fin d, Brownian.IsBrownianFiltration (D.W.W j) ℱ}
    {hℱN : Poisson.IsPoissonFiltration D.N ℱ} {ξ₀ : Ω → ℝ} {b : Ω → ℝ → ℝ} {X : ℝ → Ω → ℝ}
    {σ : ℝ → Ω → Fin d → ℝ} {γ : ℝ → Ω → E → ℝ}
    (h : LinearFSDEJ D ℱ hℱW hℱN T ξ₀ b X σ γ) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (htT : t ≤ T) :
    ∫⁻ ω, ‖X t ω - X a ω‖ₑ ^ 2 ∂P
      ≤ 3 * (ENNReal.ofReal (t - a) * ∫⁻ ω, ∫⁻ s in Set.Icc a t, ‖b ω s‖ₑ ^ 2 ∂volume ∂P
        + d * ∑ j, ∫⁻ ω, ∫⁻ s in Set.Icc a t, ‖σ s ω j‖ₑ ^ 2 ∂volume ∂P
        + ∫⁻ ω, ∫⁻ s in Set.Icc a t, ∫⁻ e, ‖γ s ω e‖ₑ ^ 2 ∂ν ∂volume ∂P) := by
  have hinc := lintegral_sq_legs_sub_le D ℱ hℱW hℱN h.b_meas
    (ae_mem_integrablePaths h.b_meas h.b_sq) h.σ_meas h.σ_prog
    (sq_int_global_of_vanishing h.σ_vanish h.σ_sq) (φ := fun ω s e => γ s ω e) h.γ_meas h.γ_prog
    (marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq) ha hat htT
  refine (le_of_eq (lintegral_congr_ae ?_)).trans hinc
  filter_upwards [h.eqn t ⟨ha.trans hat, htT⟩, h.eqn a ⟨ha, hat.trans htT⟩] with ω e1 e2
  rw [e1, e2]
  ring_nf

namespace MatchingData

variable {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {ξ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

theorem SolvesEnl.ae_memLp_U (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), ∀ k,
      MemLp (fun e => U k s ω e) 2 ν := by
  have h1 : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      MemLp (fun e => U k s ω e) 2 ν := by
    intro k
    have hUm := (hsol.linearBSDEJ k).U_meas
    have hm : Measurable fun q : Ω × ℝ => ∫⁻ e, ‖U k q.2 q.1 e‖ₑ ^ 2 ∂ν :=
      ((hUm.enorm.pow_const 2).comp MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
    filter_upwards [ae_lt_top hm.lintegral_prod_right' (hsol.linearBSDEJ k).U_sq] with ω hω
    filter_upwards [ae_lt_top (hm.comp measurable_prodMk_left) hω.ne] with s hs
    exact memLp_two_of_lintegral_enorm_sq_lt_top (hUm.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable hs
  filter_upwards [ae_all_iff.2 h1] with ω hω
  exact ae_all_iff.2 hω

/-- The marked energy of `U^k` on a set of times is that of its classes. -/
theorem SolvesEnl.lintegral_U_sq_eq (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (k : Fin m)
    {S : Set ℝ} (hS : S ⊆ Set.Icc 0 T) :
    ∫⁻ ω, ∫⁻ s in S, ∫⁻ e, ‖U k s ω e‖ₑ ^ 2 ∂ν ∂volume ∂P
      = ∫⁻ ω, ∫⁻ s in S, ‖l2Class ν (U k s ω)‖ₑ ^ 2 ∂volume ∂P := by
  refine lintegral_congr_ae ?_
  filter_upwards [hsol.ae_memLp_U] with ω hω
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mono (Measure.restrict_mono hS le_rfl) hω] with s hs
  rw [l2Class_of_memLp (hs k), Lp.enorm_toLp, System.eLpNorm_two_sq]

namespace Admissible

/-- **The cell defects of the integrands are of first order in the step.** -/
theorem exists_cellDefect_le (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ)
    (hZ2 : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖zMat Z ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hU2 : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖uFib ν U ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℕ, cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (zMat Z)
      + cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (uFib ν U) ≤ C * ENNReal.ofReal (T / N) := by
  obtain ⟨K, u, v, hflow⟩ := h.exists_isFlow hT D
  choose CZ hCZ hCZ' using fun k j => hflow.exists_cellDefect_brownian_le h hT hsol k j
  choose CU hCU hCU' using fun k => hflow.exists_cellDefect_jump_le h hT hsol k
  refine ⟨∑ q : Fin m × Fin d, CZ q.1 q.2 + ∑ k, CU k, ENNReal.add_ne_top.2
    ⟨ENNReal.sum_ne_top.2 fun q _ => hCZ q.1 q.2, ENNReal.sum_ne_top.2 fun k _ => hCU k⟩,
    fun N => ?_⟩
  have hZm := stronglyMeasurable_zMat fun k j => (hsol.linearBSDEJ k).Z_meas j
  have hUm := stronglyMeasurable_uFib (ν := ν) fun k => (hsol.linearBSDEJ k).U_meas
  rw [cellDefect_eq_sum_clm (fun q : Fin m × Fin d => EuclideanSpace.proj (𝕜 := ℝ) q)
      (fun x => by
        have := enorm_toLp_sq fun q => x q
        simpa [enorm_eq_nnnorm] using this) hT.le hZm hZ2 N,
    cellDefect_eq_sum_clm (fun k => lpCoord ν k)
      (fun x => by
        simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [norm_sq_eq_sum_norm_lpCoord_sq, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity])
      hT.le hUm hU2 N, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine add_le_add (Finset.sum_le_sum fun q _ => (hCZ' q.1 q.2 N).1)
    (Finset.sum_le_sum fun k _ => le_trans (le_of_eq ?_) (hCU' k N).1)
  refine LevyStochCalc.BSDEJ.HilbertCell.cellDefect_congr_ae hT.le ?_ N
  filter_upwards [hsol.ae_memLp_U] with ω hω
  filter_upwards [hω] with s hs
  refine Lp.ext ?_
  filter_upwards [coeFn_lpCoord k (uFib ν U ω s), coeFn_uLift (u := fun e k => U k s ω e) hs,
    coeFn_l2Class (hs k)] with e e1 e2 e3
  rw [e1, e3, uFib, e2]

/-- **The increments of the state are of first order in the step.** -/
theorem exists_regState_le (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℕ, regState P T N X Y ≤ C * ENNReal.ofReal (T / N) := by
  obtain ⟨K, u, v, hflow⟩ := h.exists_isFlow hT D
  choose CZ hCZ hCZ' using fun k j => hflow.exists_cellDefect_brownian_le h hT hsol k j
  choose CU hCU hCU' using fun k => hflow.exists_cellDefect_jump_le h hT hsol k
  set EB : Fin n → ℝ≥0∞ := fun i =>
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖M.stateDrift T X Y i ω s‖ₑ ^ 2 ∂volume ∂P
  set EF : Fin m → ℝ≥0∞ := fun k =>
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖driverProc P T M.coeffs X Y Z U k ω s‖ₑ ^ 2 ∂volume ∂P
  have hEB : ∀ i, EB i ≠ ⊤ := fun i => (linearFSDEJ_stateS hsol hT.le i).b_sq
  have hEF : ∀ k, EF k ≠ ⊤ := fun k => (hsol.linearBSDEJ k).φ_sq
  have hH : ∀ i, ∫⁻ e, ‖M.H₀ e i‖ₑ ^ 2 ∂ν ≠ ⊤ := fun i =>
    ((lintegral_mono fun e => pow_le_pow_left' (PiLp.enorm_apply_le (M.H₀ e) i) 2).trans_lt
      (IsFlow.lintegral_mark_lt_top M)).ne
  set CS : ℝ≥0∞ := ∑ i, 3 * (EB i + d * ∑ j, ‖M.σ₀ (i, j)‖ₑ ^ 2 + ∫⁻ e, ‖M.H₀ e i‖ₑ ^ 2 ∂ν)
  set CY : ℝ≥0∞ := ∑ k, 3 * (EF k + d * ∑ j, CZ k j + CU k)
  have hCS : CS ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hEB i, ENNReal.mul_ne_top (by simp)
      (ENNReal.sum_ne_top.2 fun j _ => by finiteness)⟩, hH i⟩)
  have hCY : CY ≠ ⊤ := ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hEF k, ENNReal.mul_ne_top (by simp)
      (ENNReal.sum_ne_top.2 fun j _ => hCZ k j)⟩, hCU k⟩)
  set c : ℝ≥0∞ := ‖M.κ • GX M.Gᵀ‖ₑ ^ 2
  have hc : c ≠ ⊤ := by simp only [c]; finiteness
  refine ⟨2 * CS + (2 * c + 1) * CY, by finiteness, fun N => ?_⟩
  refine iSup₂_le fun i hi => iSup₂_le fun t ht => ?_
  have hi' := Finset.mem_range.1 hi
  have ha := gridPt_nonneg hT.le N i
  have hsub := Icc_gridPt_subset hT.le hi'
  have htT : t ≤ T := (hsub ht).2
  set a := gridPt T N i
  set τ := ENNReal.ofReal (T / N)
  have hτ : ENNReal.ofReal (t - a) ≤ τ := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← gridPt_succ_sub T N i]
    exact sub_le_sub_right ht.2 _
  have hIcc : Set.Icc a t ⊆ Set.Icc a (gridPt T N (i + 1)) := Set.Icc_subset_Icc le_rfl ht.2
  have hIcc' : Set.Icc a t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha htT
  have hmS : ∀ r, Measurable (stateVec (M.stateS X Y) r) := fun r =>
    ((IsFlow.stronglyMeasurable_stateS hsol r).mono ((enlJoint 𝒢₀ D h𝒢₀).le r)).measurable
  have hS : ∫⁻ ω, ‖stateVec (M.stateS X Y) t ω - stateVec (M.stateS X Y) a ω‖ₑ ^ 2 ∂P
      ≤ CS * τ := by
    simp only [enorm_stateVec_sub_sq]
    have hm : ∀ l r, Measurable (M.stateS X Y l r) := fun l r =>
      (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable.comp (hmS r)
    have hm2 : ∀ l, Measurable fun ω => ‖M.stateS X Y l t ω - M.stateS X Y l a ω‖ₑ ^ 2 :=
      fun l => ((hm l t).sub (hm l a)).enorm.pow_const 2
    rw [lintegral_finsetSum _ fun l _ => hm2 l,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    refine ((linearFSDEJ_stateS hsol hT.le l).lintegral_increment_sq_le ha ht.1 htT).trans ?_
    have hind : ∀ x : ℝ≥0∞, ∀ f : ℝ → ℝ≥0∞, (∀ s ∈ Set.Icc a t, f s = x) →
        ∫⁻ _, ∫⁻ s in Set.Icc a t, f s ∂volume ∂P ≤ x * τ := by
      intro x f hf
      rw [setLIntegral_congr_fun measurableSet_Icc hf]
      simp only [lintegral_const, measure_univ, mul_one, Measure.restrict_apply_univ,
        Real.volume_Icc]
      gcongr
    have e1 : ∀ j, ∫⁻ _ : Ω, ∫⁻ s in Set.Icc a t,
        ‖(Set.Icc 0 T).indicator (fun _ => M.σ₀ (l, j)) s‖ₑ ^ 2 ∂volume ∂P
        ≤ ‖M.σ₀ (l, j)‖ₑ ^ 2 * τ := fun j => hind _ _ fun s hs => by
      rw [Set.indicator_of_mem (hIcc' hs)]
    have e2 : ∫⁻ _ : Ω, ∫⁻ s in Set.Icc a t, ∫⁻ e,
        ‖(Set.Icc 0 T).indicator (fun _ => M.H₀ e l) s‖ₑ ^ 2 ∂ν ∂volume ∂P
        ≤ (∫⁻ e, ‖M.H₀ e l‖ₑ ^ 2 ∂ν) * τ := hind _ _ fun s hs => by
      simp only [Set.indicator_of_mem (hIcc' hs)]
    have e3 : ∫⁻ ω, ∫⁻ s in Set.Icc a t, ‖M.stateDrift T X Y l ω s‖ₑ ^ 2 ∂volume ∂P ≤ EB l :=
      lintegral_mono fun _ => lintegral_mono_set hIcc'
    calc _ ≤ 3 * (τ * EB l + d * ∑ j, ‖M.σ₀ (l, j)‖ₑ ^ 2 * τ
          + (∫⁻ e, ‖M.H₀ e l‖ₑ ^ 2 ∂ν) * τ) := by
          gcongr with j
          exact e1 j
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hY : ∫⁻ ω, ‖stateVec Y t ω - stateVec Y a ω‖ₑ ^ 2 ∂P ≤ CY * τ := by
    simp only [enorm_stateVec_sub_sq]
    have hm : ∀ l r, Measurable (Y l r) := fun l r =>
      ((hsol.linearBSDEJ l).Y_adapted r).mono ((enlJoint 𝒢₀ D h𝒢₀).le r) le_rfl
    have hm2 : ∀ l, Measurable fun ω => ‖Y l t ω - Y l a ω‖ₑ ^ 2 :=
      fun l => ((hm l t).sub (hm l a)).enorm.pow_const 2
    rw [lintegral_finsetSum _ fun l _ => hm2 l,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    refine (((hsol.linearBSDEJ l).linearFSDEJ (EventuallyEq.refl _ _) hT.le
      ).lintegral_increment_sq_le ha ht.1 htT).trans ?_
    simp only [enorm_neg]
    have e1 : ∀ j, ∫⁻ ω, ∫⁻ s in Set.Icc a t, ‖Z l s ω j‖ₑ ^ 2 ∂volume ∂P ≤ CZ l j * τ :=
      fun j => (lintegral_mono fun _ => lintegral_mono_set hIcc).trans ((hCZ' l j N).2 i hi')
    have e2 : ∫⁻ ω, ∫⁻ s in Set.Icc a t, ∫⁻ e, ‖U l s ω e‖ₑ ^ 2 ∂ν ∂volume ∂P ≤ CU l * τ := by
      rw [hsol.lintegral_U_sq_eq l hIcc']
      exact (lintegral_mono fun _ => lintegral_mono_set hIcc).trans ((hCU' l N).2 i hi')
    have e3 : ∫⁻ ω, ∫⁻ s in Set.Icc a t, ‖driverProc P T M.coeffs X Y Z U l ω s‖ₑ ^ 2
        ∂volume ∂P ≤ EF l := lintegral_mono fun _ => lintegral_mono_set hIcc'
    calc _ ≤ 3 * (τ * EF l + d * ∑ j, CZ l j * τ + CU l * τ) := by
          gcongr with j
          exact e1 j
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hX : ∫⁻ ω, ‖stateVec X t ω - stateVec X a ω‖ₑ ^ 2 ∂P
      ≤ 2 * (CS * τ) + 2 * (c * (CY * τ)) := by
    have hpt : ∀ ω, ‖stateVec X t ω - stateVec X a ω‖ₑ ^ 2
        ≤ 2 * ‖stateVec (M.stateS X Y) t ω - stateVec (M.stateS X Y) a ω‖ₑ ^ 2
          + 2 * (c * ‖stateVec Y t ω - stateVec Y a ω‖ₑ ^ 2) := by
      intro ω
      have e : stateVec X t ω - stateVec X a ω
          = (stateVec (M.stateS X Y) t ω - stateVec (M.stateS X Y) a ω)
            - (M.κ • GX M.Gᵀ) (stateVec Y t ω - stateVec Y a ω) := by
        rw [stateVec_stateS, stateVec_stateS, map_sub]
        simp only [_root_.smul_apply]
        abel
      rw [e]
      refine (enorm_sub_sq_le _ _).trans ?_
      rw [← mul_pow]
      gcongr
      exact (M.κ • GX M.Gᵀ).le_opENorm _
    refine (lintegral_mono hpt).trans ?_
    have hm2 : Measurable fun ω =>
        ‖stateVec (M.stateS X Y) t ω - stateVec (M.stateS X Y) a ω‖ₑ ^ 2 :=
      ((hmS t).sub (hmS a)).enorm.pow_const 2
    rw [lintegral_add_left (hm2.const_mul 2),
      lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ hc]
    gcongr
  refine (add_le_add hX hY).trans (le_of_eq ?_)
  ring

end Admissible

end MatchingData

end APosteriori
