/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.DiscgapAux
import APosteriori.EnlGridDefect
import APosteriori.Grid
import APosteriori.RegState
import MVFBSDEJ.WellPosedness.Existence.ForwardZero

/-!
# Linear forward equations with coefficients held on the cells of a grid

On the uniform grid with nodes `t_i = i T / N`, let `b_i ∈ L²` and `v_i = (z_i, a_i)` with values in
`ℝᵈ ⊕₂ L²(ν)` be measurable at `t_i`. The linear forward equation over the enlarged filtration whose
drift, diffusion vector and jump integrand equal `b_i`, `z_i` and `a_i` on `(t_i, t_{i+1}]` has a
solution, and at the nodes this solution is the discrete recursion
`x₀ + ∑_{j < k} (T / N · b_j + I_j v_j)`, with `I_j` the increment of the grid drivers.

## Main statements

* `exists_heldScalar`, `exists_heldMark` — the integrands constant on the cells.
* `exists_heldForward` — the solution of the held equation and its values at the nodes.
* `lintegral_linearFSDEJ_sub_sq_le` — the increments of a solution of the linear equation.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ APosteriori.OneStep
  MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Existence
  MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.System
  MVFBSDEJ.WellPosedness.BrownianPoisson LevyStochCalc.BSDEJ.Solves

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [SigmaFinite ν] {d : ℕ}

/-! ### Integrands held on the cells -/

omit [IsProbabilityMeasure P] in
/-- The extension by zero to all natural indices of a family measurable at the nodes. -/
theorem exists_extend_nodes {F : Type*} [NormedAddCommGroup F] {ℱ : Filtration ℝ mΩ} {N : ℕ}
    {tt : ℕ → ℝ} {V : Fin N → Ω → F} (hV : ∀ i, MemLp (V i) 2 P)
    (hVm : ∀ i : Fin N, StronglyMeasurable[ℱ (tt i)] (V i)) :
    ∃ V' : ℕ → Ω → F, (∀ i : Fin N, V' i = V i) ∧ (∀ i, MemLp (V' i) 2 P) ∧
      ∀ i, StronglyMeasurable[ℱ (tt i)] (V' i) := by
  classical
  refine ⟨fun i => if h : i < N then V ⟨i, h⟩ else 0, fun i => by simp, fun i => ?_, fun i => ?_⟩
  · dsimp only
    split_ifs with h
    · exact hV _
    · exact MemLp.zero
  · dsimp only
    split_ifs with h
    · exact hVm ⟨i, h⟩
    · exact stronglyMeasurable_const

/-- **A scalar integrand held on the cells**: for square-integrable `V_i` measurable at `t_i` there
is an admissible integrand equal to `V_i` on `(t_i, t_{i+1}]` and vanishing off the horizon. -/
theorem exists_heldScalar {ℱ : Filtration ℝ mΩ} {T : ℝ} {N : ℕ} (hT : 0 < T)
    (hN : N ≠ 0) {V : Fin N → Ω → ℝ} (hV : ∀ i, MemLp (V i) 2 P)
    (hVm : ∀ i : Fin N, StronglyMeasurable[ℱ (gridPt T N i)] (V i)) :
    ∃ B : Ω → ℝ → ℝ, Measurable (Function.uncurry B) ∧ Probability.ProgressivelyMeasurable ℱ B ∧
      (∀ ω s, s ∉ Set.Icc (0 : ℝ) T → B ω s = 0) ∧ Brownian.Ito.energy P T B ≠ ⊤ ∧
      ∀ (i : Fin N), ∀ s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), ∀ ω, B ω s = V i ω := by
  classical
  obtain ⟨V', hVV, hV'2, hV'm⟩ := exists_extend_nodes hV hVm
  have hmV : ∀ i, Measurable (V' i) := fun i => (hV'm i).measurable.mono (ℱ.le _) le_rfl
  have key : ∀ J : Finset ℕ,
      Measurable (Function.uncurry fun ω s =>
        ∑ i ∈ J, frozenCell (gridPt T N i) (gridPt T N (i + 1)) (V' i) ω s) ∧
      Probability.ProgressivelyMeasurable ℱ (fun ω s =>
        ∑ i ∈ J, frozenCell (gridPt T N i) (gridPt T N (i + 1)) (V' i) ω s) ∧
      Brownian.Ito.energy P T (fun ω s =>
        ∑ i ∈ J, frozenCell (gridPt T N i) (gridPt T N (i + 1)) (V' i) ω s) ≠ ⊤ := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨by simp [Function.uncurry_def], fun t => ?_, by simp [Brownian.Ito.energy]⟩
      simpa using stronglyMeasurable_const
    | insert a J ha ih =>
      simp_rw [Finset.sum_insert ha]
      have h1 := measurable_uncurry_frozenCell (gridPt T N a) (gridPt T N (a + 1)) (hmV a)
      exact ⟨h1.add ih.1, (progressivelyMeasurable_frozenCell (hV'm a).measurable).add ih.2.1,
        Brownian.Ito.energy_add_ne_top h1 ih.1 (frozenCell_sq_int _ _ (hV'2 a) T hT).ne ih.2.2⟩
  obtain ⟨h1, h2, h3⟩ := key (Finset.range N)
  refine ⟨_, h1, h2, fun ω s hs => Finset.sum_eq_zero fun i hi => ?_, h3, fun i s hs ω => ?_⟩
  · refine Set.indicator_of_notMem (fun h => hs ⟨(gridPt_nonneg hT.le N i).trans h.1.le,
      h.2.trans (gridPt_le hT.le (Finset.mem_range.mp hi))⟩) _
  · have hτ : 0 < T / N := div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
    rw [← hVV i]
    exact sum_frozenCell_of_mem (tt := gridPt T N) (strictMono_gridNode hτ) i.isLt hs ω

/-- **A mark field held on the cells**: for square-integrable `L²(ν)`-valued `A_i` measurable at
`t_i` there is an admissible integrand of the compensated integral representing `A_i` on
`(t_i, t_{i+1}]` and vanishing off the horizon. -/
theorem exists_heldMark (𝒩 : Poisson.PoissonRandomMeasure P ν) {ℱ : Filtration ℝ mΩ}
    (hℱ : Poisson.IsPoissonFiltration 𝒩 ℱ) {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : N ≠ 0)
    {A : Fin N → Ω → Lp ℝ 2 ν} (hA : ∀ i, MemLp (A i) 2 P)
    (hAm : ∀ i : Fin N, StronglyMeasurable[ℱ (gridPt T N i)] (A i)) :
    ∃ φ : ℝ → Ω → E → ℝ, Measurable (fun p : Ω × ℝ × E => φ p.2.1 p.1 p.2.2) ∧
      Probability.MarkedProgressivelyMeasurable ℱ (fun ω s e => φ s ω e) ∧
      (∀ ω s e, s ∉ Set.Icc (0 : ℝ) T → φ s ω e = 0) ∧
      Poisson.Compensated.markedEnergy P ν T (fun ω s e => φ s ω e) ≠ ⊤ ∧
      ∀ (i : Fin N), ∀ s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), ∀ ω,
        φ s ω =ᵐ[ν] A i ω := by
  obtain ⟨A', hAA, hA'2, hA'm⟩ := exists_extend_nodes hA hAm
  have hu : ∀ i, IsCellMark (ℱ (gridPt T N i)) P ν (lpRep (hA'm i)) := fun i =>
    isCellMark_lpRep (hA'2 i) (hA'm i)
  obtain ⟨h1, h2, h3, -⟩ := exists_stochasticIntegral_finsetSum 𝒩 ℱ hℱ
    (fun i => frozenMark (gridPt T N i) (gridPt T N (i + 1)) (lpRep (hA'm i)))
    (fun i => measurable_frozenMark _ _ ((hu i).measurable (ℱ.le _)))
    (fun i => markedProgressivelyMeasurable_frozenMark _ _ (hu i))
    (fun i => frozenMark_sq_int _ _ (hu i)) (Finset.range N) hT
  refine ⟨fun s ω e => gridMark (gridPt T N) (fun i => lpRep (hA'm i)) N ω s e, h1, h2,
    fun ω s e hs => Finset.sum_eq_zero fun i hi => ?_, (h3 T hT).ne, fun i s hs ω => ?_⟩
  · refine Set.indicator_of_notMem (fun h => hs ⟨(gridPt_nonneg hT.le N i).trans h.1.le,
      h.2.trans (gridPt_le hT.le (Finset.mem_range.mp hi))⟩) _
  · have hτ : 0 < T / N := div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
    filter_upwards [lpRep_ae_eq (hA'm i) ω] with e he
    rw [← hAA i, ← he]
    exact gridMark_of_mem (tt := gridPt T N) (strictMono_gridNode hτ) i.isLt hs ω e

/-! ### The held equation -/

/-- **The linear forward equation held on the cells**: it has a solution, with integrands equal to
`b_i`, `z_i` and `a_i` on `(t_i, t_{i+1}]`, `v_i = (z_i, a_i)`, and its values at the nodes are
`x₀ + ∑_{j < k} (T / N · b_j + I_j v_j)` almost surely. -/
theorem exists_heldForward (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : N ≠ 0)
    (hτ : 0 < T / N) {x₀ : Ω → ℝ} (hx : MemLp x₀ 2 P) (hxm : Measurable[enlJoint 𝒢₀ D h𝒢₀ 0] x₀)
    {b : Fin N → Ω → ℝ} (hb : ∀ i, MemLp (b i) 2 P)
    (hbm : ∀ i : Fin N, StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridPt T N i)] (b i))
    {v : Fin N → Ω → LevyL2Integrand d ν} (hv : ∀ i, MemLp (v i) 2 P)
    (hvm : ∀ i : Fin N, StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridPt T N i)] (v i)) :
    ∃ (B : Ω → ℝ → ℝ) (X : ℝ → Ω → ℝ) (σ : ℝ → Ω → Fin d → ℝ) (γ : ℝ → Ω → E → ℝ),
      LinearFSDEJ D (enlJoint 𝒢₀ D h𝒢₀) (isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
        (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) T x₀ B X σ γ ∧
      (∀ (i : Fin N), ∀ s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), ∀ ω, B ω s = b i ω) ∧
      (∀ (i : Fin N), ∀ s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), ∀ ω l,
        σ s ω l = (v i ω).fst l) ∧
      (∀ (i : Fin N), ∀ s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), ∀ ω,
        γ s ω =ᵐ[ν] (v i ω).snd) ∧
      ∀ k : Fin (N + 1), X (gridPt T N k) =ᵐ[P] fun ω => x₀ ω
        + cum (fun j => T / N * b j ω
          + (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j (v j) ω) k := by
  classical
  set 𝔽 := enlJoint 𝒢₀ D h𝒢₀ with h𝔽
  have hzL : ∀ i l, MemLp (fun ω => (v i ω).fst l) 2 P := fun i l =>
    (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp'
      ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).comp_memLp' (hv i))
  have hzm : ∀ (i : Fin N) l, StronglyMeasurable[𝔽 (gridPt T N i)] fun ω => (v i ω).fst l :=
    fun i l =>
    (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
      ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).continuous.comp_stronglyMeasurable
        (hvm i))
  have haL : ∀ i, MemLp (fun ω => (v i ω).snd) 2 P := fun i =>
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).comp_memLp' (hv i)
  have ham : ∀ i : Fin N, StronglyMeasurable[𝔽 (gridPt T N i)] fun ω => (v i ω).snd := fun i =>
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).continuous.comp_stronglyMeasurable
      (hvm i)
  obtain ⟨B, hBm, hBp, hBv, hBq, hB⟩ := exists_heldScalar (ℱ := 𝔽) hT hN hb hbm
  choose S hSm hSp hSv hSq hS using fun l => exists_heldScalar (ℱ := 𝔽) hT hN
    (fun i => hzL i l) (fun i => hzm i l)
  obtain ⟨γ, hγm, hγp, hγv, hγq, hγ⟩ := exists_heldMark D.N
    (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) hT hN haL ham
  have hσv : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → (fun s ω l => S l ω s) s ω = 0 := fun ω s hs =>
    funext fun l => hSv l ω s hs
  obtain ⟨X, hX⟩ := MVFBSDEJ.WellPosedness.Existence.exists_linearFSDEJ (D := D) (ℱ := 𝔽)
    (hℱW := isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
    (hℱN := isPoissonFiltration_enlJoint D h𝒢₀ hind₀) (hF0_enlJoint D h𝒢₀)
    (fun _ hs h0 => measurableSet_enlJoint_of_null D h𝒢₀ hs h0) hT.le hx hxm hBm hBp hBv hBq
    (σ := fun s ω l => S l ω s) hSm hSp hσv hSq hγm hγp hγv hγq
  refine ⟨B, X, fun s ω l => S l ω s, γ, hX, hB, fun i s hs ω l => hS l i s hs ω, hγ, fun k => ?_⟩
  have hk : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
  have h0 := lintegral_sq_integrals_sub_cum_incr_le D h𝒢₀ hind₀ hτ _ hX.σ_meas hX.σ_prog
    (sq_int_global_of_vanishing hX.σ_vanish hX.σ_sq) _ hX.γ_meas hX.γ_prog
    (marked_sq_int_global_of_vanishing hX.γ_vanish hX.γ_sq) v hv hvm k
  have hz1 : ∀ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridNode (T / N) j) (gridNode (T / N) (j + 1)),
      ∑ l, ‖S l ω s - (v j ω).fst l‖ₑ ^ 2 ∂volume ∂P = 0 := fun j => by
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [← setLIntegral_congr Ioc_ae_eq_Icc]
    refine (setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_).trans lintegral_zero
    exact Finset.sum_eq_zero fun l _ => by rw [hS l j s hs ω]; simp
  have hz2 : ∀ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridNode (T / N) j) (gridNode (T / N) (j + 1)),
      ∫⁻ e, ‖γ s ω e - (v j ω).snd e‖ₑ ^ 2 ∂ν ∂volume ∂P = 0 := fun j => by
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [← setLIntegral_congr Ioc_ae_eq_Icc]
    refine (setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_).trans lintegral_zero
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hγ j s hs ω] with e he
    rw [he]
    simp
  simp only [hz1, hz2, Finset.sum_const_zero, mul_zero, add_zero, nonpos_iff_eq_zero] at h0
  -- the stochastic integrals at the node
  set Iσ := Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W 𝔽
    (isBrownianFiltration_enlJoint D h𝒢₀ hind₀) (fun s ω l => S l ω s) hX.σ_meas hX.σ_prog
    (sq_int_global_of_vanishing hX.σ_vanish hX.σ_sq) (gridPt T N k) with hIσ
  set J := Poisson.Compensated.stochasticIntegral D.N 𝔽 (isPoissonFiltration_enlJoint D h𝒢₀ hind₀)
    (fun ω s e => γ s ω e) hX.γ_meas hX.γ_prog
    (marked_sq_int_global_of_vanishing hX.γ_vanish hX.γ_sq) (gridPt T N k) with hJ
  have hI2 : MemLp Iσ 2 P := memLp_multidimStochasticIntegral _ _ _ _ _
  have hJ2 : MemLp J 2 P := Poisson.Compensated.stochasticIntegral_memLp _ _ _ _ _ _ _ _
  have hc2 : AEStronglyMeasurable (fun ω =>
      cum (fun j => (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j (v j) ω) k) P := by
    unfold cum
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).memLp_incr _ _).aestronglyMeasurable
  have hnode : ∀ᵐ ω ∂P, Iσ ω + J ω
      = cum (fun j => (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j (v j) ω) k := by
    have hae := (lintegral_eq_zero_iff' ((((hI2.aestronglyMeasurable.add
      hJ2.aestronglyMeasurable).sub hc2).enorm).pow_const 2)).mp h0
    filter_upwards [hae] with ω hω
    have h2 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hω
    rw [enorm_eq_zero] at h2
    exact sub_eq_zero.mp h2
  -- the drift at the node
  have hdrift : ∀ (ω : Ω) (k : Fin (N + 1)), IntegrableOn (B ω) (Set.Icc 0 (gridPt T N k)) ∧
      ∫ s in Set.Icc 0 (gridPt T N k), B ω s = cum (fun j => T / N * b j ω) k := by
    intro ω k
    induction k using Fin.induction with
    | zero => simp [gridPt_zero]
    | succ i ih =>
      have hlt : gridPt T N i < gridPt T N (i + 1) := strictMono_gridNode hτ (Nat.lt_succ_self _)
      have hcst : ∀ s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), B ω s = b i ω :=
        fun s hs => hB i s hs ω
      have hint : IntegrableOn (B ω) (Set.Ioc (gridPt T N i) (gridPt T N (i + 1))) :=
        (integrableOn_const (C := b i ω) (by simp)).congr_fun (fun s hs => (hcst s hs).symm)
          measurableSet_Ioc
      have hval : ∫ s in Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), B ω s = T / N * b i ω := by
        rw [setIntegral_congr_fun measurableSet_Ioc hcst, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioc_of_le hlt.le, gridPt_succ_sub]
      have hun := Set.Icc_union_Ioc_eq_Icc (gridPt_nonneg hT.le N i) hlt.le
      simp only [Fin.val_castSucc] at ih
      rw [Fin.val_succ, ← hun, cum_succ, ← ih.2, ← hval]
      exact ⟨ih.1.union hint, setIntegral_union
        (Set.disjoint_left.mpr fun x hx hx' => (not_lt.mpr hx.2) hx'.1) measurableSet_Ioc
        ih.1 hint⟩
  have hmem : gridPt T N k ∈ Set.Icc (0 : ℝ) T := ⟨gridPt_nonneg hT.le N k, gridPt_le hT.le hk⟩
  filter_upwards [hX.eqn _ hmem, hnode] with ω h1 h2
  rw [h1, (hdrift ω k).2, cum_add, ← h2]
  ring

/-! ### Increments -/

/-- **The increments of a solution of the linear forward equation**: for `0 ≤ a ≤ t ≤ T`,
`𝔼|X_t − X_a|² ≤ 3 [(t − a) 𝔼 ∫_a^t |b|² + d ∑_j 𝔼 ∫_a^t |σ_j|² + 𝔼 ∫_a^t ∫_E |γ|² ν(de) ds]`. -/
theorem lintegral_linearFSDEJ_sub_sq_le {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
    {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
    {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T : ℝ} {x₀ : Ω → ℝ} {b : Ω → ℝ → ℝ}
    {X : ℝ → Ω → ℝ} {σ : ℝ → Ω → Fin d → ℝ} {γ : ℝ → Ω → E → ℝ}
    (h : LinearFSDEJ D ℱ hℱW hℱN T x₀ b X σ γ) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T) :
    ∫⁻ ω, ‖X t ω - X a ω‖ₑ ^ 2 ∂P
      ≤ 3 * (ENNReal.ofReal (t - a) * ∫⁻ ω, ∫⁻ s in Set.Icc a t, ‖b ω s‖ₑ ^ 2 ∂volume ∂P
          + d * ∑ j, ∫⁻ ω, ∫⁻ s in Set.Icc a t, ‖σ s ω j‖ₑ ^ 2 ∂volume ∂P
          + ∫⁻ ω, ∫⁻ s in Set.Icc a t, ∫⁻ e, ‖γ s ω e‖ₑ ^ 2 ∂ν ∂volume ∂P) := by
  have hIσb := lintegral_multidim_sub_sq_le D.W ℱ hℱW σ h.σ_meas h.σ_prog
    (sq_int_global_of_vanishing h.σ_vanish h.σ_sq) ha hat
  have hJb := lintegral_compensated_sub_sq_le D.N ℱ hℱN (fun ω' s e => γ s ω' e) h.γ_meas h.γ_prog
    (marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq) ha hat
  have hIm : AEMeasurable (fun ω => ‖Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral
      D.W ℱ hℱW σ h.σ_meas h.σ_prog (sq_int_global_of_vanishing h.σ_vanish h.σ_sq) t ω
      - Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral
      D.W ℱ hℱW σ h.σ_meas h.σ_prog (sq_int_global_of_vanishing h.σ_vanish h.σ_sq) a ω‖ₑ ^ 2) P :=
    (((memLp_multidimStochasticIntegral _ _ _ _ t).sub
      (memLp_multidimStochasticIntegral _ _ _ _ a)).aestronglyMeasurable.enorm).pow_const 2
  have hDm : AEMeasurable (fun ω => ‖(∫ s in Set.Icc 0 t, b ω s) - ∫ s in Set.Icc 0 a, b ω s‖ₑ ^ 2)
      P :=
    (((h.b_meas.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Icc 0 t))).sub
      (h.b_meas.stronglyMeasurable.integral_prod_right
        (ν := volume.restrict (Set.Icc 0 a)))).aestronglyMeasurable.enorm).pow_const 2
  refine (lintegral_mono_ae ?_).trans ((lintegral_three_mul_add (z := fun ω =>
    ‖Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => γ s ω' e)
        h.γ_meas h.γ_prog (marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq) t ω
      - Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => γ s ω' e)
        h.γ_meas h.γ_prog (marked_sq_int_global_of_vanishing h.γ_vanish h.γ_sq) a ω‖ₑ ^ 2)
    hDm hIm).le.trans ?_)
  · filter_upwards [h.eqn t ⟨ha.trans hat, htT⟩, h.eqn a ⟨ha, hat.trans htT⟩] with ω h1 h2
    refine le_trans (le_of_eq ?_) (enorm_add_add_sq_le _ _ _)
    rw [h1, h2]
    congr 2
    ring
  · refine mul_le_mul' le_rfl (add_le_add (add_le_add ?_ hIσb) hJb)
    calc ∫⁻ ω, ‖(∫ s in Set.Icc 0 t, b ω s) - ∫ s in Set.Icc 0 a, b ω s‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (t - a) * ∫⁻ s in Set.Icc a t, ‖b ω s‖ₑ ^ 2 ∂volume ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_mem_integrablePaths h.b_meas h.b_sq] with ω hω
          exact enorm_setIntegral_Icc_sub_sq_le hω ha hat htT
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end APosteriori
