/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkFeedback
import APosteriori.Reg
import APosteriori.RoughProfile

/-!
# Path regularity of order `τ^{1/2}` for a time-rough jump profile

For the scalar linear system `b = −y`, `σ = σ₀ − z`, `h(t) = a(t) H₀ − u`, `f = g = x`, with `a`
the lacunary function on `[0, T]`, every solution in the class `𝒮` is

`Y = X`, `Z = ½ σ₀`, `U_t = ½ a(t) H₀`:

the difference `Y − X` solves a linear backward equation with terminal value `0` and drift
`−(Y − X)`, whose integrands `2 Z − σ₀` and `2 U − a H₀` therefore vanish. The lower bound for the
distance of `a` to the step functions of a dyadic grid gives, at `τ = T 2^{−j}`,

`Reg(τ) ≥ ⅛ ‖H₀‖² T^{1/2} τ^{1/2}`.

## Main statements

* `SolutionS.rough_state_eq`, `SolutionS.rough_integrands_eq` — the solution.
* `SolutionS.le_cellDefect_rough` — the lower bound for the cell defect of `U`.
* `SolutionS.le_reg_rough`, `SolutionS.not_reg_rough_le` — the lower bound for `Reg(τ)`, which is
  not `O(τ)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.Law
  LevyStochCalc MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.WellPosedness.Stability
  APosteriori.WellPosedness.Stability

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {T : ℝ} {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)}
  {H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν} {ξ₀ : Fin 1 → Ω → ℝ}
  {X : Fin 1 → ℝ → Ω → ℝ} {Y : Fin 1 → ℝ → Ω → ℝ} {Z : Fin 1 → ℝ → Ω → Fin d → ℝ}
  {U : Fin 1 → ℝ → Ω → E → ℝ} {γ : Fin 1 → ℝ → Ω → E → ℝ}

/-- **The difference `Y − X` has zero energy**, and so have the integrands `Z − σ` and `U − γ` of
its equation, `σ` and `γ` being the diffusion and the jump integrand of `X`. -/
private theorem energy_rough (𝒲 : D.CrossWitness ℱ) (hT : 0 < T)
    (hs : Solves D ℱ hℱW hℱN T (roughCoeffs ν T σ₀ H₀) ξ₀ X Y Z U γ) :
    (∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), Y 0 p.2 p.1 = X 0 p.2 p.1)
    ∧ (∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), ∀ j,
      Z 0 p.2 p.1 j = diffusionProc P T (roughCoeffs ν T σ₀ H₀) X Y Z U 0 p.2 p.1 j)
    ∧ ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), ∀ᵐ e ∂ν,
      U 0 p.2 p.1 e = jumpProc T γ 0 p.2 p.1 e := by
  have hV := fun k : Fin 1 => (hs.linearBSDEJ k).sub_sum_mul (ι := Unit)
    (fun _ => hs.linearFSDEJ k) hT.le (q := fun _ _ => 1) (q' := fun _ _ => 0)
    (fun _ t _ => hasDerivWithinAt_const _ _ _) (fun _ => continuousOn_const)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, zero_mul, zero_add] at hV
  obtain ⟨-, hY0, hZ0, hU0⟩ := LinearBSDEJ.energy_eq_zero_of_rate hV 𝒲 hT
    (fun k => Eventually.of_forall fun ω => by
      simp only [terminalVal, roughCoeffs, Pi.zero_apply, sub_self]) zero_le_one (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hsT
      refine le_of_eq ?_
      rw [ENNReal.ofReal_one, one_mul]
      unfold sampleEnergy
      refine Finset.sum_congr rfl fun k _ => lintegral_congr fun ω => ?_
      have e : driverProc P T (roughCoeffs ν T σ₀ H₀) X Y Z U k ω s
          + (Set.Icc 0 T).indicator
            (fun s => driftProc P T (roughCoeffs ν T σ₀ H₀) X Y Z U k ω s) s
            = -(Y k s ω - X k s ω) := by
        rw [Set.indicator_of_mem hsT, driverProc_of_mem hsT, driftProc_of_mem hsT]
        simp only [roughCoeffs, tupleAt, PiLp.neg_apply]
        ring
      simp only [e, nnnorm_neg])
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ae_eq_zero_of_energy_eq_zero (H := fun ω s => Y 0 s ω - X 0 s ω)
      ((hV 0).measurable_uncurry.comp measurable_swap) (hY0 0)] with p hp
    exact sub_eq_zero.mp hp
  · filter_upwards [ae_all_iff.2 fun j =>
      ae_eq_zero_of_energy_eq_zero ((hV 0).Z_meas j) (hZ0 0 j)] with p hp j
    exact sub_eq_zero.mp (hp j)
  · filter_upwards [ae_ae_eq_zero_of_markedEnergy_eq_zero (hV 0).U_meas (hU0 0)] with p hp
    filter_upwards [hp] with e he
    exact sub_eq_zero.mp he

/-- **The two states coincide**: almost surely, `Y_t = X_t` for every `t ∈ [0, T]`. -/
theorem SolutionS.rough_state_eq (𝒲 : D.CrossWitness ℱ) (hT : 0 < T)
    (h : SolutionS D ℱ hℱW hℱN T (roughCoeffs ν T σ₀ H₀) ξ₀ X Y Z U γ) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, Y 0 t ω = X 0 t ω := by
  obtain ⟨X', Y', hX, hY, hs⟩ := h.toPaperWeakSolution.exists_solves hT
  have hTT : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hterm : ∀ᵐ ω ∂P, Y 0 T ω = X 0 T ω := by
    filter_upwards [(hs.linearBSDEJ 0).eqn T hTT] with ω hω
    rw [← hX 0 T hTT, ← hY 0 T hTT]
    simpa [terminalVal, roughCoeffs] using hω
  filter_upwards [hterm, Measure.ae_ae_of_ae_prod (energy_rough 𝒲 hT hs).1] with ω h1 h2 t ht
  rcases eq_or_lt_of_le ht.2 with rfl | htT
  · exact h1
  have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioo t T)), Y 0 s ω = X 0 s ω := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (fun s hs => ⟨ht.1.trans hs.1.le, hs.2.le⟩ : Set.Ioo t T ⊆ Set.Icc 0 T) h2,
      ae_restrict_mem measurableSet_Ioo] with s hs1 hs2
    have hsT : s ∈ Set.Icc 0 T := ⟨ht.1.trans hs2.1.le, hs2.2.le⟩
    rw [← hX 0 s hsT, ← hY 0 s hsT]
    exact hs1
  have hfreq : ∃ᶠ s in 𝓝[>] t, Y 0 s ω - X 0 s ω = 0 := by
    rw [(nhdsGT_basis t).frequently_iff]
    intro b hb
    have hpos : volume (Set.Ioo t (min b T)) ≠ 0 := by
      rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
      exact lt_min hb htT
    have hae' : ∀ᵐ s ∂(volume.restrict (Set.Ioo t (min b T))),
        s ∈ Set.Ioo t (min b T) ∧ Y 0 s ω = X 0 s ω :=
      (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo_right (min_le_right b T)) hae)
    haveI : NeZero (volume.restrict (Set.Ioo t (min b T))) :=
      ⟨by rwa [ne_eq, Measure.restrict_eq_zero]⟩
    obtain ⟨s, hs1, hs2⟩ := hae'.exists
    exact ⟨s, ⟨hs1.1, hs1.2.trans_le (min_le_left _ _)⟩, sub_eq_zero.mpr hs2⟩
  have hlim := (h.Y_rightCont 0 ω t ⟨ht.1, htT⟩).sub (h.X_rightCont 0 ω t ⟨ht.1, htT⟩)
  exact sub_eq_zero.mp
    (isClosed_singleton.mem_of_frequently_of_tendsto (hfreq.mono fun _ hs => hs) hlim)

/-- **The integrands are deterministic**: `Z_s = ½ σ₀` and `U_s = ½ a(s) H₀` for almost every
`(ω, s) ∈ Ω × [0, T]`. -/
theorem SolutionS.rough_integrands_eq (𝒲 : D.CrossWitness ℱ) (hT : 0 < T)
    (h : SolutionS D ℱ hℱW hℱN T (roughCoeffs ν T σ₀ H₀) ξ₀ X Y Z U γ) :
    (∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
      zMat Z p.1 p.2 = (1 / 2 : ℝ) • σ₀)
    ∧ ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
      uFib ν U p.1 p.2 = (1 / 2 * lacunary T p.2) • H₀ := by
  obtain ⟨X', Y', -, -, hs⟩ := h.toPaperWeakSolution.exists_solves hT
  obtain ⟨-, hZ, hU⟩ := energy_rough 𝒲 hT hs
  have hmem : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), p.2 ∈ Set.Icc (0 : ℝ) T :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Icc)
  constructor
  · filter_upwards [hZ, hmem] with p hp hp2
    refine PiLp.ext fun q => ?_
    obtain ⟨k, j⟩ := q
    obtain rfl : k = 0 := Subsingleton.elim _ _
    have h1 := hp j
    rw [diffusionProc_of_mem hp2] at h1
    simp only [roughCoeffs, tupleAt, PiLp.sub_apply] at h1
    simp only [zMat, PiLp.smul_apply, smul_eq_mul]
    linarith
  · have hUm := ae_ae_memLp_of_markedEnergy_ne_top (ν := ν)
      (measurable_U_of_tuple h.toPaperWeakTuple 0) (h.U_sq 0)
    have key : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ᵐ ω ∂P,
        uFib ν U ω s = (1 / 2 * lacunary T s) • H₀ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, h.jump_rep, ae_ae_swap_of_ae_prod hU,
        hUm] with s hsT hrep hUs hUms
      filter_upwards [hrep, hUs, hUms] with ω h1 h2 h3
      have h4 : uFib ν U ω s = lacunary T s • H₀ - uFib ν U ω s := by
        refine Lp.ext ?_
        have h3' : ∀ k : Fin 1, MemLp (fun e => (fun e k => U k s ω e) e k) 2 ν := fun k => by
          obtain rfl : k = 0 := Subsingleton.elim _ _
          exact h3
        have h1' : (fun e => (WithLp.toLp 2 fun i => γ i s ω e : EuclideanSpace ℝ (Fin 1)))
            =ᵐ[ν] (lacunary T s • H₀ - uFib ν U ω s : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) := h1
        filter_upwards [coeFn_uLift h3', h1', h2] with e e1 e2 e3
        rw [← e2]
        refine e1.trans (congrArg (WithLp.toLp 2) (funext fun k => ?_))
        obtain rfl : k = 0 := Subsingleton.elim _ _
        rw [jumpProc_of_mem hsT] at e3
        exact e3
      have h5 : (2 : ℝ) • uFib ν U ω s = lacunary T s • H₀ := by
        rw [two_smul]
        exact eq_sub_iff_add_eq.mp h4
      rw [mul_smul, ← h5, smul_smul]
      norm_num
    have hS : MeasurableSet {q : Ω × ℝ | uFib ν U q.1 q.2 = (1 / 2 * lacunary T q.2) • H₀} :=
      StronglyMeasurable.measurableSet_eq_fun
        (stronglyMeasurable_uFib_of_tuple h.toPaperWeakTuple)
        (((continuous_const.mul (continuous_lacunary T)).smul
          continuous_const).stronglyMeasurable.comp_measurable measurable_snd)
    exact (Measure.ae_prod_iff_ae_ae hS).2 ((Measure.ae_ae_comm
      (p := fun s ω => uFib ν U ω s = (1 / 2 * lacunary T s) • H₀)
      (hS.preimage measurable_swap)).1 key)

/-- **The cell defect of `U` on dyadic grids**: with `τ = T 2^{−j}`,
`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} ‖U_s − Ǔ_i‖² ds ≥ ⅛ ‖H₀‖² T^{1/2} τ^{1/2}`. -/
theorem SolutionS.le_cellDefect_rough (𝒲 : D.CrossWitness ℱ) (hT : 0 < T)
    (h : SolutionS D ℱ hℱW hℱN T (roughCoeffs ν T σ₀ H₀) ξ₀ X Y Z U γ) (j : ℕ) :
    ENNReal.ofReal (‖H₀‖ ^ 2 * T ^ (1 / 2 : ℝ) * (T / 2 ^ j) ^ (1 / 2 : ℝ) / 8)
      ≤ cellDefect ℱ P T (2 ^ j) (uFib ν U) := by
  have hUm := stronglyMeasurable_uFib_of_tuple h.toPaperWeakTuple
  have hae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      uFib ν U ω s = (1 / 2 * lacunary T s) • H₀ :=
    Measure.ae_ae_of_ae_prod (h.rough_integrands_eq 𝒲 hT).2
  have e : ‖H₀‖ ^ 2 * T ^ (1 / 2 : ℝ) * (T / 2 ^ j) ^ (1 / 2 : ℝ) / 8
      = ‖(1 / 2 : ℝ) • H₀‖ ^ 2 * (T / 2 * lacRatio ^ (2 * j)) := by
    rw [half_mul_lacRatio_pow hT, norm_smul]
    norm_num
    ring
  rw [e, cellDefect, ← lintegral_finsetSum' _ fun i _ => ((measurable_cellDefect_integrand hUm _
    _).lintegral_prod_right').aemeasurable]
  calc ENNReal.ofReal (‖(1 / 2 : ℝ) • H₀‖ ^ 2 * (T / 2 * lacRatio ^ (2 * j)))
      = ∫⁻ _ω, ENNReal.ofReal (‖(1 / 2 : ℝ) • H₀‖ ^ 2 * (T / 2 * lacRatio ^ (2 * j))) ∂P := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ω hω
        refine (le_sum_lintegral_lacunary_cells hT j ((1 / 2 : ℝ) • H₀) fun i =>
          cellAvg ℱ P (uFib ν U) (gridPt T (2 ^ j) i) (gridPt T (2 ^ j) (i + 1)) ω).trans
          (le_of_eq (Finset.sum_congr rfl fun i hi => lintegral_congr_ae ?_))
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Icc_gridPt_subset hT.le (Finset.mem_range.mp hi)) hω] with s hs
        rw [hs, smul_smul, mul_comm (lacunary T s)]

/-- **The path-regularity modulus on dyadic grids**: with `τ = T 2^{−j}`,
`Reg(τ) ≥ ⅛ ‖H₀‖² T^{1/2} τ^{1/2}`. -/
theorem SolutionS.le_reg_rough (𝒲 : D.CrossWitness ℱ) (hT : 0 < T)
    (h : SolutionS D ℱ hℱW hℱN T (roughCoeffs ν T σ₀ H₀) ξ₀ X Y Z U γ) (j : ℕ) :
    ENNReal.ofReal (‖H₀‖ ^ 2 * T ^ (1 / 2 : ℝ) * (T / 2 ^ j) ^ (1 / 2 : ℝ) / 8)
      ≤ reg ℱ P ν T (2 ^ j) X Y Z U := by
  refine (h.le_cellDefect_rough 𝒲 hT j).trans ?_
  rw [reg, regIntegrand_eq h.toPaperWeakTuple]
  exact le_add_self.trans le_add_self

/-- **`Reg(τ)` is not `O(τ)`** for `H₀ ≠ 0`. -/
theorem SolutionS.not_reg_rough_le (𝒲 : D.CrossWitness ℱ) (hT : 0 < T) (hH : H₀ ≠ 0)
    (h : SolutionS D ℱ hℱW hℱN T (roughCoeffs ν T σ₀ H₀) ξ₀ X Y Z U γ) :
    ¬ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ N : ℕ, 0 < N →
      reg ℱ P ν T N X Y Z U ≤ C * ENNReal.ofReal (T / N) := by
  rintro ⟨C, hC, hreg⟩
  have hn : 0 < ‖H₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hH) 2
  obtain ⟨j, -, hj⟩ := exists_lacRatio_pow_gt (8 * C.toReal / ‖H₀‖ ^ 2) 0
  have h1 := (h.le_reg_rough 𝒲 hT j).trans (hreg (2 ^ j) (by positivity))
  rw [← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have e : ‖H₀‖ ^ 2 * T ^ (1 / 2 : ℝ) * (T / 2 ^ j) ^ (1 / 2 : ℝ) / 8
      = T * (‖H₀‖ ^ 2 * lacRatio ^ (2 * j) / 8) := by
    linear_combination (-(‖H₀‖ ^ 2) / 4) * half_mul_lacRatio_pow hT j
  rw [e, Nat.cast_pow, Nat.cast_ofNat, show C.toReal * (T / 2 ^ j) = T * (C.toReal / 2 ^ j) by
    ring] at h1
  have h2 := le_of_mul_le_mul_left h1 hT
  rw [show 8 * C.toReal / ‖H₀‖ ^ 2 / 2 ^ j = 8 * (C.toReal / 2 ^ j) / ‖H₀‖ ^ 2 by ring,
    div_lt_iff₀ hn] at hj
  linarith

end APosteriori
