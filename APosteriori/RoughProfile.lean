/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.LacunaryProfile
import APosteriori.NonlinearTerminal
import APosteriori.TimeModulusExamples

/-!
# A scalar linear system with a time-rough jump profile

For a diffusion floor `σ₀`, a jump profile `H₀ ∈ L²(ν; ℝ)` and the lacunary function
`a(t) = ∑_{k ≥ 0} 2^{−k/4} cos(2π 2^k t / T)`, the scalar system `n = m = 1` has, at
`θ = (x, y, z, u)`,

`b = −y`, `σ = σ₀ − z`, `h(t) = a(t) H₀ − u`, `f = x`, `g = x`.

It satisfies the assumptions of the well-posedness theorem with `G = 1` and
`α = β₁ = β₂ = 1`. Its coefficient time modulus is
`ω(τ) = ‖H₀‖ sup_{|t − s| ≤ τ} |a(t) − a(s)|`, which is `O(τ^{1/4})` and, for `H₀ ≠ 0`, not
`O(τ^{1/2})`.

## Main definitions

* `roughCoeffs` — the coefficients of the system.

## Main statements

* `Spec.rough_assumptions` — the joint Borel measurability and Assumptions 2.2, 2.3 and 2.5.
* `Spec.exists_solutionSEnl_rough` — existence of a solution.
* `timeModulus_rough` — the formula for `ω(τ)`.
* `exists_timeModulus_rough_le`, `coeffTimeRegular_rough` — `ω(τ) ≤ K τ^{1/4}`.
* `not_timeModulus_rough_le_sqrt` — `ω(τ)` is not `O(τ^{1/2})`.
-/

open MeasureTheory Filter ProbabilityTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence
open scoped NNReal ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) {d : ℕ} (T : ℝ)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)) (H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)

/-- **The scalar linear system with the jump profile `a(t) H₀`**, `a` the lacunary function on
`[0, T]`: for `θ = (x, y, z, u)`, `b = −y`, `σ = σ₀ − z`, `h(t) = a(t) H₀ − u`, `f = x` and
`g = x`. -/
noncomputable def roughCoeffs : Coeffs ν 1 1 d where
  b _ θ _ := -θ.2.1
  σ _ θ _ := σ₀ - θ.2.2.1
  h t θ _ := lacunary T t • H₀ - θ.2.2.2
  f _ θ _ := θ.1
  g x _ := x

variable {ν T σ₀ H₀}

/-! ### The Lipschitz and monotonicity conditions -/

/-- The increments of the interior coefficients at a fixed time are those of the scalar feedback
system with `κ = 1`. -/
theorem diagDiff_rough (t : ℝ) (θ θ' : TupleH ν 1 1 d) (μ μ' : P2 (TupleH ν 1 1 d)) :
    diagDiff (roughCoeffs ν T σ₀ H₀) t θ θ' μ μ'
      = diagDiff (nlTermCoeffs ν 1 id σ₀ (lacunary T t • H₀)) t θ θ' μ μ' := by
  simp [diagDiff, roughCoeffs, nlTermCoeffs]

/-- **Assumption 2.3, interior, pointwise**, with the constant `1`. -/
theorem lipschitzCoefficients_rough :
    LipschitzCoefficients 1
      (w2H (HX := EuclideanSpace ℝ (Fin 1)) (HY := EuclideanSpace ℝ (Fin 1))
        (HZY := EuclideanSpace ℝ (Fin 1 × Fin d)) (HUY := Lp (EuclideanSpace ℝ (Fin 1)) 2 ν))
      (roughCoeffs ν T σ₀ H₀).b (roughCoeffs ν T σ₀ H₀).σ
      (roughCoeffs ν T σ₀ H₀).h (roughCoeffs ν T σ₀ H₀).f := by
  intro t θ θ' μ μ'
  have h := lipschitzCoefficients_nlTerm (ν := ν) (g := id) (σ₀ := σ₀)
    (h₀ := lacunary T t • H₀) one_pos t θ θ' μ μ'
  simpa [nlTermCoeffs, roughCoeffs, nlTermLip] using h

/-- **Assumption 2.3, terminal, pointwise**, with the constant `1`. -/
theorem lipschitzTerminalP2_rough : LipschitzTerminalP2 1 (roughCoeffs ν T σ₀ H₀).g := by
  intro x x' ρ ρ'
  simp only [roughCoeffs, one_mul]
  exact le_add_of_nonneg_right (w2P_nonneg _ _)

/-- **The interior pairing at `G = 1`** is the dissipation with `β₁ = β₂ = 1`. -/
theorem interiorPairing_rough (t : ℝ) (θ θ' : TupleH ν 1 1 d) (μ μ' : P2 (TupleH ν 1 1 d)) :
    interiorPairing (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν)
        (diagDiff (roughCoeffs ν T σ₀ H₀) t θ θ' μ μ')
      = dissipation (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν) 1 1
        (diagDiff (roughCoeffs ν T σ₀ H₀) t θ θ' μ μ') := by
  have h := interiorPairing_nlTerm (ν := ν) (κ := 1) (g := id) (σ₀ := σ₀)
    (h₀ := lacunary T t • H₀) t θ θ' μ μ'
  rwa [inv_one, ← diagDiff_rough] at h

/-- The constants `α = β₁ = β₂ = 1` are admissible at `n = m = 1`. -/
theorem constants_rough : Constants 1 1 1 1 1 :=
  Constants.square zero_le_one zero_le_one zero_le_one (by norm_num) (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **Assumption 2.5, terminal, with `G = 1` and `α = 1`**, with equality. -/
theorem terminalMonotone_rough :
    TerminalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (roughCoeffs ν T σ₀ H₀).g := by
  intro ξ ξ' _ _ _ _
  simp only [GX_one, ContinuousLinearMap.id_apply, one_mul, roughCoeffs,
    real_inner_self_eq_norm_sq]
  exact le_rfl

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **Assumption 2.2, origin values**: `t ↦ a(t) H₀` is bounded on `[0, T]`. -/
theorem coeffOrigin_rough : CoeffOrigin T (roughCoeffs ν T σ₀ H₀) := by
  have hc : Continuous fun t => lacunary T t • H₀ :=
    (continuous_lacunary T).smul continuous_const
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T) hc.continuousOn
  have hh : MemLp (fun t => lacunary T t • H₀) 2 (volume.restrict (Set.Icc 0 T)) :=
    MemLp.of_bound hc.stronglyMeasurable.aestronglyMeasurable B
      ((ae_restrict_mem measurableSet_Icc).mono hB)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [roughCoeffs]
  · simpa [roughCoeffs] using memLp_const σ₀
  · simpa [roughCoeffs] using hh
  · simp [roughCoeffs]

/-- **The joint Borel measurability of §2.2**: the coefficients are continuous. -/
theorem coeffBorelW2_rough : CoeffBorelW2 T (roughCoeffs ν T σ₀ H₀) := by
  set S := Set.Icc (0 : ℝ) T × TupleH ν 1 1 d × TupleP2WH ν 1 1 d
  have hθ : Continuous fun p : S => p.2.1 := continuous_fst.comp continuous_snd
  have ha : Continuous fun p : S => lacunary T p.1 :=
    (continuous_lacunary T).comp (continuous_subtype_val.comp continuous_fst)
  exact
    { b_meas := hθ.snd.fst.neg.borel_measurable
      σ_meas := (continuous_const.sub hθ.snd.snd.fst).borel_measurable
      h_meas := ((ha.smul continuous_const).sub hθ.snd.snd.snd).borel_measurable
      f_meas := hθ.fst.borel_measurable }

namespace Spec
open MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged

/-- **The assumptions of the well-posedness theorem hold for the system with the profile
`a(t) H₀`** and an initial datum `ξ₀ ∈ L²(ℱ₀)`: the joint Borel measurability of §2.2,
Assumption 2.2, Assumption 2.3 with `L = 1`, and Assumption 2.5 with `G = 1` and
`α = β₁ = β₂ = 1`. -/
theorem rough_assumptions {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)}
    (hξm : StronglyMeasurable[ℱ 0] ξ₀) (hξ : MemLp ξ₀ 2 P) :
    JointBorel T (roughCoeffs ν T σ₀ H₀)
      ∧ Assumption22 ℱ P T (roughCoeffs ν T σ₀ H₀) ξ₀
      ∧ Assumption23 ℱ P T 1 (roughCoeffs ν T σ₀ H₀)
      ∧ Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 (roughCoeffs ν T σ₀ H₀) := by
  have hg : Continuous fun p : EuclideanSpace ℝ (Fin 1) × P2W (EuclideanSpace ℝ (Fin 1)) =>
      (roughCoeffs ν T σ₀ H₀).g p.1 p.2.toP2 := continuous_fst
  have hJ : JointBorel T (roughCoeffs ν T σ₀ H₀) :=
    jointBorel_iff.mpr ⟨coeffBorelW2_rough, hg.borel_measurable⟩
  have h23 : Assumption23 ℱ P T 1 (roughCoeffs ν T σ₀ H₀) :=
    assumption23_iff.mpr ⟨zero_le_one,
      Eventually.of_forall fun t Θ Θ' _ _ _ _ => Eventually.of_forall fun ω =>
        lipschitzCoefficients_rough t (Θ ω) (Θ' ω) _ _,
      terminalLipschitz_of_lipschitzTerminalP2 lipschitzTerminalP2_rough⟩
  exact ⟨hJ, ⟨hξm, hξ, originValues_iff_coeffOrigin.mpr coeffOrigin_rough⟩, h23,
    Assumption25.of_monotone hJ h23 constants_rough
      (Eventually.of_forall fun t Θ Θ' _ _ _ _ => le_of_eq (integral_congr_ae
        (Eventually.of_forall fun ω => by simp only [interiorPairing_rough])))
      terminalMonotone_rough⟩

end Spec

section Existence

open MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged

universe u v w

/-- **Existence for the system with the profile `a(t) H₀`** in the class `𝒮`, over
`enlJoint 𝒢₀ D h𝒢₀` with `d ≥ 1` and `T > 0`, for every initial datum in `L²(ℱ₀)`. -/
theorem Spec.exists_solutionSEnl_rough {Ω : Type u} {𝒢₀ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)} {H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hd : 0 < d) {T : ℝ} (hT : 0 < T)
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)}
    (hξm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀) (hξ : MemLp ξ₀ 2 P) :
    ∃ (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin d → ℝ)
      (U : Fin 1 → ℝ → Ω → E → ℝ) (γ : Fin 1 → ℝ → Ω → E → ℝ),
      SolutionSEnl D h𝒢₀ hind₀ T (roughCoeffs ν T σ₀ H₀) (fun i ω => ξ₀ ω i) X Y Z U γ := by
  obtain ⟨hJ, h22, h23, h25⟩ := Spec.rough_assumptions (T := T) (σ₀ := σ₀) (H₀ := H₀)
    (ℱ := enlJoint 𝒢₀ D h𝒢₀) (P := P) hξm hξ
  exact (Spec.exists_solutionSEnl_unique_of_assumptions D h𝒢₀ hind₀ hd hT hJ h22 h23
    (by rw [Matrix.rank_one, Fintype.card_fin, min_self]) h25).1

end Existence

/-! ### The coefficient time modulus -/

/-- The growth weight at the origin and the Dirac mass there is `1`. -/
theorem growthWeight_zero_dirac :
    growthWeight (0 : TupleH ν 1 1 d) (P2.dirac 0) = 1 := by
  have h : ‖toL2 (0 : TupleH ν 1 1 d)‖ = 0 := by
    have h := norm_toL2_le (0 : TupleH ν 1 1 d)
    rw [norm_zero, mul_zero] at h
    exact le_antisymm h (norm_nonneg _)
  have h' : w2H (P2.dirac (0 : TupleH ν 1 1 d)) (P2.dirac 0) = 0 := w2_self _
  rw [growthWeight, h, h', add_zero, add_zero]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The time increments of the jump coefficient. -/
theorem norm_rough_h_sub (t s : ℝ) (θ : TupleH ν 1 1 d) (μ : P2 (TupleH ν 1 1 d)) :
    ‖(roughCoeffs ν T σ₀ H₀).h t θ μ - (roughCoeffs ν T σ₀ H₀).h s θ μ‖
      = ‖H₀‖ * |lacunary T t - lacunary T s| := by
  simp only [roughCoeffs]
  rw [sub_sub_sub_cancel_right, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]

/-- **The coefficient time modulus** is `ω(τ) = ‖H₀‖ sup_{|t − s| ≤ τ} |a(t) − a(s)|`, over
`s, t ∈ [0, T]`. -/
theorem timeModulus_rough (τ : ℝ) :
    timeModulus T (roughCoeffs ν T σ₀ H₀) τ
      = ⨆ (t ∈ Set.Icc (0 : ℝ) T) (s ∈ Set.Icc (0 : ℝ) T) (_ : |t - s| ≤ τ),
        ENNReal.ofReal (‖H₀‖ * |lacunary T t - lacunary T s|) := by
  refine le_antisymm (timeModulus_le ?_ ?_ ?_ ?_) ?_
  · refine iSup₂_le fun t _ => iSup₂_le fun s _ => iSup_le fun _ => iSup₂_le fun θ μ => ?_
    simp [roughCoeffs]
  · refine iSup₂_le fun t _ => iSup₂_le fun s _ => iSup_le fun _ => iSup₂_le fun θ μ => ?_
    simp [roughCoeffs]
  · refine iSup₂_le fun t ht => iSup₂_le fun s hs => iSup_le fun hts => iSup₂_le fun θ μ => ?_
    refine le_trans ?_ (le_iSup₂_of_le t ht (le_iSup₂_of_le s hs (le_iSup_of_le hts le_rfl)))
    rw [norm_rough_h_sub]
    exact ENNReal.ofReal_le_ofReal (div_le_self (by positivity) (one_le_growthWeight θ μ))
  · refine iSup₂_le fun t _ => iSup₂_le fun s _ => iSup_le fun _ => iSup₂_le fun θ μ => ?_
    simp [roughCoeffs]
  · refine le_trans ?_ coeffModulus_le_timeModulus_h
    refine iSup₂_le fun t ht => iSup₂_le fun s hs => iSup_le fun hts => ?_
    have h := le_coeffModulus (ψ := (roughCoeffs ν T σ₀ H₀).h) ht hs hts 0 (P2.dirac 0)
    rwa [norm_rough_h_sub, growthWeight_zero_dirac, div_one] at h

/-- The coefficients are growth-weighted Hölder continuous in time of exponent `1/4`. -/
theorem exists_growthHolder_rough (hT : 0 < T) :
    ∃ K, 0 ≤ K ∧ GrowthHolder T (1 / 4) K (roughCoeffs ν T σ₀ H₀).b
      ∧ GrowthHolder T (1 / 4) K (roughCoeffs ν T σ₀ H₀).σ
      ∧ GrowthHolder T (1 / 4) K (roughCoeffs ν T σ₀ H₀).h
      ∧ GrowthHolder T (1 / 4) K (roughCoeffs ν T σ₀ H₀).f := by
  obtain ⟨K, hK, h⟩ := exists_lacunary_holder hT
  have hKH : 0 ≤ ‖H₀‖ * K := by positivity
  have hpos : ∀ (t s : ℝ) (θ : TupleH ν 1 1 d) (μ : P2 (TupleH ν 1 1 d)),
      0 ≤ ‖H₀‖ * K * |t - s| ^ (1 / 4 : ℝ) * growthWeight θ μ := fun t s θ μ =>
    mul_nonneg (by positivity) (growthWeight_pos θ μ).le
  refine ⟨‖H₀‖ * K, hKH, ?_, ?_, ?_, ?_⟩
  · intro t _ s _ θ μ
    simpa [roughCoeffs] using hpos t s θ μ
  · intro t _ s _ θ μ
    simpa [roughCoeffs] using hpos t s θ μ
  · intro t _ s _ θ μ
    rw [norm_rough_h_sub]
    calc ‖H₀‖ * |lacunary T t - lacunary T s|
        ≤ ‖H₀‖ * (K * |t - s| ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h s t) (norm_nonneg _)
      _ = ‖H₀‖ * K * |t - s| ^ (1 / 4 : ℝ) := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_growthWeight θ μ)
  · intro t _ s _ θ μ
    simpa [roughCoeffs] using hpos t s θ μ

/-- **`ω(τ) = O(τ^{1/4})`.** -/
theorem exists_timeModulus_rough_le (hT : 0 < T) :
    ∃ K, 0 ≤ K ∧ ∀ τ, timeModulus T (roughCoeffs ν T σ₀ H₀) τ
      ≤ ENNReal.ofReal (K * τ ^ (1 / 4 : ℝ)) := by
  obtain ⟨K, hK, hb, hσ, hh, hf⟩ := exists_growthHolder_rough (ν := ν) (σ₀ := σ₀) (H₀ := H₀) hT
  exact ⟨K, hK, fun τ => timeModulus_le_of_growthHolder hK (by norm_num) hb hσ hh hf⟩

/-- **Assumption 5.4**: `ω(τ) → 0` as `τ → 0⁺`. -/
theorem coeffTimeRegular_rough (hT : 0 < T) : CoeffTimeRegular T (roughCoeffs ν T σ₀ H₀) := by
  obtain ⟨K, hK, hb, hσ, hh, hf⟩ := exists_growthHolder_rough (ν := ν) (σ₀ := σ₀) (H₀ := H₀) hT
  exact coeffTimeRegular_of_growthHolder hK (by norm_num) hb hσ hh hf

/-- **`ω(τ)` is not `O(τ^{1/2})`** as `τ → 0⁺`, for `H₀ ≠ 0`. -/
theorem not_timeModulus_rough_le_sqrt (hT : 0 < T) (hH : H₀ ≠ 0) :
    ¬ ∃ K τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ < τ₀ →
      timeModulus T (roughCoeffs ν T σ₀ H₀) τ ≤ ENNReal.ofReal (K * τ ^ (1 / 2 : ℝ)) := by
  rintro ⟨K, τ₀, hτ₀, h⟩
  have hn : 0 < ‖H₀‖ := norm_pos_iff.mpr hH
  refine not_lacunary_half_holder hT (K := |K| / ‖H₀‖) hτ₀ fun τ h0 h1 t ht s hs hts => ?_
  have h2 := h τ h0 h1
  rw [timeModulus_rough] at h2
  have h3 := (le_iSup₂_of_le t ht (le_iSup₂_of_le s hs (le_iSup_of_le hts le_rfl))).trans
    (h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self K)
      (by positivity))))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  linarith

end APosteriori
