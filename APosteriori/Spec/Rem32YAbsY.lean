/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkContRate
import APosteriori.Spec.NotConvention31

/-!
# Convention 3.1: the `dt`-a.e. conditions do not reach the grid

Take the linear benchmark of §6.1.1 of the a-posteriori paper with `m = n = 1`, `G = 1`,

`b = ā 𝔼X − β₁ y`, `σ = σ₀ − β₁ z`, `h = h₀ − β₁ u`, `f = β₂ x + c̄ 𝔼X`, `g = x + Ḡ 𝔼X`,

and replace its drift at the single time `T/2` by `b(T/2, θ, μ) + y |y|`. The time `T/2` is
Lebesgue-null, so the continuous-time model is unchanged: the modified coefficients satisfy
the joint Borel measurability of §2.2, Assumption 2.2 for every `ξ₀ ∈ L²(Ω, ℱ₀; ℝ)`, and Assumptions
2.3, 2.5 and C.1 with exactly the constants with which the benchmark satisfies them; in particular
with the data of `bench_assumptionsB` under the hypotheses of Remark D.1.

For every even number `N = 2k ≥ 2` of steps, `T/2` is the node `t_k`, and there the interior
conditions fail for all constants: at the deterministic inputs `(0, r, 0, 0)` and `0`, with
their Dirac laws, `δb = r² − β₁ r` against `|δY| + W₂(μ, μ') = 2r`, and the interior pairing is
`r³ − β₁ r²`. So the interior bound of Assumption 2.3 fails at `t_k` for every `L`, the
interior inequality of Assumption 2.5 fails there with `G = 1` for all `β₁', β₂'`, and Convention
3.1 fails on the grid for every coupling matrix and all constants, while the benchmark itself
satisfies it on every grid. Assumption 5.4 fails as well.

The example, which the manuscript does not print, shows only that the `dt`-a.e. assumptions do
not imply the nodewise ones (Convention 3.1); it says nothing about a scheme formed from such a
representative.

## Main definitions

* `yAbsYPerturbAt` — the perturbation adding `1_{t = T/2} y |y|` to the drift.
* `benchYAbsYCoeffs` — the scalar benchmark with `y |y|` added to the drift at `T/2`.

## Main statements

* `benchYAbsYCoeffs_of_ne` — off `T/2` the coefficients are those of the benchmark.
* `assumption23_benchYAbsY_iff`, `assumption25_benchYAbsY_iff`, `assumptionC1_benchYAbsY_iff` —
  Assumptions 2.3, 2.5 and C.1 hold for the modified coefficients exactly when they hold for the
  benchmark, with the same constants.
* `not_lipInteriorAt_benchYAbsY_half`, `not_mono27At_benchYAbsY_half` — the interior conditions
  fail at `T/2` for all constants.
* `benchYAbsY_fails_convention31` — Convention 3.1: the bundle.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law Matrix

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
        APosteriori.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec

/-! ### The system -/

section Coefficients

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {d : ℕ}

/-- The perturbation adding `y |y|` to the drift at the time `T/2`:
`p_b(t, θ, μ) = 1_{t = T/2} y |y|`, `p_σ = p_h = p_f = 0`, `p_g = 0`. -/
noncomputable def yAbsYPerturbAt (T : ℝ) : Coeffs ν 1 1 d where
  b t θ _ := if t = T / 2 then WithLp.toLp 2 fun _ => θ.2.1 0 * |θ.2.1 0| else 0
  σ _ _ _ := 0
  h _ _ _ := 0
  f _ _ _ := 0
  g _ _ := 0

/-- The linear benchmark at `m = n = 1`, `G = 1`, with `y |y|` added to the drift at the time
`T/2`: `b = ā 𝔼X − β₁ y + 1_{t = T/2} y |y|`, `σ = σ₀ − β₁ z`, `h = h₀ − β₁ u`,
`f = β₂ x + c̄ 𝔼X`, `g = x + Ḡ 𝔼X`. -/
noncomputable def benchYAbsYCoeffs (T abar cbar Gbar β₁ β₂ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) :
    Coeffs ν 1 1 d :=
  (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀).perturb
    (yAbsYPerturbAt T)

variable {T abar cbar Gbar β₁ β₂ t : ℝ} {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}

/-- **Off the time `T/2` the coefficients are those of the benchmark.** -/
theorem benchYAbsYCoeffs_of_ne (ht : t ≠ T / 2) (θ : TupleH ν 1 1 d)
    (μ : P2 (TupleH ν 1 1 d)) :
    (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀).b t θ μ
        = (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀).b t θ μ
      ∧ (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ μ
        = (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ μ
      ∧ (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ μ
        = (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ μ
      ∧ (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀).f t θ μ
        = (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀).f t θ μ := by
  simp only [benchYAbsYCoeffs, Coeffs.perturb, yAbsYPerturbAt, if_neg ht, add_zero, and_self]

/-- **Assumption C.1 holds for the modified coefficients exactly when it holds for the
benchmark**, with the same constant: the added term does not depend on the law. -/
theorem assumptionC1_benchYAbsY_iff {Lμ : ℝ} :
    AssumptionC1 T Lμ (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀)
      ↔ AssumptionC1 T Lμ
        (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) := by
  constructor
  · rintro ⟨⟨hb, hσ, hh, hf⟩, hg⟩
    refine ⟨⟨fun t ht θ μ ϱ => ?_, fun t ht θ μ ϱ => ?_, fun t ht θ μ ϱ => ?_,
      fun t ht θ μ ϱ => ?_⟩, hg⟩
    · simpa only [benchYAbsYCoeffs, Coeffs.perturb, yAbsYPerturbAt, add_sub_add_right_eq_sub]
        using hb t ht θ μ ϱ
    · simpa only [benchYAbsYCoeffs, Coeffs.perturb, yAbsYPerturbAt, add_zero] using hσ t ht θ μ ϱ
    · simpa only [benchYAbsYCoeffs, Coeffs.perturb, yAbsYPerturbAt, add_zero] using hh t ht θ μ ϱ
    · simpa only [benchYAbsYCoeffs, Coeffs.perturb, yAbsYPerturbAt, add_zero] using hf t ht θ μ ϱ
  · rintro ⟨⟨hb, hσ, hh, hf⟩, hg⟩
    refine ⟨⟨fun t ht θ μ ϱ => ?_, fun t ht θ μ ϱ => ?_, fun t ht θ μ ϱ => ?_,
      fun t ht θ μ ϱ => ?_⟩, hg⟩
    · simpa only [benchYAbsYCoeffs, Coeffs.perturb, yAbsYPerturbAt, add_sub_add_right_eq_sub]
        using hb t ht θ μ ϱ
    · simpa only [benchYAbsYCoeffs, Coeffs.perturb, yAbsYPerturbAt, add_zero] using hσ t ht θ μ ϱ
    · simpa only [benchYAbsYCoeffs, Coeffs.perturb, yAbsYPerturbAt, add_zero] using hh t ht θ μ ϱ
    · simpa only [benchYAbsYCoeffs, Coeffs.perturb, yAbsYPerturbAt, add_zero] using hf t ht θ μ ϱ

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- `CoeffBorelW2` for the perturbation at one time: `{T/2}` is closed and `y ↦ y |y|`
continuous. -/
theorem coeffBorelW2_yAbsYPerturbAt (T : ℝ) :
    CoeffBorelW2 T (yAbsYPerturbAt (ν := ν) (d := d) T) where
  b_meas := by
    have hc : Measurable[borel (Set.Icc (0 : ℝ) T × TupleH ν 1 1 d × TupleP2WH ν 1 1 d),
        borel (EuclideanSpace ℝ (Fin 1))]
        fun p : Set.Icc (0 : ℝ) T × TupleH ν 1 1 d × TupleP2WH ν 1 1 d =>
          (WithLp.toLp 2 fun _ : Fin 1 => p.2.1.2.1 0 * |p.2.1.2.1 0| :
            EuclideanSpace ℝ (Fin 1)) :=
      Continuous.borel_measurable (by fun_prop)
    rw [← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin 1)),
      ← BorelSpace.measurable_eq (α := Set.Icc (0 : ℝ) T × TupleH ν 1 1 d × TupleP2WH ν 1 1 d)]
      at hc ⊢
    exact Measurable.ite ((measurableSet_singleton (T / 2)).preimage
      (measurable_subtype_coe.comp measurable_fst)) hc measurable_const
  σ_meas := measurable_const
  h_meas := measurable_const
  f_meas := measurable_const

/-- **The joint Borel measurability of §2.2 for the modified coefficients.** -/
theorem jointBorel_benchYAbsY (T : ℝ) :
    JointBorel T (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀) :=
  jointBorel_iff.mpr ⟨(APosteriori.coeffBorelW2_bench T).perturb
      (coeffBorelW2_yAbsYPerturbAt T), (jointBorel_bench (ν := ν) (d := d)
        (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (abar := abar) (cbar := cbar) (Gbar := Gbar)
        (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) T).g_meas⟩

end Coefficients

/-! ### The `dt`-a.e. assumptions are those of the benchmark -/

section Holds

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
  {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

omit [IsProbabilityMeasure P] in
/-- **Assumption 2.2 for the modified coefficients**, for every `ξ₀ ∈ L²(Ω, ℱ₀; ℝ)`: the added
term vanishes at the origin. -/
theorem assumption22_benchYAbsY {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)}
    (hξ₀ : StronglyMeasurable[ℱ 0] ξ₀) (hξ₀2 : MemLp ξ₀ 2 P) :
    Assumption22 ℱ P T (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀ := by
  have hb : (fun t => (yAbsYPerturbAt (ν := ν) (d := d) T).b t 0 (P2.dirac 0)) = fun _ => 0 := by
    funext t
    by_cases ht : t = T / 2
    · simp only [yAbsYPerturbAt, if_pos ht, Prod.snd_zero, Prod.fst_zero, PiLp.zero_apply,
        abs_zero, mul_zero]
      rfl
    · simp only [yAbsYPerturbAt, if_neg ht]
  have hp : CoeffOrigin T (yAbsYPerturbAt (ν := ν) (d := d) T) :=
    ⟨by rw [hb]; exact memLp_const 0, memLp_const 0, memLp_const 0, memLp_const 0⟩
  exact ⟨hξ₀, hξ₀2, originValues_iff_coeffOrigin.mpr
    (coeffOrigin_perturb (APosteriori.coeffOrigin_bench T) hp)⟩

/-- **Assumption 2.3 holds for the modified coefficients exactly when it holds for the
benchmark**, with the same constant `L`: they differ only at the null time `T/2`. -/
theorem assumption23_benchYAbsY_iff {L : ℝ} :
    Assumption23 ℱ P T L (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀)
      ↔ Assumption23 ℱ P T L
        (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) := by
  have key : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      (LipInteriorAt ℱ P t L (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀)
        ↔ LipInteriorAt ℱ P t L
          (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀)) := by
    filter_upwards [ae_ne_half] with t hne
    exact lipInteriorAt_congr (fun θ μ => (benchYAbsYCoeffs_of_ne hne θ μ).1)
      (fun θ μ => (benchYAbsYCoeffs_of_ne hne θ μ).2.1)
      (fun θ μ => (benchYAbsYCoeffs_of_ne hne θ μ).2.2.1)
      (fun θ μ => (benchYAbsYCoeffs_of_ne hne θ μ).2.2.2)
  constructor
  · intro h
    refine ⟨h.nonneg, ?_, h.terminal⟩
    filter_upwards [h.interior, key] with t ht hk
    exact hk.mp ht
  · intro h
    refine ⟨h.nonneg, ?_, h.terminal⟩
    filter_upwards [h.interior, key] with t ht hk
    exact hk.mpr ht

/-- **Assumption 2.5 holds for the modified coefficients exactly when it holds for the
benchmark**, with the same coupling matrix and constants: they differ only at the null time
`T/2`. -/
theorem assumption25_benchYAbsY_iff {G : Matrix (Fin 1) (Fin 1) ℝ} {α β₁' β₂' : ℝ} :
    Assumption25 ℱ P T G α β₁' β₂' (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀)
      ↔ Assumption25 ℱ P T G α β₁' β₂'
        (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) := by
  have key : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      (Mono27At ℱ P t G β₁' β₂' (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀)
        ↔ Mono27At ℱ P t G β₁' β₂'
          (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀)) := by
    filter_upwards [ae_ne_half] with t hne
    exact mono27At_congr (fun θ μ => (benchYAbsYCoeffs_of_ne hne θ μ).1)
      (fun θ μ => (benchYAbsYCoeffs_of_ne hne θ μ).2.1)
      (fun θ μ => (benchYAbsYCoeffs_of_ne hne θ μ).2.2.1)
      (fun θ μ => (benchYAbsYCoeffs_of_ne hne θ μ).2.2.2)
  constructor
  · intro h
    refine ⟨h.terminal, ?_, h.constants⟩
    filter_upwards [h.interior, key] with t ht hk
    exact hk.mp ht
  · intro h
    refine ⟨h.terminal, ?_, h.constants⟩
    filter_upwards [h.interior, key] with t ht hk
    exact hk.mpr ht

end Holds

/-! ### The interior conditions fail at `T/2` -/

section Fails

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
  {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- The drift of the modified coefficients at `T/2` at `(0, y, 0, 0)` with its Dirac law is
`−β₁ y + y |y|`. -/
theorem benchYAbsY_b_half_dirac (y : EuclideanSpace ℝ (Fin 1)) :
    (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀).b (T / 2) (0, y, 0, 0)
        (P2.dirac (0, y, 0, 0))
      = WithLp.toLp 2 fun _ => -β₁ * y 0 + y 0 * |y 0| := by
  ext i
  fin_cases i
  simp [benchYAbsYCoeffs, Coeffs.perturb, benchCoeffs, yAbsYPerturbAt, tupleMean_dirac,
    APosteriori.kerPerpProj_one, GX_one]

/-- The drift of the modified coefficients at `T/2` at the origin with its Dirac law is `0`. -/
theorem benchYAbsY_b_half_zero :
    (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀).b (T / 2) 0 (P2.dirac 0) = 0 := by
  ext i
  fin_cases i
  simp [benchYAbsYCoeffs, Coeffs.perturb, benchCoeffs, yAbsYPerturbAt, tupleMean_dirac,
    APosteriori.kerPerpProj_one, GX_one]

/-- **The interior bound of Assumption 2.3 fails at `T/2` for every constant `L`**: at the
deterministic inputs `(0, r, 0, 0)` and `0`, `|δb| = r² − β₁ r` exceeds `2 L r` for
`r = 2|L| + |β₁| + 1`. -/
theorem not_lipInteriorAt_benchYAbsY_half (L : ℝ) :
    ¬ LipInteriorAt ℱ P (T / 2) L (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀) := by
  intro h
  set r : ℝ := 2 * |L| + |β₁| + 1 with hr
  have hr0 : 0 < r := by positivity
  set y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => r with hy
  have hy0 : y 0 = r := rfl
  have hyn : ‖y‖ = r := by rw [norm_fin_one, hy0, abs_of_pos hr0]
  have hn : ‖toL2 ((0, y, 0, 0) : TupleH ν 1 1 d)‖ = r := by
    have hsq := norm_toL2_sq ((0, y, 0, 0) : TupleH ν 1 1 d)
    simp only [channelSq, norm_zero, hyn] at hsq
    have := norm_nonneg (toL2 ((0, y, 0, 0) : TupleH ν 1 1 d))
    nlinarith
  have key := h.forall_dirac ((0, y, 0, 0) : TupleH ν 1 1 d) 0
  rw [benchYAbsY_b_half_dirac, benchYAbsY_b_half_zero] at key
  simp only [sub_zero, Prod.fst_zero, Prod.snd_zero, norm_zero, zero_add, hyn, hn] at key
  rw [norm_fin_one, hy0] at key
  have h1 := norm_nonneg ((benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀).σ (T / 2) (0, y, 0, 0)
    (P2.dirac (0, y, 0, 0)) - (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀).σ (T / 2) 0
      (P2.dirac 0))
  have h2 := norm_nonneg ((benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀).h (T / 2) (0, y, 0, 0)
    (P2.dirac (0, y, 0, 0)) - (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀).h (T / 2) 0
      (P2.dirac 0))
  have h3 := norm_nonneg ((benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀).f (T / 2) (0, y, 0, 0)
    (P2.dirac (0, y, 0, 0)) - (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀).f (T / 2) 0
      (P2.dirac 0))
  have hb : |(WithLp.toLp 2 fun _ : Fin 1 => -β₁ * r + r * |r| : EuclideanSpace ℝ (Fin 1)) 0|
      = r * (r - β₁) := by
    change abs (-β₁ * r + r * abs r) = r * (r - β₁)
    rw [abs_of_pos hr0]
    have : 0 ≤ r - β₁ := by rw [hr]; linarith [le_abs_self β₁, abs_nonneg L]
    rw [abs_of_nonneg (by nlinarith)]
    ring
  rw [hb] at key
  have hL : L * (r + r) ≤ |L| * (r + r) :=
    mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)
  have hβ : r - β₁ ≥ 2 * |L| + 1 := by rw [hr]; linarith [le_abs_self β₁]
  nlinarith

/-- **The interior inequality of Assumption 2.5 fails at `T/2` with `G = 1` for all constants
`β₁', β₂'`**: at the deterministic inputs `(0, r, 0, 0)` and `0` the pairing `r³ − β₁ r²` exceeds
`−β₁' r²` for `r = |β₁| + |β₁'| + 1`. -/
theorem not_mono27At_benchYAbsY_half (β₁' β₂' : ℝ) :
    ¬ Mono27At ℱ P (T / 2) (1 : Matrix (Fin 1) (Fin 1) ℝ) β₁' β₂'
      (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀) := by
  intro h
  set r : ℝ := |β₁| + |β₁'| + 1 with hr
  have hr0 : 0 < r := by positivity
  set y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => r with hy
  have hy0 : y 0 = r := rfl
  have hyn : ‖y‖ = r := by rw [norm_fin_one, hy0, abs_of_pos hr0]
  have hmono := (h (fun _ => ((0, y, 0, 0) : TupleH ν 1 1 d), lawP2 P fun _ => (0, y, 0, 0))
    (mk_mem_diagonalInputs stronglyMeasurable_const (memLp_const _))
    (fun _ => (0 : TupleH ν 1 1 d), lawP2 P fun _ => (0 : TupleH ν 1 1 d))
    (mk_mem_diagonalInputs stronglyMeasurable_const (memLp_const 0))).2
  simp only [lawP2_const, integral_const, probReal_univ, one_smul, pairing27, sub_self,
    sub_zero, Prod.fst_zero, Prod.snd_zero, map_zero, inner_zero_right, norm_zero,
    smul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, transpose_one, GX_one, ContinuousLinearMap.id_apply] at hmono
  rw [benchYAbsY_b_half_dirac, benchYAbsY_b_half_zero, sub_zero, inner_fin_one, hyn, hy0]
    at hmono
  change (-β₁ * r + r * |r|) * r ≤ -β₁' * r ^ 2 at hmono
  rw [abs_of_pos hr0] at hmono
  have hβ : r - β₁ + β₁' > 0 := by
    rw [hr]; linarith [le_abs_self β₁, neg_abs_le β₁']
  have hr2 : 0 < r ^ 2 := by positivity
  nlinarith [mul_pos hr2 hβ]

/-- **Convention 3.1 fails on every grid with an even number `2k ≥ 2` of steps** for the
modified coefficients, for every coupling matrix and all constants: the interior bound of
Assumption 2.3 fails at the node `t_k = T/2`. -/
theorem not_convention31_benchYAbsY {k : ℕ} (hk : 0 < k) (G : Matrix (Fin 1) (Fin 1) ℝ)
    (L β₁' β₂' : ℝ) :
    ¬ Convention31 ℱ P T (2 * k) G L β₁' β₂' (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀) := by
  intro h
  have h1 := h.lipschitz k (by omega)
  rw [gridPt_two_mul_self hk] at h1
  exact not_lipInteriorAt_benchYAbsY_half L h1

/-- **Convention 3.1: the `dt`-a.e. conditions do not reach the grid.** For the linear benchmark at
`m = n = 1`, `G = 1`, under the hypotheses of Remark D.1 (`β₁ > 0`, `β₂ ≥ 0`, `Ḡ ≥ 0`,
`ā² / 4 < (β₂ + c̄) β₁`), over any filtered probability space, at every horizon `T > 0` and for
every `ξ₀ ∈ L²(Ω, ℱ₀; ℝ)`, with `λ = benchFloor` and `L = max(benchLip, benchLipT)`: the
benchmark satisfies Convention 3.1 on every grid with `G = 1`, `L` and `min(β₁, λ), min(β₂, λ)`;
the coefficients with `y |y|` added to the drift at `T/2` satisfy the joint Borel measurability of
§2.2, Assumption 2.2, Assumption 2.3 with `L`, Assumption 2.5 with `G = 1`, `α = 1` and
`min(β₁, λ), min(β₂, λ)`, and Assumption C.1 with `L_μ = L`; for every `k ≥ 1`, at the node
`t_k = T/2` of the grid with `2k` steps the interior bound of Assumption 2.3 fails for every `L'`
and the interior inequality of Assumption 2.5 with `G = 1` fails for all `β₁', β₂'`, so Convention
3.1 fails there for every coupling matrix and all constants; and Assumption 5.4 fails. -/
theorem benchYAbsY_fails_convention31 (hT : 0 < T) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (hGbar : 0 ≤ Gbar) (hdet : abar ^ 2 / 4 < (β₂ + cbar) * β₁)
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)} (hξ₀ : StronglyMeasurable[ℱ 0] ξ₀)
    (hξ₀2 : MemLp ξ₀ 2 P) :
    let I : Matrix (Fin 1) (Fin 1) ℝ := 1
    let L := max (benchLip (d := d) ν I abar cbar β₁ β₂) (benchLipT I Gbar)
    let lam := benchFloor I abar cbar β₁ β₂
    (∀ N, Convention31 ℱ P T N I L (min β₁ lam) (min β₂ lam)
        (benchCoeffs ν I abar cbar Gbar β₁ β₂ σ₀ h₀))
      ∧ JointBorel T (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ Assumption22 ℱ P T (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀
      ∧ Assumption23 ℱ P T L (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ Assumption25 ℱ P T I 1 (min β₁ lam) (min β₂ lam)
          (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ AssumptionC1 T L (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ (∀ k : ℕ, 0 < k →
          (∀ L' : ℝ, ¬ LipInteriorAt ℱ P (gridPt T (2 * k) k) L'
            (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀))
          ∧ ∀ β₁' β₂' : ℝ, ¬ Mono27At ℱ P (gridPt T (2 * k) k) I β₁' β₂'
            (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀))
      ∧ (∀ k : ℕ, 0 < k → ∀ (G : Matrix (Fin 1) (Fin 1) ℝ) (L' β₁' β₂' : ℝ),
          ¬ Convention31 ℱ P T (2 * k) G L' β₁' β₂'
            (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀))
      ∧ ¬ CoeffTimeRegular T (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀) := by
  intro I L lam
  have hdet' : abar ^ 2 * (sMin I ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁ := by
    simpa only [I, APosteriori.sMin_one, one_pow, inv_one, mul_one] using hdet
  obtain ⟨-, -, h23, h25, hC31, -, hC1⟩ := bench_assumptionsB (ν := ν) (σ₀ := σ₀) (h₀ := h₀)
    (ℱ := ℱ) (P := P) hT MVFBSDEJ.WellPosedness.System.rank_one_eq_min hβ₁ hβ₂
        (fun h => absurd h (lt_irrefl 1)) hGbar hdet'
    (0 : EuclideanSpace ℝ (Fin 1))
  have hJ := jointBorel_benchYAbsY (abar := abar) (cbar := cbar) (Gbar := Gbar) (β₁ := β₁)
    (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) T
  have h23' := assumption23_benchYAbsY_iff.mpr h23
  have h25' := assumption25_benchYAbsY_iff.mpr h25
  refine ⟨hC31, hJ, assumption22_benchYAbsY hξ₀ hξ₀2, h23', h25',
    assumptionC1_benchYAbsY_iff.mpr hC1, fun k hk => ⟨fun L' => ?_, fun β₁' β₂' => ?_⟩,
    fun k hk G L' β₁' β₂' => not_convention31_benchYAbsY hk G L' β₁' β₂', fun hreg =>
      not_convention31_benchYAbsY one_pos I L _ _
        (convention31_of_assumptions hT hJ h23' h25' hreg (2 * 1))⟩
  · rw [gridPt_two_mul_self hk]
    exact not_lipInteriorAt_benchYAbsY_half L'
  · rw [gridPt_two_mul_self hk]
    exact not_mono27At_benchYAbsY_half β₁' β₂'

end Fails

end APosteriori.Spec
