/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8Sine
import APosteriori.BenchmarkSineIntegrand
import APosteriori.BenchmarkSineMass
import APosteriori.Acceptance.AppALinearBase

/-!
# The sine-terminal benchmark of §6.1.3: proofs

## Main statements

* `APosteriori.Acceptance.sec8_sine_monotonicity` — the positive terminal slope gives
  Assumption (A4) with `α = a − εk` and `β₁ = 0`.
* `APosteriori.Acceptance.sec8_sine_nonzero_M` — every exact discrete solution has a martingale
  of positive terminal energy.
* `APosteriori.Acceptance.sec8_sine_reference` — every exact discrete solution has the closed
  forms `Y = Ȳ`, `Z = Z̄` and `ΔM = ΔM̄`.
* `APosteriori.Acceptance.sec8_sine_printed_data` — at the printed data the noise is
  nondegenerate, Assumption (A4) holds with `α = 2/5`, `β₁ = 0`, `β₂ = 1/2`, and the martingale of
  every exact discrete solution has positive terminal energy.
* `APosteriori.Acceptance.sec8_sine_M_mass` — §7.1.1: at the printed data on the grid `N = 80`,
  every exact discrete solution with `X₀ ∼ N(0.3, 0.5²)` has `|E|M_N|² − 1.7 · 10⁻⁴| < 5 · 10⁻⁶`,
  and `sec8_sine_M_mass_hypotheses` — such a solution exists.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver

universe u v w

/-- §6.1.3, the monotonicity of the sine-terminal benchmark. -/
theorem sec8_sine_monotonicity : APosteriori.PaperSpec.sec8_sine_monotonicity.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ T β₂ a ε k σ₀ h₀ hε hk hα hβ₂
  refine ⟨fun x => ?_, Spec.sine_assumption25_of_nonneg hε hk hα hβ₂⟩
  nlinarith [Real.neg_one_le_cos (k * x), mul_nonneg hε hk]

/-- **The hypotheses of the monotonicity hold at the experiments' values** `a = 1`,
`ε = 3/10`, `k = 2`, `β₂ = 1/2`, with `α = a − εk = 2/5`. -/
theorem sec8_sine_monotonicity_hypotheses :
    (0 : ℝ) ≤ 3 / 10 ∧ (0 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 - 3 / 10 * 2 ∧ (0 : ℝ) < 1 / 2 := by
  norm_num

/-- §6.1.3, the martingale of the sine-terminal benchmark has positive terminal energy. -/
theorem sec8_sine_nonzero_M : APosteriori.PaperSpec.sec8_sine_nonzero_M.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T hT β₂ a ε k σ₀ h₀ N _ hτ Θ hε hk hnd hS hF
  refine HVecTuple.integral_M_last_sq_pos_of_sineCoeffs' hS hF hε hk ?_
  rcases hnd with h | h
  · exact Or.inl h
  · refine Or.inr fun hall => h ?_
    filter_upwards [hall, coeFn_lpCoord (0 : Fin 1) h₀] with e h1 h2
    rwa [h2] at h1

/-- Over a probability space carrying a Lévy driver with `d = 1` and `ν = δ₀`, with `𝒢₀ = ⊥` and
`T = 1`, at the printed `β₂ = 1/2`, `a = 1`, `ε = 3/10`, `k = 2`, `σ₀ = 2/5` and `h₀ = 3/10`, some
grid carries an exact discrete solution following the sine-terminal coefficients with initial
datum `0`. -/
private theorem exists_sine_printed_solution :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      Θ.IsScheme
      ∧ Θ.Follows (sineCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) 1 (3 / 10) 2
          (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (3 / 10)))) 1 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists.{0, 0} 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  have hα : (0 : ℝ) < 1 - |(3 / 10 : ℝ)| * |(2 : ℝ)| := by norm_num [abs_of_pos]
  have hβ₂ : (0 : ℝ) < 1 / 2 := by norm_num
  have hτ₀ := Spec.apostMesh_sine_pos (T := 1) zero_le_one hα hβ₂
    (max |(1 / 2 : ℝ)| (sineLipT 1 (3 / 10) 2))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (max |(1 / 2 : ℝ)| (sineLipT 1 (3 / 10) 2)) 1 (1 - |(3 / 10 : ℝ)| * |(2 : ℝ)|) 0 (1 / 2))
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hτ₀).trans hN
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs := ((one_div_lt hτ₀ hNpos).mp hN).le
  obtain ⟨Θ, hs, hf, -⟩ := Spec.wellPosed_two_sided_sine D bot_le hind₀ hτ hα hβ₂
    (σ₀ := EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5))
    (h₀ := Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (3 / 10)))
    (ξ₀ := fun _ => 0) stronglyMeasurable_const (memLp_const 0) hτs
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θ, hs, hf⟩

/-- **The hypotheses of the nonzero martingale hold at the printed data.** Over a probability
space carrying a Lévy driver with `d = 1` and `ν = δ₀`, with `𝒢₀ = ⊥` and `T = 1`, at
`β₂ = 1/2`, `a = 1`, `ε = 3/10`, `k = 2`, `σ₀ = 2/5` and `h₀ = 3/10`, some grid carries an exact
discrete solution, with initial datum `0`, following the sine-terminal coefficients. -/
theorem sec8_sine_nonzero_M_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      (3 / 10 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 0
      ∧ (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5 : ℝ)) (0, 0) ≠ 0
      ∧ Θ.IsScheme
      ∧ Θ.Follows (sineCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) 1 (3 / 10) 2
          (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (3 / 10)))) 1 := by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θ, hs, hf⟩ := exists_sine_printed_solution
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θ, by norm_num,
    two_ne_zero, by simp, hs, hf⟩

/-- §6.1.3, the exact discrete reference of the sine-terminal benchmark: every exact solution
has `Y = Ȳ`, `Z = Z̄` and `ΔM = ΔM̄`. -/
theorem sec8_sine_reference : APosteriori.PaperSpec.sec8_sine_reference.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T _ β₂ a ε k σ₀ h₀ N _ hτ Θ hS hF
  exact ⟨fun j => HVecTuple.Y_ae_eq_sineYbar_of_sineCoeffs hS hF j,
    fun i => HVecTuple.Z_ae_eq_sineZbar_of_sineCoeffs hS hF i,
    fun i => HVecTuple.dM_ae_eq_sineDMbar_of_sineCoeffs hS hF i⟩

/-- §6.1.3 at the printed data. -/
theorem sec8_sine_printed_data : APosteriori.PaperSpec.sec8_sine_printed_data.{u, v, w} := by
  intro E _ _ e₀ σ₀ h₀
  have hσ : σ₀ (0, 0) ≠ 0 := by simp [σ₀]
  have hα : (1 : ℝ) - 3 / 10 * 2 = 2 / 5 := by norm_num
  refine ⟨⟨by norm_num, hσ, hα, by norm_num⟩, ?_, ?_⟩
  · intro Ω mΩ ℱ P _
    have h := sec8_sine_monotonicity ℱ P (Measure.dirac e₀) 1 (1 / 2) 1 (3 / 10) 2 σ₀ h₀
      (by norm_num) zero_le_two (by norm_num) (by norm_num)
    rwa [hα] at h
  · intro Ω 𝒢₀ mΩ P _ D h𝒢₀ hind₀ N _ hτ Θ hS hF
    exact sec8_sine_nonzero_M 𝒢₀ (Measure.dirac e₀) P D h𝒢₀ hind₀ 1 one_pos (1 / 2) 1 (3 / 10) 2
      σ₀ h₀ N hτ Θ (by norm_num) two_ne_zero (Or.inl hσ) hS hF

/-- **The hypotheses of §6.1.3 at the printed data hold.** Over a probability space carrying a
Lévy driver with `d = 1` and the single mark `ν = δ₀`, with `𝒢₀ = ⊥` and `T = 1`, at
`β₂ = 1/2`, `a = 1`, `ε = 3/10`, `k = 2`, `σ₀ = 2/5` and `h₀ = 3/10`, some grid carries an exact
discrete solution, with initial datum `0`, following the sine-terminal coefficients. -/
theorem sec8_sine_printed_data_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      Θ.IsScheme
      ∧ Θ.Follows (sineCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) 1 (3 / 10) 2
          (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (3 / 10)))) 1 :=
  exists_sine_printed_solution


/-- §7.1.1, the energy of the martingale of the sine-terminal benchmark at the printed data. -/
theorem sec8_sine_M_mass : APosteriori.PaperSpec.sec8_sine_M_mass.{u, v, w} := by
  intro E _ _ e₀ σ₀ h₀ Ω 𝒢₀ mΩ P _ D h𝒢₀ hind₀ hτ Θ hS hF hlaw
  rw [HVecTuple.integral_M_last_sq_sine_printed hS hF hlaw]
  obtain ⟨h1, h2⟩ := APosteriori.SineMassNumerics.mass_bounds
  rw [abs_lt]
  constructor <;> norm_num <;> linarith

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori.Spec in
/-- **The hypotheses of the energy at the printed data hold.** Over a probability space carrying a
Lévy driver with `d = 1` and the single mark `ν = δ₀` on `ℝ`, with an independent initial datum of
law `N(0.3, 0.5²)` generating `𝒢₀`, on the grid `N = 80` of the horizon `T = 1`, there is an exact
discrete solution of the sine-terminal benchmark at `β₂ = 1/2`, `a = 1`, `ε = 3/10`, `k = 2`,
`σ₀ = 2/5` and `h₀ = 3/10` started at that datum. -/
theorem sec8_sine_M_mass_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (hτ : 0 < (1 : ℝ) / (80 : ℕ))
      (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ 80) 1 1),
      Θ.IsScheme
      ∧ Θ.Follows (sineCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) 1 (3 / 10) 2
          (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (3 / 10)))) 1
      ∧ HasLaw ((Θ.fwd 0).X 0) (gaussianReal (3 / 10) (1 / 4)) P := by
  obtain ⟨Ω, _, P, _, D, ξ, hξm, hξlaw, hind⟩ :
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) (X₀ : Ω → ℝ),
        Measurable X₀ ∧ HasLaw X₀ (gaussianReal (3 / 10) (1 / 4)) P ∧
          Indep (MeasurableSpace.comap X₀ inferInstance) (⨆ t, D.filtration t) P :=
    LevyDriver.exists_gaussianInitial 1 ℝ (Measure.dirac (0 : ℝ)) (3 / 10) (1 / 4)
  have h𝒢₀ : MeasurableSpace.comap ξ inferInstance ≤ ‹MeasurableSpace Ω› := hξm.comap_le
  have hξ2 : MemLp ξ 2 P := by
    have h := memLp_id_gaussianReal (μ := (3 / 10 : ℝ)) (v := 1 / 4) 2
    rw [← hξlaw.map_eq] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id hξm.aemeasurable).mp h
  haveI : NeZero (80 : ℕ) := ⟨by norm_num⟩
  have hτ : 0 < (1 : ℝ) / (80 : ℕ) := by norm_num
  set ν := Measure.dirac (0 : ℝ) with hν
  set σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1) := EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1))
    (2 / 5) with hσ₀
  set h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν := Lp.const 2 ν
    (EuclideanSpace.single (0 : Fin 1) (3 / 10)) with hh₀
  set s₀ := sineFwdIntegrand ν σ₀ h₀ with hs₀
  set C := sineCoeffs ν (1 / 2) 1 (3 / 10) 2 σ₀ h₀ with hC
  set C₀ : Coeffs ν 1 1 1 := linearGenerator (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 2) with hC₀
  have hwp := gridWP_linearGenerator (MeasurableSpace.comap ξ inferInstance) D h𝒢₀ hind hτ
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (β₁ := 0) (β₂ := 1 / 2) le_rfl (by norm_num)
    (ν := ν)
  set 𝔇 := levyL2GridDriversEnl (MeasurableSpace.comap ξ inferInstance) D h𝒢₀ hind hτ 80
    with h𝔇
  have hξ0 : StronglyMeasurable[𝔇.ℱ 0] ξ := by
    rw [h𝔇, levyL2GridDriversEnl_ℱ_zero]
    exact ((measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable).mono
      (le_enlJoint_zero (D := D) (h𝒢₀ := h𝒢₀))
  let F₀ : HFwdPert 𝔇 := ⟨fun _ _ => 0, fun _ _ => s₀, fun _ => MemLp.zero,
    fun _ => stronglyMeasurable_const, fun _ => memLp_const s₀, fun _ => stronglyMeasurable_const⟩
  let s₁ : HVecPert 𝔇 1 1 := ⟨fun _ => F₀, fun _ => HBwdPert.zero⟩
  obtain ⟨Θ₁, hS₁, h0₁, -⟩ := hwp s₁ (fun _ => ξ) (fun _ => hξ2) (fun _ => hξ0)
  let ζ : Ω → ℝ := fun ω => 3 / 10 * Real.sin (2 * (Θ₁.fwd 0).X (Fin.last 80) ω)
  have hζm : StronglyMeasurable[𝔇.ℱ (Fin.last 80)] ζ :=
    (by fun_prop : Continuous fun x : ℝ => 3 / 10 * Real.sin (2 * x)).comp_stronglyMeasurable
      ((Θ₁.fwd 0).adapted_X _)
  have hζ2 : MemLp ζ 2 P := by
    refine MemLp.of_bound (hζm.mono (𝔇.le_ambient _)).aestronglyMeasurable (3 / 10)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)]
    nlinarith [Real.abs_sin_le_one (2 * (Θ₁.fwd 0).X (Fin.last 80) ω),
      abs_nonneg (Real.sin (2 * (Θ₁.fwd 0).X (Fin.last 80) ω))]
  let B₂ : HBwdPert 𝔇 := ⟨fun _ _ => 0, ζ, fun _ => MemLp.zero, fun _ => stronglyMeasurable_const,
    hζ2, hζm⟩
  let s₂ : HVecPert 𝔇 1 1 := ⟨fun _ => F₀, fun _ => B₂⟩
  obtain ⟨Θ₂, hS₂, h0₂, -⟩ := hwp s₂ (fun _ => ξ) (fun _ => hξ2) (fun _ => hξ0)
  -- the linear generator at `β₁ = 0`
  have hB0 : ∀ (Θ : HVecTuple 𝔇 1 1) i ω, Θ.evalB C₀ 1 i 0 ω = 0 := by
    intro Θ i ω
    simp [HVecTuple.evalB, hC₀, linearGenerator]
  have hS0 : ∀ (Θ : HVecTuple 𝔇 1 1) i ω, Θ.evalS C₀ 1 i 0 ω = 0 := by
    intro Θ i ω
    simp only [HVecTuple.evalS, hC₀, linearGenerator, zero_smul, neg_zero]
    rw [show (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1 × Fin 1)),
      (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)) : WithLp 2 _) = 0 from rfl, map_zero]
    rfl
  have hF0 : ∀ (Θ : HVecTuple 𝔇 1 1) i ω, Θ.evalF C₀ 1 i 0 ω = Θ.evalF C 1 i 0 ω := by
    intro Θ i ω
    simp [HVecTuple.evalF, hC₀, hC, linearGenerator, sineCoeffs, GX_one]
  have hz : ∀ (Θ : HVecTuple 𝔇 1 1) (s : HVecPert 𝔇 1 1) (i : Fin 80)
      (S : lpMeas (LevyL2Integrand 1 ν) ℝ (𝔇.ℱ i.castSucc) 2 P),
      ((S : Lp (LevyL2Integrand 1 ν) 2 P) : Ω → LevyL2Integrand 1 ν) =ᵐ[P] Θ.evalS C₀ 1 i 0 →
      S = 0 := by
    intro Θ s i S hS
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hS, Lp.coeFn_zero (E := LevyL2Integrand 1 ν) (p := 2) (μ := P)]
      with ω h1 h2
    rw [h1, hS0, ZeroMemClass.coe_zero, h2]
    rfl
  have hX : ∀ k, (Θ₂.fwd 0).X k =ᵐ[P] (Θ₁.fwd 0).X k := by
    intro k
    induction k using Fin.induction with
    | zero => exact (h0₂ 0).trans (h0₁ 0).symm
    | succ i ih =>
      obtain ⟨S₁, hS₁e, hX₁⟩ := hS₁.forward i 0
      obtain ⟨S₂, hS₂e, hX₂⟩ := hS₂.forward i 0
      rw [hz Θ₁ s₁ i S₁ hS₁e] at hX₁
      rw [hz Θ₂ s₂ i S₂ hS₂e] at hX₂
      filter_upwards [hX₁, hX₂, ih] with ω h1 h2 h3
      rw [h2, h1, h3, hB0, hB0]
  have hsol : Θ₂.Solves C 1 HVecPert.zero := by
    refine ⟨fun i a => ?_, fun i c => ?_, fun c => ?_⟩
    · obtain rfl := Subsingleton.elim a 0
      obtain ⟨S₂, hS₂e, hX₂⟩ := hS₂.forward i 0
      refine ⟨S₂ + F₀.γv i, ?_, ?_⟩
      · have hγ : ((F₀.γv i : Lp (LevyL2Integrand 1 ν) 2 P) : Ω → LevyL2Integrand 1 ν)
            =ᵐ[P] fun _ => s₀ := (memLp_const s₀).coeFn_toLp
        filter_upwards [Lp.coeFn_add (S₂ : Lp (LevyL2Integrand 1 ν) 2 P)
            (F₀.γv i : Lp (LevyL2Integrand 1 ν) 2 P), hS₂e, hγ] with ω h1 h2 h3
        rw [Submodule.coe_add, h1, Pi.add_apply, h2, h3, hS0, zero_add]
        rfl
      · have hγ0 : ((HVecPert.zero : HVecPert 𝔇 1 1).fwd 0).γv i = 0 := HFwdPert.zero_γv i
        filter_upwards [hX₂] with ω h
        have hBs : Θ₂.evalB C 1 i 0 ω = 0 := by simp [HVecTuple.evalB, hC, sineCoeffs]
        rw [h, hB0, hBs, hγ0, add_zero (S₂ + F₀.γv i)]
        rfl
    · obtain rfl := Subsingleton.elim c 0
      filter_upwards [hS₂.backward i 0] with ω h
      rw [h, hF0]
      rfl
    · obtain rfl := Subsingleton.elim c 0
      filter_upwards [hS₂.terminal 0, hX (Fin.last 80)] with ω h1 h2
      have h3 : (s₂.bwd 0).ζ ω = 3 / 10 * Real.sin (2 * (Θ₂.fwd 0).X (Fin.last 80) ω) :=
        (congrArg (fun x => 3 / 10 * Real.sin (2 * x)) h2).symm
      rw [h1, hC]
      simp [HVecTuple.evalG, linearGenerator, sineCoeffs, GX_one, HVecPert.zero,
        HBwdPert.zero, HVecTuple.xAt, h3]
  obtain ⟨hJ, -, h23, -, h31, -, -⟩ := Spec.sine_assumptionsB
    (ℱ := enlJoint (MeasurableSpace.comap ξ inferInstance) D h𝒢₀) (P := P) (ν := ν) (σ₀ := σ₀)
    (h₀ := h₀) (β₂ := 1 / 2) (a := 1) (ε := 3 / 10) (k := 2) (T := 1) one_pos
    (by norm_num [abs_of_pos]) (by norm_num) (ξ₀ := fun _ => 0) stronglyMeasurable_const
    (memLp_const 0)
  have hNL : NodeLipschitz (enlJoint (MeasurableSpace.comap ξ inferInstance) D h𝒢₀) P 1 80
      (max |(1 / 2 : ℝ)| (sineLipT 1 (3 / 10) 2)) C :=
    ⟨hJ, fun i hi => lipInteriorAt_iff_diagonalLipschitzHAt.mp ((h31 80).lipschitz i hi),
      lipTerminal_iff_terminalLipschitz.mp h23.terminal⟩
  have hD := levyL2GridDriversEnl_leFiltration (MeasurableSpace.comap ξ inferInstance) D h𝒢₀
    hind hτ (N := 80)
  obtain ⟨hIS, hFol⟩ := HVecTuple.isScheme_following_of_solves_zero zero_le_one hNL hD hsol
  exact ⟨Ω, MeasurableSpace.comap ξ inferInstance, inferInstance, P, inferInstance, D, h𝒢₀, hind,
    hτ, _, hIS, hFol, hξlaw.congr (h0₂ 0)⟩


end APosteriori.Acceptance
