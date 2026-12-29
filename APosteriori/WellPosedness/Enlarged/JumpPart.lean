/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.LinearDecomposition
import LevyStochCalc.Brownian.ItoFiltrationChange
import LevyStochCalc.Driver.JointPRPDegenerate
import LevyStochCalc.Probability.Predictable
import MVFBSDEJ.WellPosedness.Enlarged.Driver

/-!
# The jump part of a Lévy driver

The Poisson random measure of a Lévy driver `D` with `d` Brownian coordinates is a Lévy driver
without Brownian coordinates. Its filtration, enlarged at time `0` by the time-`0` field of the
enlarged filtration of `D`, is contained in the enlarged filtration of `D`. Predictability passes
to a larger filtration, and the compensated integral does not change, at all times on one set of
full measure.

## Main definitions

* `jumpPart` — the Poisson random measure of `D` as a driver with `d = 0`.

## Main statements

* `indep_enlJoint_zero_jumpPart` — the time-`0` field of the enlarged filtration is independent of
  the jump part.
* `enlJoint_jumpPart_le` — the enlarged filtration of the jump part lies in that of `D`.
* `Predictable.mono_filtration`, `MarkedPredictable.mono_filtration` — monotonicity of
  predictability in the filtration.
* `ae_forall_stochasticIntegral_congr_filtration` — the compensated integrals over two nested
  filtrations are indistinguishable on `[0, T]`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace APosteriori.WellPosedness.Enlarged

open MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc LevyStochCalc.Driver
  LevyStochCalc.Probability

universe u v w

section Predictability

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ 𝒢 : Filtration ℝ mΩ}

/-- A predictable process is predictable for every larger filtration. -/
theorem Predictable.mono_filtration {F : Type*} [TopologicalSpace F] {H : Ω → ℝ → F}
    (hle : ∀ t, ℱ t ≤ 𝒢 t) (h : Predictable ℱ H) : Predictable 𝒢 H := by
  refine StronglyMeasurable.mono h (MeasurableSpace.generateFrom_mono ?_)
  rintro _ (⟨A, hA, rfl⟩ | ⟨r, A, hA, rfl⟩)
  · exact Or.inl ⟨A, hle 0 _ hA, rfl⟩
  · exact Or.inr ⟨r, A, hle r _ hA, rfl⟩

/-- A marked predictable process is marked predictable for every larger filtration. -/
theorem MarkedPredictable.mono_filtration {E : Type v} [MeasurableSpace E] {ν : Measure E}
    {F : Type*} [MeasurableSpace F] {ψ : Ω → ℝ → E → F} (hle : ∀ t, ℱ t ≤ 𝒢 t)
    (h : MarkedPredictable ℱ ν ψ) : MarkedPredictable 𝒢 ν ψ := by
  refine Measurable.mono h (MeasurableSpace.generateFrom_mono ?_) le_rfl
  rintro _ ⟨r, q, F, B, hr, hF, hB, hν, rfl⟩
  exact ⟨r, q, F, B, hr, hle r _ hF, hB, hν, rfl⟩

end Predictability

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {d : ℕ}

omit [IsProbabilityMeasure P] in
/-- Two processes with right-continuous paths, almost surely, that agree almost surely at each time
of `[0, T]` agree at every time of `[0, T]` on a single set of full measure. -/
theorem ae_forall_Icc_eq_of_ae_rightContinuous {Y R : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) T, Y t =ᵐ[P] R t)
    (hY : ∀ᵐ ω ∂P, ∀ t : ℝ, Tendsto (fun s => Y s ω) (𝓝[>] t) (𝓝 (Y t ω)))
    (hR : ∀ᵐ ω ∂P, ∀ t : ℝ, Tendsto (fun s => R s ω) (𝓝[>] t) (𝓝 (R t ω))) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, Y t ω = R t ω := by
  classical
  set A : Set Ω := {ω | (∀ t : ℝ, Tendsto (fun s => Y s ω) (𝓝[>] t) (𝓝 (Y t ω)))
    ∧ ∀ t : ℝ, Tendsto (fun s => R s ω) (𝓝[>] t) (𝓝 (R t ω))} with hA
  have hAae : ∀ᵐ ω ∂P, ω ∈ A := by filter_upwards [hY, hR] with ω h1 h2 using ⟨h1, h2⟩
  have key := BSDEJ.Linear.ae_forall_Icc_eq_of_rightContinuous (P := P)
    (Y := fun t ω => if ω ∈ A then Y t ω else 0) (R := fun t ω => if ω ∈ A then R t ω else 0) hT
    (fun t ht => by
      filter_upwards [h t ht] with ω hω
      rw [hω])
    (fun ω t => by
      by_cases hω : ω ∈ A
      · simpa only [if_pos hω] using hω.1 t
      · simp only [if_neg hω, tendsto_const_nhds])
    (fun ω t => by
      by_cases hω : ω ∈ A
      · simpa only [if_pos hω] using hω.2 t
      · simp only [if_neg hω, tendsto_const_nhds])
  filter_upwards [key, hAae] with ω hω hωA t ht
  simpa only [if_pos hωA] using hω t ht

/-- **The compensated integrals of one integrand over two nested filtrations are
indistinguishable** on `[0, T]`. -/
theorem ae_forall_stochasticIntegral_congr_filtration (N : Poisson.PoissonRandomMeasure P ν)
    {ℱ 𝒢 : Filtration ℝ mΩ} (hℱ : Poisson.IsPoissonFiltration N ℱ)
    (h𝒢 : Poisson.IsPoissonFiltration N 𝒢) (hle : ∀ t, ℱ t ≤ 𝒢 t) {φ : Ω → ℝ → E → ℝ}
    (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hp : MarkedProgressivelyMeasurable ℱ φ) (hp' : MarkedProgressivelyMeasurable 𝒢 φ)
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Poisson.Compensated.stochasticIntegral N ℱ hℱ φ hm hp hq t ω
        = Poisson.Compensated.stochasticIntegral N 𝒢 h𝒢 φ hm hp' hq t ω :=
  ae_forall_Icc_eq_of_ae_rightContinuous hT
    (fun t _ => Poisson.Compensated.stochasticIntegral_congr_filtration N ℱ 𝒢 hℱ h𝒢 hle φ hm hp hp'
      hq t)
    ((Poisson.Compensated.stochasticIntegral_cadlag N ℱ hℱ φ hm hp hq).mono fun _ h t => (h t).1)
    ((Poisson.Compensated.stochasticIntegral_cadlag N 𝒢 h𝒢 φ hm hp' hq).mono fun _ h t => (h t).1)

/-- **The jump part of a Lévy driver**: its Poisson random measure, as a driver without Brownian
coordinates. -/
noncomputable def jumpPart (D : LevyDriver.{u, v, w} P d ν) : LevyDriver.{u, v, w} P 0 ν where
  W :=
    { W := fun i => i.elim0
      components_independent := iIndepFun.of_subsingleton
      joint_continuous_paths := ae_of_all _ fun _ => continuous_pi fun i => i.elim0 }
  N := D.N
  indep := by
    rw [iSup_of_empty]
    exact indep_bot_left _

/-- The filtration of the jump part is the natural filtration of the Poisson random measure. -/
theorem filtration_jumpPart (D : LevyDriver.{u, v, w} P d ν) (t : ℝ) :
    (jumpPart D).filtration t = Poisson.naturalFiltration D.N t := by
  rw [LevyDriver.filtration_apply, LevyDriver.naturalFiltration_brownian_eq_bot, bot_sup_eq]
  rfl

variable (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)

include hind₀ in
/-- **The time-`0` field of the enlarged filtration is independent of the jump part.** -/
theorem indep_enlJoint_zero_jumpPart :
    Indep (enlJoint 𝒢₀ D h𝒢₀ 0) (⨆ t, (jumpPart D).filtration t) P := by
  have h := (isPoissonFiltration_enlJoint D h𝒢₀ hind₀).indep_future le_rfl
  refine indep_of_indep_of_le_right (indep_aug P h.symm).symm
    (iSup_le fun t => ?_)
  rw [filtration_jumpPart]
  refine (Poisson.natural_le_aug_windowSigma D.N t).trans (aug_mono ?_)
  refine iSup_le fun B => ?_
  have hB : (B : Set (ℝ × E)) ⊆ Set.Ioi 0 ×ˢ Set.univ := by
    obtain ⟨-, A, -, -, hBA⟩ := B.2
    exact hBA.trans (Set.prod_mono Set.Ioc_subset_Ioi_self (Set.subset_univ A))
  refine le_trans ?_ (le_iSup₂_of_le (B : Set (ℝ × E)) ⟨hB, B.measurableSet⟩ le_rfl)
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨ENNReal.toReal ⁻¹' S, ENNReal.measurable_toReal hS, rfl⟩

/-- **The enlarged filtration of the jump part lies in the enlarged filtration of the driver**, when
the former is enlarged at time `0` by the time-`0` field of the latter. -/
theorem enlJoint_jumpPart_le (t : ℝ) :
    enlJoint (enlJoint 𝒢₀ D h𝒢₀ 0) (jumpPart D) ((enlJoint 𝒢₀ D h𝒢₀).le 0) t
      ≤ enlJoint 𝒢₀ D h𝒢₀ t := by
  have h0 : ∀ s, enlJoint 𝒢₀ D h𝒢₀ 0 ≤ enlJoint 𝒢₀ D h𝒢₀ s := fun s => by
    rcases le_total 0 s with hs | hs
    · exact (enlJoint 𝒢₀ D h𝒢₀).mono hs
    · exact enlJoint_le_of_nonpos D h𝒢₀ hs
  have hinit : initJoint (enlJoint 𝒢₀ D h𝒢₀ 0) (jumpPart D) ((enlJoint 𝒢₀ D h𝒢₀).le 0)
      ≤ enlJoint 𝒢₀ D h𝒢₀ := fun s => by
    rw [initJoint_apply, filtration_jumpPart]
    refine sup_le (le_trans ?_ (filtration_le_enlJoint D h𝒢₀ s)) (h0 s)
    rw [LevyDriver.filtration_apply]
    exact le_sup_right
  have hrc := (Filtration.rightCont_mono hinit).trans
    (Filtration.IsRightContinuous.RC (𝓕 := enlJoint 𝒢₀ D h𝒢₀))
  exact aug_le_of_le_aug
    ((hrc (max t 0)).trans_eq (enlJoint_eq_aug D h𝒢₀ (le_max_right t 0)))

end APosteriori.WellPosedness.Enlarged
