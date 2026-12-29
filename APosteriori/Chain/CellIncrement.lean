/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.Freezing
import APosteriori.EnlGridIdent
import APosteriori.OneStep.LevyCell

/-!
# The increments of a cell as stochastic integrals

Over the enlarged filtration of a Lévy driver, the increment of a deterministic integrand `(z, a)`
on the cell `(p, q]`, `p = iτ`, `q = (i + 1)τ`, is

`I(z, a) = ∑_j z_j (W^j_q − W^j_p) + ∫_p^q ∫_E u(e) Ñ(dr, de)`

for a measurable representative `u` of `a`. A finite vector of such increments is independent of
the enlarged filtration at `p`, so the conditional expectation given that σ-algebra of a function of
the vector is its expectation.

## Main statements

* `exists_isonormal_levyStep` — the step of a cell is the increment step of an isonormal family.
* `coeFn_constIncr_levyStep` — the increment of a deterministic integrand is the cell map.
* `coeFn_constIncr_eq_integral` — its form as a sum of stochastic integrals.
* `condExp_comp_constIncr` — functions of deterministic increments are independent of the past.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

universe u v w

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver LevyStochCalc.Poisson.Compensated
  APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.Enlarged

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (i : Fin N)

/-- The step of a cell is the increment step of the isonormal family of its cell map. -/
theorem exists_isonormal_levyStep :
    ∃ F : IsonormalFamily P (LevyL2Integrand d ν) (enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i))
        (enlJoint 𝒢₀ D h𝒢₀ (gridNode τ (i + 1))) (gridNode τ (i + 1) - gridNode τ i),
      (∀ h, F.j h = levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h) ∧
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).I
        = (L2IncrementStep.ofIsonormal F ((enlJoint 𝒢₀ D h𝒢₀).le _) ((enlJoint 𝒢₀ D h𝒢₀).le _)
          ((enlJoint 𝒢₀ D h𝒢₀).mono (gridNode_lt_succ hτ i).le)).I :=
  ⟨levyCellIsonormalOver D (enlJoint 𝒢₀ D h𝒢₀) (filtration_le_enlJoint D h𝒢₀)
    (fun hs hst h => indep_enlJoint_comap_levyCellMap D h𝒢₀ hind₀ hs hst h)
    (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i), fun _ => rfl, rfl⟩

/-- The increment of a deterministic integrand is its cell map. -/
theorem coeFn_constIncr_levyStep (h : LevyL2Integrand d ν) :
    (((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr h : Ω → ℝ)
      =ᵐ[P] levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h := by
  obtain ⟨F, hF, hI⟩ := exists_isonormal_levyStep 𝒢₀ D h𝒢₀ hind₀ hτ i
  have h1 := F.I_const ((enlJoint 𝒢₀ D h𝒢₀).le _) ((enlJoint 𝒢₀ D h𝒢₀).le _)
    ((enlJoint 𝒢₀ D h𝒢₀).mono (gridNode_lt_succ hτ i).le) h
  rw [hF] at h1
  refine EventuallyEq.trans (EventuallyEq.of_eq ?_) h1
  rw [← hI]
  rfl

/-- The compensated integral of a window kernel is that of the frozen cell mark. -/
theorem integral_eq_cellComp {D : LevyDriver.{u, v, w} P d ν}
    {𝔽 : Filtration ℝ mΩ} (h𝔽 : LevyStochCalc.Poisson.IsPoissonFiltration D.N 𝔽) {s t : ℝ}
    {u : E → ℝ}
    (hu : IsCellMark (𝔽 s) P ν fun _ => u) (J : MarkedHorizonIntegrand P ν 𝔽 t)
    (hJ : ∀ ω r e, J.toFun ω r e = (Set.Ioc s t).indicator (fun _ => u e) r) :
    J.integral D.N h𝔽 = cellComp D.N 𝔽 h𝔽 s t (fun _ => u) hu t := by
  obtain ⟨f, h1, h2, h3, h4⟩ := J
  have e : f = frozenMark s t (fun _ => u) := funext fun ω => funext fun r => funext fun e =>
    hJ ω r e
  subst e
  rfl

/-- **The increment of a deterministic integrand as a sum of stochastic integrals.** -/
theorem coeFn_constIncr_eq_integral (h : LevyL2Integrand d ν) {u : E → ℝ} (hu : Measurable u)
    (hhu : ⇑h.snd =ᵐ[ν] u)
    (J : MarkedHorizonIntegrand P ν (enlJoint 𝒢₀ D h𝒢₀) (gridNode τ (i + 1)))
    (hJ : ∀ ω s e, J.toFun ω s e
      = (Set.Ioc (gridNode τ i) (gridNode τ (i + 1))).indicator (fun _ => u e) s) :
    (((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr h : Ω → ℝ)
      =ᵐ[P] fun ω => ∑ j, h.fst j * ((D.W.W j).W (gridNode τ (i + 1)) ω
          - (D.W.W j).W (gridNode τ i) ω)
        + J.integral D.N (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) ω := by
  let 𝔽 := enlJoint 𝒢₀ D h𝒢₀
  have hs := gridNode_nonneg hτ.le i
  have hst := gridNode_lt_succ hτ i
  have hcm : IsCellMark (𝔽 (gridNode τ i)) P ν fun _ => u := by
    refine isCellMark_of_ae_eq (a := fun _ => h.snd) ?_ (memLp_const _)
      (ae_of_all _ fun _ => hhu)
    exact hu.comp measurable_snd
  have h1 := levyL2StepOver_restrict_jump_I_ae_eq_cellComp D 𝔽 (filtration_le_enlJoint D h𝒢₀)
    (fun hs hst h => indep_enlJoint_comap_levyCellMap D h𝒢₀ hind₀ hs hst h)
    (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) hs hst hcm (a := fun _ => h.snd) (memLp_const _)
    stronglyMeasurable_const (ae_of_all _ fun _ => hhu)
  have h2 := integral_eq_cellComp (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) hcm J hJ
  have h3 : ((((levyL2StepOver D 𝔽 (filtration_le_enlJoint D h𝒢₀)
      (fun hs hst h => indep_enlJoint_comap_levyCellMap D h𝒢₀ hind₀ hs hst h) hs hst).restrict
      (jumpIntegrand d ν)).I (toLpMeas (𝔽 (gridNode τ i)) (memLp_const h.snd)
        stronglyMeasurable_const)) : Ω → ℝ)
      =ᵐ[P] levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) (jumpIntegrand d ν h.snd) := by
    rw [L2IncrementStep.restrict_I_toLpMeas]
    exact (levyCellIsonormalOver D 𝔽 (filtration_le_enlJoint D h𝒢₀)
      (fun hs hst h => indep_enlJoint_comap_levyCellMap D h𝒢₀ hind₀ hs hst h) hs hst).I_const
        (𝔽.le _) (𝔽.le _) (𝔽.mono hst.le) (jumpIntegrand d ν h.snd)
  filter_upwards [coeFn_constIncr_levyStep 𝒢₀ D h𝒢₀ hind₀ hτ i h, levyCellMap_ae_eq D _ _ h, h1, h3,
    levyCellMap_jumpIntegrand D (gridNode τ i) (gridNode τ (i + 1)) h.snd] with ω e1 e2 e3 e4 e5
  rw [e1, e2, h2, ← e3, e4, e5]

/-- Functions of finitely many deterministic increments of a cell have constant conditional
expectation given the past. -/
theorem condExp_comp_constIncr {ι : Type*} [Finite ι] (h : ι → LevyL2Integrand d ν)
    {ψ : (ι → ℝ) → ℝ} (hψ : Measurable ψ) (hi : Integrable (fun ω => ψ fun k =>
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (h k) ω) P) :
    P[fun ω => ψ fun k => ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (h k) ω
        | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
      =ᵐ[P] fun _ => ∫ ω, ψ (fun k =>
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (h k) ω) ∂P := by
  set S := (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i
  obtain ⟨F, hF, -⟩ := exists_isonormal_levyStep 𝒢₀ D h𝒢₀ hind₀ hτ i
  have hae : (fun ω k => F.j (h k) ω) =ᵐ[P] fun ω k => S.constIncr (h k) ω := by
    filter_upwards [ae_all_iff.2 fun k => coeFn_constIncr_levyStep 𝒢₀ D h𝒢₀ hind₀ hτ i (h k)]
      with ω hω
    exact funext fun k => by rw [hF]; exact (hω k).symm
  have hm : AEMeasurable (fun ω k => S.constIncr (h k) ω) P :=
    (F.aemeasurable_pi h).congr hae
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((enlJoint 𝒢₀ D h𝒢₀).le _) hi
    (fun _ _ _ => (integrable_const _).integrableOn) (fun B hB _ => ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rw [setIntegral_const, ← integral_map (f := ψ) hm hψ.aestronglyMeasurable,
    ← integral_map (f := ψ) (hm.mono_measure Measure.restrict_le_self) hψ.aestronglyMeasurable,
    ← Measure.map_congr hae, ← Measure.map_congr (ae_restrict_of_ae hae),
    F.map_restrict_pi ((enlJoint 𝒢₀ D h𝒢₀).le _) h hB, integral_smul_measure]
  rfl

end APosteriori.OneStep
