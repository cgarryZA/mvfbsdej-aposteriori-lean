/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecCondLaw
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Conditional independence of the scored paths

§8.2 of the a-posteriori paper. Let `θ` be the training and pilot randomness (the trained
parameters and the frozen pilot law are functions of it), `S₁, …, S_B` the scoring paths,
independent of each other and of `θ`, and `Φ(θ, S_r)` the residual vector of the path `r`, a
measurable function of `θ` and of the path's own noise. Conditional on `θ` the residual vectors
are independent: for every finite set `s` of paths and measurable sets `A_r`,

`P[⋂_{r∈s} {Φ(θ, S_r) ∈ A_r} | θ] = ∏_{r∈s} P[Φ(θ, S_r) ∈ A_r | θ]` almost surely.

Conditioning on `θ` freezes `θ` (`condExp_comap_ae_eq_integral_of_indepFun`), and the law of
`(S₁, …, S_B)` is the product of their laws, so both sides are
`∏_{r∈s} ∫ 1_{A_r}(Φ(θ, y)) dLaw(S_r)`.

## Main statements

* `indicator_biInter_one` — the indicator of a finite intersection is the product of the
  indicators.
* `condExp_indicator_biInter_eq_prod` — the conditional independence of the residual vectors.
-/

open MeasureTheory ProbabilityTheory Filter Dissertation.CoupledFBSDEJ

namespace Dissertation.Aposteriori

/-- The indicator of a finite intersection is the product of the indicators. -/
theorem indicator_biInter_one {ι α : Type*} (s : Finset ι) (E : ι → Set α) (x : α) :
    (⋂ r ∈ s, E r).indicator (fun _ => (1 : ℝ)) x
      = ∏ r ∈ s, (E r).indicator (fun _ => (1 : ℝ)) x := by
  classical
  by_cases h : x ∈ ⋂ r ∈ s, E r
  · rw [Set.indicator_of_mem h]
    rw [Set.mem_iInter₂] at h
    exact (Finset.prod_eq_one fun r hr => Set.indicator_of_mem (h r hr) _).symm
  · rw [Set.indicator_of_notMem h]
    simp only [Set.mem_iInter₂, not_forall] at h
    obtain ⟨r, hr, hx⟩ := h
    exact (Finset.prod_eq_zero hr (Set.indicator_of_notMem hx _)).symm

variable {Ω Θs Ξ V : Type*} [mΩ : MeasurableSpace Ω] [mΘ : MeasurableSpace Θs]
  [MeasurableSpace Ξ] [MeasurableSpace V] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℕ}
  {θ : Ω → Θs} {S : Fin B → Ω → Ξ} {Φ : Θs × Ξ → V}

/-- **The residual vectors of the scored paths are conditionally independent given the training
and pilot randomness**: for `θ` independent of the independent paths `S_r`, measurable `Φ`, every
finite set `s` of paths and measurable sets `A_r`,
`P[⋂_{r∈s} {Φ(θ, S_r) ∈ A_r} | θ] = ∏_{r∈s} P[Φ(θ, S_r) ∈ A_r | θ]` almost surely. -/
theorem condExp_indicator_biInter_eq_prod (hθ : Measurable θ) (hS : ∀ r, Measurable (S r))
    (hΦ : Measurable Φ) (hpaths : iIndepFun S P) (hind : IndepFun θ (fun ω r => S r ω) P)
    (s : Finset (Fin B)) {A : Fin B → Set V} (hA : ∀ r, MeasurableSet (A r)) :
    P[(⋂ r ∈ s, (fun ω => Φ (θ ω, S r ω)) ⁻¹' A r).indicator (fun _ => (1 : ℝ))
        | MeasurableSpace.comap θ mΘ]
      =ᵐ[P] ∏ r ∈ s, P[((fun ω => Φ (θ ω, S r ω)) ⁻¹' A r).indicator (fun _ => (1 : ℝ))
        | MeasurableSpace.comap θ mΘ] := by
  classical
  -- the factor of the path `r`, and `1` off `s`
  set g : Fin B → Θs × Ξ → ℝ := fun r =>
    if r ∈ s then fun p => (A r).indicator (fun _ => (1 : ℝ)) (Φ p) else fun _ => 1 with hg
  have hgm : ∀ r, Measurable (g r) := fun r => by
    by_cases hr : r ∈ s
    · simp only [hg, hr, if_true]
      exact (measurable_const.indicator (hA r)).comp hΦ
    · simp only [hg, hr, if_false]
      exact measurable_const
  have hgb : ∀ r p, ‖g r p‖ ≤ 1 := fun r p => by
    by_cases hr : r ∈ s
    · simp only [hg, hr, if_true]
      by_cases hp : Φ p ∈ A r
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp]
    · simp [hg, hr]
  have hSv : Measurable fun ω r => S r ω := measurable_pi_lambda _ hS
  -- the left side
  have hL : (⋂ r ∈ s, (fun ω => Φ (θ ω, S r ω)) ⁻¹' A r).indicator (fun _ => (1 : ℝ))
      = fun ω => ∏ r, g r (θ ω, S r ω) := by
    funext ω
    rw [indicator_biInter_one, ← Finset.prod_subset (Finset.subset_univ s)
      fun r _ hr => (by simp [hg, hr] : g r (θ ω, S r ω) = 1)]
    refine Finset.prod_congr rfl fun r hr => ?_
    simp only [hg, hr, if_true]
    rfl
  have hFm : Measurable fun p : Θs × (Fin B → Ξ) => ∏ r, g r (p.1, p.2 r) :=
    Finset.measurable_prod _ fun r _ =>
      (hgm r).comp (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd))
  have hFi : Integrable (fun ω => ∏ r, g r (θ ω, S r ω)) P := by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (hFm.comp (hθ.prodMk hSv)).aestronglyMeasurable
    · rw [norm_prod]
      exact Finset.prod_le_one (fun r _ => norm_nonneg _) fun r _ => hgb r _
  have h1 := condExp_comap_ae_eq_integral_of_indepFun hθ hSv hind
    (f := fun p : Θs × (Fin B → Ξ) => ∏ r, g r (p.1, p.2 r)) hFm.aestronglyMeasurable hFi
  -- the law of the paths is the product law
  have hpi : P.map (fun ω r => S r ω) = Measure.pi fun r => P.map (S r) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun r => (hS r).aemeasurable).1 hpaths
  -- the factors
  have hfac : ∀ r ∈ s, P[((fun ω => Φ (θ ω, S r ω)) ⁻¹' A r).indicator (fun _ => (1 : ℝ))
      | MeasurableSpace.comap θ mΘ] =ᵐ[P] fun ω => ∫ y, g r (θ ω, y) ∂(P.map (S r)) := by
    intro r hr
    have hind_r : IndepFun θ (S r) P := hind.comp measurable_id (measurable_pi_apply r)
    have hfr : ((fun ω => Φ (θ ω, S r ω)) ⁻¹' A r).indicator (fun _ => (1 : ℝ))
        = fun ω => g r (θ ω, S r ω) := by
      funext ω
      simp only [hg, hr, if_true]
      rfl
    have hgi : Integrable (fun ω => g r (θ ω, S r ω)) P :=
      Integrable.of_bound (C := 1) ((hgm r).comp (hθ.prodMk (hS r))).aestronglyMeasurable
        (Eventually.of_forall fun ω => hgb r _)
    rw [hfr]
    exact condExp_comap_ae_eq_integral_of_indepFun hθ (hS r) hind_r (f := g r)
      (hgm r).aestronglyMeasurable hgi
  have hone : ∀ r ∉ s, ∀ t, ∫ y, g r (t, y) ∂(P.map (S r)) = 1 := fun r hr t => by
    haveI : IsProbabilityMeasure (P.map (S r)) :=
      Measure.isProbabilityMeasure_map (hS r).aemeasurable
    simp [hg, hr]
  have hall : ∀ᵐ ω ∂P, ∀ r, r ∈ s → P[((fun ω => Φ (θ ω, S r ω)) ⁻¹' A r).indicator
      (fun _ => (1 : ℝ)) | MeasurableSpace.comap θ mΘ] ω = ∫ y, g r (θ ω, y) ∂(P.map (S r)) := by
    rw [ae_all_iff]
    intro r
    by_cases hr : r ∈ s
    · filter_upwards [hfac r hr] with ω h _ using h
    · exact ae_of_all _ fun ω h => absurd h hr
  filter_upwards [h1, hall] with ω hω hω'
  have hprod := integral_fintype_prod_eq_prod (μ := fun r => P.map (S r))
    (fun r y => g r (θ ω, y))
  rw [hL, hω, hpi, hprod, Finset.prod_apply,
    ← Finset.prod_subset (Finset.subset_univ s) fun r _ hr => hone r hr (θ ω)]
  exact Finset.prod_congr rfl fun r hr => (hω' r hr).symm

end Dissertation.Aposteriori
