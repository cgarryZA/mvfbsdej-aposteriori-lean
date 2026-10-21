/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecEnlTheorems
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Condexp

/-!
# Conditioning on a random element independent of the data

Let `θ : Ωa → Θs` and `S : Ωa → Ω` be independent random elements of a probability space
`(Ωa, Pa)`. Conditioning on `σ(θ)` freezes the conditioning argument: for `f` almost everywhere
strongly measurable for `Law(θ) ⊗ Law(S)` with `f(θ, S)` integrable,

  `E[f(θ, S) | σ(θ)] = ∫ f(θ, s) Law(S)(ds)`   almost surely.

## Main statements

* `condExp_comap_ae_eq_integral_of_indepFun` — conditioning on `σ(θ)` freezes the conditioning
  argument of `f(θ, S)`.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver APosteriori.OneStep
    MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness APosteriori.WellPosedness
        MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### Conditional laws of independent data -/

section CondLaw

variable {Ωa Θs Ω : Type*} [MeasurableSpace Ωa] [mΘ : MeasurableSpace Θs] [mΩ : MeasurableSpace Ω]
  {Pa : Measure Ωa} [IsProbabilityMeasure Pa] {θ : Ωa → Θs} {S : Ωa → Ω}

/-- **Conditioning on `σ(θ)` freezes `θ`**: for `S` independent of `θ` and `f` almost everywhere
strongly measurable for `Law(θ) ⊗ Law(S)` with `f(θ, S)` integrable,
`E[f(θ, S) | σ(θ)] = ∫ f(θ, s) Law(S)(ds)` almost surely. -/
theorem condExp_comap_ae_eq_integral_of_indepFun (hθ : Measurable θ) (hS : Measurable S)
    (hind : IndepFun θ S Pa) {f : Θs × Ω → ℝ}
    (hf : AEStronglyMeasurable f ((Pa.map θ).prod (Pa.map S)))
    (hfi : Integrable (fun a => f (θ a, S a)) Pa) :
    Pa[fun a => f (θ a, S a) | MeasurableSpace.comap θ mΘ]
      =ᵐ[Pa] fun a => ∫ s, f (θ a, s) ∂(Pa.map S) := by
  have hmap : Pa.map (fun a => (θ a, S a)) = (Pa.map θ).prod (Pa.map S) :=
    (indepFun_iff_map_prod_eq_prod_map_map hθ.aemeasurable hS.aemeasurable).1 hind
  have hJ : Measurable fun a => (θ a, S a) := hθ.prodMk hS
  have hfint : Integrable f ((Pa.map θ).prod (Pa.map S)) := by
    rw [← hmap]
    exact (integrable_map_measure (by rwa [hmap]) hJ.aemeasurable).2 hfi
  set g : Θs → ℝ := fun t => ∫ s, f (t, s) ∂(Pa.map S)
  have hg : Integrable g (Pa.map θ) := hfint.integral_prod_left
  have hgθ : Integrable (g ∘ θ) Pa := hg.comp_measurable hθ
  refine (ae_eq_condExp_of_forall_setIntegral_eq hθ.comap_le hfi
    (fun s _ _ => hgθ.integrableOn) ?_ ?_).symm
  · rintro s ⟨B, hB, rfl⟩ _
    have hpre : (fun a => (θ a, S a)) ⁻¹' (B ×ˢ Set.univ) = θ ⁻¹' B := by
      ext; simp
    rw [← hpre, ← setIntegral_map (hB.prod MeasurableSet.univ) (by rwa [hmap])
      hJ.aemeasurable, hmap, setIntegral_prod _ hfint.integrableOn, Measure.restrict_univ,
      hpre]
    exact (setIntegral_map hB hg.aestronglyMeasurable hθ.aemeasurable).symm
  · exact ⟨hg.1.mk g ∘ θ, hg.1.stronglyMeasurable_mk.comp_measurable
      (Measurable.of_comap_le le_rfl), ae_eq_comp hθ.aemeasurable hg.1.ae_eq_mk⟩

end CondLaw

end APosteriori.CoupledFBSDEJ
