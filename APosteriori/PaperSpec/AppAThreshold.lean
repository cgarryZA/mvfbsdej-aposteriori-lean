/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec3

/-!
# Appendix A.3 of the a-posteriori paper: the threshold of Proposition 3.7

Statement and equation numbers refer to the a-posteriori paper at `9d76681b`. The basis, the grid
drivers, exact discrete solutions, Convention 3.1, `‖G‖`, `c_G` and the rank case are read as in
`APosteriori.PaperSpec.prop_pert` and `APosteriori.PaperSpec.prop_wp_exist`. Step (i) of
Appendix A.3 applies Proposition 3.5 along the homotopy with `L` replaced by
`L' = max(L, β₁‖G‖, β₂‖G‖, ‖G‖)` and `α` by `α_* = min(1, α)`, and calls the resulting threshold
`τ*_stab`; the proof of Proposition 3.7 closes with `τ₀ = τ_wp`. The proof of Lemma A.2 applies
Proposition 3.5 to two solutions of the scheme with sources, neither solving the unperturbed
scheme, so `τ*_stab` is the threshold of Proposition 3.5 in that two-source form.

## Main definitions

* `APosteriori.PaperSpec.TwoSourceStability` — Proposition 3.5 for two perturbed tuples, at
  given functions `τ_stab` and `C_stab`.
* `APosteriori.PaperSpec.app_wp_tau_wp` — Proposition 3.7 with `τ₀ = τ_wp`.
-/

open MeasureTheory ProbabilityTheory MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori APosteriori.Spec

universe u v w

/-- The two-source form of the stability estimate of Proposition 3.5 with the threshold `τ_stab`
and the constant `C_stab`, functions of `(L, T, ‖G‖, c_G, α, β₁, β₂)` and the rank case: the form
in which the proof of Lemma A.2 applies Proposition 3.5 ("to the solutions driven by `s¹` and
`s²`", "neither tuple need solve the unperturbed scheme; the perturbation data are `s¹ − s²`").
On the enlarged basis, for `n, m ≥ 1` and `T > 0`, if the coefficients with initial datum `ξ₀`
satisfy the joint Borel measurability of §2.3 and Assumptions 2.2–2.5 with constants `L, α, β₁, β₂`
and coupling matrix `G`, then `τ_stab > 0` at these data, and for every number of steps `N ≥ 1` with
`0 < τ = T / N < τ_stab` at which Convention 3.1 holds, every two tuples `Θ₁, Θ₂ ∈ 𝒮_π` solving the
perturbed scheme of Proposition 3.5 with perturbation data `pert₁, pert₂`, the coefficients
evaluated along each at its own laws, the initial value of `Θ₁` being `ξ₀`, satisfy
`max E|δXₖ|² + max E|δYₖ|² + ∑ᵢ τ (E|δZᵢ|²_F + E‖δUᵢ‖²) + E|δM_N|²
  ≤ C_stab (E|δX₀|² + E|ζ₂ − ζ₁|² + 𝒫(pert₂ − pert₁))`, with `δ` the difference of `Θ₁` and
`Θ₂`, the left-hand side being the true discrete error of `Θ₁` against `Θ₂`. -/
def TwoSourceStability (τs Cs : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ordering → ℝ) : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    0 < τs L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n)
    ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
      Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C →
      T / N < τs L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) →
      ∀ (Θ₁ Θ₂ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
        (pert₁ pert₂ : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
        Θ₁.IsPerturbedScheme pert₁ → Θ₁.Follows C T →
        (∀ a, (Θ₁.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
        Θ₂.IsPerturbedScheme pert₂ → Θ₂.Follows C T →
        Θ₁.cand.Dpi Θ₂.cand
          ≤ Cs L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n)
            * (∑ a, ∫ ω, ((Θ₁.fwd a).X 0 ω - (Θ₂.fwd a).X 0 ω) ^ 2 ∂P
              + ∑ c, ∫ ω, ((pert₂.bwd c).ζ ω - (pert₁.bwd c).ζ ω) ^ 2 ∂P
              + ∑ i, T / N * (∑ a, ∫ ω, ((pert₂.fwd a).χ i ω - (pert₁.fwd a).χ i ω) ^ 2 ∂P
                + ∑ a, ∫ ω, ‖(pert₂.fwd a).γ i ω - (pert₁.fwd a).γ i ω‖ ^ 2 ∂P
                + ∑ c, ∫ ω, ((pert₂.bwd c).φ i ω - (pert₁.bwd c).φ i ω) ^ 2 ∂P))

/-- Appendix A.3, the threshold of Proposition 3.7 ("Collecting the three restrictions met so
far, take `τ < τ_wp := min{τ*_stab, 1/(‖G‖√(β₁β₂)), 1}`, the middle entry read as `+∞` when
`β₁β₂ = 0`", and "proving Proposition 3.7 with `τ₀ = τ_wp`"), with `τ*_stab` the threshold of
Proposition 3.5 in the two-source form of `TwoSourceStability`, in which Lemma A.2 uses it. There
are functions `τ_stab` and `C_stab` of `(L, T, ‖G‖, c_G, α, β₁, β₂)` and the rank case for which
`TwoSourceStability` holds; and for all such functions: under the hypotheses of Proposition 3.7,
with `L' = max(L, β₁‖G‖, β₂‖G‖, ‖G‖)`, `τ*_stab = τ_stab(L', T, ‖G‖, c_G, min(1, α), β₁, β₂)` at
the rank case of `G`, and `τ_wp` as printed, `τ_wp > 0`, and for every number of steps `N ≥ 1`
with `0 < τ = T / N < τ_wp` at which Convention 3.1 holds the discrete Euler scheme has an exact
discrete solution `Θπ ∈ 𝒮_π` with initial value `ξ₀`. -/
def app_wp_tau_wp : Prop :=
  (∃ τs Cs : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ordering → ℝ, TwoSourceStability.{u, v, w} τs Cs)
  ∧ ∀ τs Cs : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ordering → ℝ, TwoSourceStability.{u, v, w} τs Cs →
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    let L' := max L (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖)
    let τstab := τs L' T ‖GX G‖ (sMin G ^ 2)⁻¹ (min 1 α) β₁ β₂ (compare m n)
    let τwp := if β₁ * β₂ = 0 then min τstab 1
      else min (min τstab (1 / (‖GX G‖ * Real.sqrt (β₁ * β₂)))) 1
    0 < τwp ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
      Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C → T / N < τwp →
      ∃ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
        Θπ.IsScheme ∧ Θπ.Follows C T ∧ ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a

end APosteriori.PaperSpec
