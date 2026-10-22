/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppA
import APosteriori.PaperSpec.AppAThreshold

/-!
# Appendix A.3(ii) of the a-posteriori paper: the linear base case

Statement and equation numbers refer to the a-posteriori paper at `0f005307`. The linear endpoint
`E₀` of the homotopy is the scheme of the linear monotone generator
`(−β₁G*y, −β₁G*z, −β₁G*u, β₂Gx, Gx)` (`linearGenerator`). Its source-to-solution bound is
obtained from Proposition 3.5 with the uniform constants of step (i), `L' = max(L, β₁‖G‖, β₂‖G‖,
‖G‖)` and `min(1, α)`, below the threshold `τ*_stab` of that step, read in the two-source form
`APosteriori.PaperSpec.TwoSourceStability` as in `APosteriori.PaperSpec.app_wp_tau_wp`.

## Main definitions

* `APosteriori.PaperSpec.app_wp_linear_base_stab` — Appendix A.3(ii): solvability of `E₀` on
  every grid, and below `τ*_stab` well-posedness and the source-to-solution bound.
-/

open MeasureTheory ProbabilityTheory MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori APosteriori.Spec

universe u v w

/-- Appendix A.3(ii), the linear base case ("The resolvents above and the finite backward
recursion for `pᵢ` give square-integrable adapted `pᵢ, Zᵢ, Uᵢ` and admissible `Mᵢ` for every
square-integrable source. Substituting `Yᵢ = PᵢXᵢ + pᵢ` into the forward recursion completes the
tuple `Θ ∈ 𝒮_π`. ... For `τ < τ*_stab`, applying Proposition 3.5 to this zero solution and the
constructed tuple, with the uniform constants from step (i), gives
`‖Θ‖²_{𝒮_π} ≤ C (E|ξ₀|² + E|ζ|² + 𝒫)`, where `C` is independent of `τ, N`"). For all functions
`τ_stab` and `C_stab` of `(L, T, ‖G‖, c_G, α, β₁, β₂)` and the rank case for which
`TwoSourceStability` holds: under the hypotheses of Theorem 3.6, with
`L' = max(L, β₁‖G‖, β₂‖G‖, ‖G‖)`, `τ*_stab = τ_stab(L', T, ‖G‖, c_G, min(1, α), β₁, β₂)` and
`C = C_stab(L', T, ‖G‖, c_G, min(1, α), β₁, β₂)` at the rank case of `G`, on every grid the scheme
of the linear generator has, for every square-integrable adapted source `s` and every
square-integrable `ℱ₀`-measurable initial datum, a solution with that initial value; and on every
grid with `0 < τ = T / N < τ*_stab` at which Convention 3.1 holds, that scheme is well posed and
every solution `Θ` with source `s` satisfies
`max E|Xₖ|² + max E|Yₖ|² + ∑ᵢ τ (E|Zᵢ|²_F + E‖Uᵢ‖²) + E|M_N|² ≤ C (E|X₀|² + E|ζ|² + 𝒫(s))`. -/
def app_wp_linear_base_stab : Prop :=
  ∀ τs Cs : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ordering → ℝ, TwoSourceStability.{u, v, w} τs Cs →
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
    let K := Cs L' T ‖GX G‖ (sMin G ^ 2)⁻¹ (min 1 α) β₁ β₂ (compare m n)
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
    (∀ (s : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) (ξ : Fin n → Ω → ℝ),
      (∀ a, MemLp (ξ a) 2 P) →
      (∀ a, StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] (ξ a)) →
      ∃ Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
        Θ.Solves (linearGenerator G β₁ β₂ : Coeffs ν n m d) T s ∧ ∀ a, (Θ.fwd a).X 0 =ᵐ[P] ξ a)
    ∧ (Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C → T / N < τstab →
      GridWP (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N)
        (linearGenerator G β₁ β₂ : Coeffs ν n m d) T
      ∧ ∀ (s : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
        (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
        Θ.Solves (linearGenerator G β₁ β₂ : Coeffs ν n m d) T s →
        Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ a, ∫ ω, (Θ.fwd a).X k ω ^ 2 ∂P)
          + Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ c, ∫ ω, (Θ.bwd c).Y k ω ^ 2 ∂P)
          + (∑ i, (T / N) * ∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂P)
          + (∑ c, ∫ ω, (Θ.bwd c).M (Fin.last N) ω ^ 2 ∂P)
          ≤ K * ((∑ a, ∫ ω, (Θ.fwd a).X 0 ω ^ 2 ∂P) + s.pζ + s.normSq))

end APosteriori.PaperSpec
