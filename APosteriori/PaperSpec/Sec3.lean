/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.EnlGridDrivers
import APosteriori.Spec.Convention31

/-!
# Section 3 of the a-posteriori paper: stability and discrete well-posedness

Statement and definition numbers refer to the a-posteriori paper at `3d0a2127`. The basis, the
grid drivers, exact discrete solutions, Convention 3.1, `‖G‖` and `c_G` are read as in
`APosteriori.PaperSpec.thm_rel`. The squared norm `‖Θ − Θ'‖²_{𝒮_π}` of two discrete tuples is the
true discrete error of (1.2) of one against the other (`CoupledFBSDEJ.HVecCand.Dpi` of their
candidates), and two solutions are equal when all their components agree almost surely. The
perturbation data of Proposition 3.4 are `CoupledFBSDEJ.HVecPert`, a forward defect `(χ, γ)` for
each forward coordinate and a backward defect `(φ, ζ)` for each backward coordinate, and a tuple
solving the perturbed scheme (3.4)–(3.5) is `CoupledFBSDEJ.HVecTuple.IsPerturbedScheme`. A
constant said to depend only on `L, T, ‖G‖, c_G, α, β₁, β₂` is a function of these seven reals,
quantified before the model.

## Main definitions

* `APosteriori.PaperSpec.prop_pert` — Proposition 3.4.
* `APosteriori.PaperSpec.prop_pert_two` — Proposition 3.4, two perturbed solutions.
* `APosteriori.PaperSpec.prop_wp_exist` — Theorem 3.5.
* `APosteriori.PaperSpec.thm_wp` — Theorem 3.5.
-/
open MeasureTheory ProbabilityTheory MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori APosteriori.Spec

universe u v w

/-- Proposition 3.4 (coefficient-perturbation stability). There are functions `τ_stab` and
`C_stab` of `(L, T, ‖G‖, c_G, α, β₁, β₂)` such that: on the enlarged basis, for `n, m ≥ 1` and
`T > 0`, if the coefficients with initial datum `ξ₀` satisfy the joint Borel measurability of
§2.2 and (A1)–(A4) with constants `L, α, β₁, β₂` and coupling matrix `G`, then `τ_stab > 0` at
these data, and for every number of steps `N ≥ 1` with `0 < τ = T / N < τ_stab` at which
Convention 3.1 holds, every exact discrete solution `Θπ` with initial value `ξ₀`, all
perturbation data — `ℱ_{tᵢ}`-measurable square-integrable `χᵢ ∈ ℝⁿ`, `(γᵢ, ηᵢ)` (the rows of
`γᵢ ∈ ℝ^{n×d}` with the coordinates of `ηᵢ ∈ L²(ν; ℝⁿ)`), `φᵢ ∈ ℝᵐ` and an `ℱ_T`-measurable
square-integrable `ζ ∈ ℝᵐ` — and every tuple `Θ' ∈ 𝒮_π` solving the perturbed scheme
`ΔX'ᵢ = (b'ᵢ + χᵢ) τ + Iᵢ(σ'ᵢ + γᵢ, h'ᵢ + ηᵢ)`,
`ΔY'ᵢ = −(f'ᵢ − φᵢ) τ + Iᵢ(Z'ᵢ, U'ᵢ) + ΔM'ᵢ`, `Y'_N = g(X'_N, Law X'_N) + ζ`, with the
coefficients evaluated along `Θ'` at its own laws:
`max E|δXₖ|² + max E|δYₖ|² + ∑ᵢ τ (E|δZᵢ|²_F + E‖δUᵢ‖²) + E|δM_N|²
  ≤ C_stab (E|δX₀|² + E|ζ|² + 𝒫)`, with
`𝒫 = ∑ᵢ τ E[|χᵢ|² + |γᵢ|²_F + ‖ηᵢ‖² + |φᵢ|²]`. -/
def prop_pert : Prop :=
  ∃ τs Cs : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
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
    0 < τs L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂
    ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
      Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C →
      T / N < τs L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ →
      ∀ (Θπ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
        (pert : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m), Θπ.IsScheme →
        Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
        Θ'.IsPerturbedScheme pert → Θ'.Follows C T →
        Θπ.cand.Dpi Θ'.cand
          ≤ Cs L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂
            * (∑ a, ∫ ω, ((Θπ.fwd a).X 0 ω - (Θ'.fwd a).X 0 ω) ^ 2 ∂P
              + ∑ c, ∫ ω, (pert.bwd c).ζ ω ^ 2 ∂P
              + ∑ i, T / N * (∑ a, ∫ ω, (pert.fwd a).χ i ω ^ 2 ∂P
                + ∑ a, ∫ ω, ‖(pert.fwd a).γ i ω‖ ^ 2 ∂P + ∑ c, ∫ ω, (pert.bwd c).φ i ω ^ 2 ∂P))

/-- Proposition 3.4, two perturbed solutions ("The same estimate holds for two perturbed solutions
of (3.4)–(3.5), with `δ` denoting their difference, `ζ` replaced by the difference of their
terminal perturbations, and `𝒫` by the squared norm of the difference of their interior
perturbations"). There are functions `τ_stab` and `C_stab` of `(L, T, ‖G‖, c_G, α, β₁, β₂)` such
that: on the enlarged basis, for `n, m ≥ 1` and `T > 0`, if the coefficients with initial datum
`ξ₀` satisfy the joint Borel measurability of §2.2 and (A1)–(A4) with constants `L, α, β₁, β₂`
and coupling matrix `G`, then `τ_stab > 0` at these data, and for every number of steps `N ≥ 1`
with `0 < τ = T / N < τ_stab` at which Convention 3.1 holds, all perturbation data `pert₁, pert₂`
and all tuples `Θ₁, Θ₂ ∈ 𝒮_π` solving the perturbed scheme (3.4)–(3.5) with `pert₁` and `pert₂`,
the coefficients evaluated along each at its own laws:
`max E|δXₖ|² + max E|δYₖ|² + ∑ᵢ τ (E|δZᵢ|²_F + E‖δUᵢ‖²) + E|δM_N|²
  ≤ C_stab (E|δX₀|² + E|ζ₂ − ζ₁|² + 𝒫(pert₂ − pert₁))`, with `δ` the difference of `Θ₁` and
`Θ₂` and
`𝒫(pert₂ − pert₁) = ∑ᵢ τ E[|χ²ᵢ − χ¹ᵢ|² + |γ²ᵢ − γ¹ᵢ|²_F + ‖η²ᵢ − η¹ᵢ‖² + |φ²ᵢ − φ¹ᵢ|²]`. -/
def prop_pert_two : Prop :=
  ∃ τs Cs : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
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
    0 < τs L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂
    ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
      Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C →
      T / N < τs L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ →
      ∀ (Θ₁ Θ₂ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
        (pert₁ pert₂ : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
        Θ₁.IsPerturbedScheme pert₁ → Θ₁.Follows C T →
        Θ₂.IsPerturbedScheme pert₂ → Θ₂.Follows C T →
        Θ₁.cand.Dpi Θ₂.cand
          ≤ Cs L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂
            * (∑ a, ∫ ω, ((Θ₁.fwd a).X 0 ω - (Θ₂.fwd a).X 0 ω) ^ 2 ∂P
              + ∑ c, ∫ ω, ((pert₂.bwd c).ζ ω - (pert₁.bwd c).ζ ω) ^ 2 ∂P
              + ∑ i, T / N * (∑ a, ∫ ω, ((pert₂.fwd a).χ i ω - (pert₁.fwd a).χ i ω) ^ 2 ∂P
                + ∑ a, ∫ ω, ‖(pert₂.fwd a).γ i ω - (pert₁.fwd a).γ i ω‖ ^ 2 ∂P
                + ∑ c, ∫ ω, ((pert₂.bwd c).φ i ω - (pert₁.bwd c).φ i ω) ^ 2 ∂P))

/-- Theorem 3.5 (existence by continuation). On the enlarged basis, for `n, m ≥ 1` and
`T > 0`, if the coefficients with initial datum `ξ₀` satisfy the joint Borel measurability of §2.2
and (A1)–(A4) with constants `L, α, β₁, β₂` and coupling matrix `G`, there is `τ₀ > 0`
such that for every number of steps `N ≥ 1` with `0 < τ = T / N < τ₀` at which Convention 3.1 holds,
the discrete Euler scheme has an exact discrete solution `Θπ ∈ 𝒮_π` with initial value `ξ₀`. -/
def prop_wp_exist : Prop :=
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
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
      Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C → T / N < τ₀ →
      ∃ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
        Θπ.IsScheme ∧ Θπ.Follows C T ∧ ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a

/-- Theorem 3.5 (discrete well-posedness). On the enlarged basis, for `n, m ≥ 1` and `T > 0`, if
the coefficients with initial datum `ξ₀` satisfy the joint Borel measurability of §2.2 and
(A1)–(A4) with constants `L, α, β₁, β₂` and coupling matrix `G`, there is `τ₀ > 0` such
that for every number of steps `N ≥ 1` with `0 < τ = T / N < τ₀` at which Convention 3.1 holds, the
discrete Euler scheme has an exact discrete solution `Θπ ∈ 𝒮_π` with initial value `ξ₀`, and every
exact discrete solution with initial value `ξ₀` agrees with `Θπ` almost surely in all its
components. -/
def thm_wp : Prop :=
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
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
      Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C → T / N < τ₀ →
      ∃ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
        Θπ.IsScheme ∧ Θπ.Follows C T ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a)
        ∧ ∀ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θ'.IsScheme →
          Θ'.Follows C T → (∀ a, (Θ'.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
          (∀ a k, (Θ'.fwd a).X k =ᵐ[P] (Θπ.fwd a).X k)
            ∧ (∀ c k, (Θ'.bwd c).Y k =ᵐ[P] (Θπ.bwd c).Y k)
            ∧ (∀ c i, (Θ'.bwd c).Z i =ᵐ[P] (Θπ.bwd c).Z i)
            ∧ ∀ c k, (Θ'.bwd c).M k =ᵐ[P] (Θπ.bwd c).M k

end APosteriori.PaperSpec
