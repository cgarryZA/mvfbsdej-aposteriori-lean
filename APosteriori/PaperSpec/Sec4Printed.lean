/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec4

/-!
# The estimate of the abstract and of §1 for every square-integrable adapted candidate

Statement and equation numbers refer to the a-posteriori paper at `3abc637a`. The abstract states
the equivalence of `Eπ` and `Dπ` "for a square-integrable adapted grid approximation", and §1
states (1.4) and its efficiency half for "a square-integrable adapted candidate"
`Θ̂ = (X̂, Ŷ, Ẑ, Û, M̂)`, with no condition on `M̂` beyond square integrability and adaptedness.
Such a candidate is given here by the states and integrands of a candidate `Θ ∈ 𝒮_π` together with
a square-integrable adapted process `M̂` on every backward coordinate; its estimator (1.3) and its
true discrete error (1.2) are the formulas of Definition 3.7 and (1.2) with `M̂` in place of the
martingale of `Θ`. The coefficients are read along the states, which do not involve `M̂`.

## Main definitions

* `APosteriori.PaperSpec.resYWith` — the cumulative backward residual path of Definition 3.7.
* `APosteriori.PaperSpec.epiWith` — the estimator (1.3).
* `APosteriori.PaperSpec.dpiWith` — the true discrete error (1.2).
* `APosteriori.PaperSpec.thm_discrete_printed` — (1.4) for every square-integrable adapted
  candidate.
* `APosteriori.PaperSpec.thm_eff_printed` — the efficiency half of (1.4) on arbitrary grids for
  every square-integrable adapted candidate.
-/

open MeasureTheory ProbabilityTheory MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori APosteriori.Spec

section Candidate

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n m : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}

/-- The cumulative backward residual path of Definition 3.7 on the backward coordinate `c` of the
tuple with the states and integrands of `Θ` and the process `M̂`:
`Cʸᵢ = Y_{i+1} − Y₀ + ∑_{j ≤ i} (f(t_j, Θ_j, Law Θ_j) τ − I_j (Z_j, U_j)) − M̂_{i+1}`. -/
noncomputable def resYWith (Θ : HVecCand D n m) (Mh : Fin m → Fin (N + 1) → Ω → ℝ)
    (C : Coeffs ν n m d) (T : ℝ) (i : Fin N) (c : Fin m) (ω : Ω) : ℝ :=
  Θ.Y c i.succ ω - Θ.Y c 0 ω
    + cum (fun j => D.τ * Θ.toTuple.evalF C T j c ω - D.incr j (Θ.Z c j) ω) i.succ
    - Mh c i.succ ω

/-- The estimator (1.3) of the tuple with the states and integrands of `Θ` and the process `M̂`,
for the coefficients `C` on the grid `t_i = i T / N` and the initial datum `ξ₀`:
`Eπ = E|X₀ − ξ₀|² + E|Y_N − g(X_N, Law X_N)|² + maxᵢ E|Cˣᵢ|² + maxᵢ E|Cʸᵢ|²`. -/
noncomputable def epiWith [NeZero N] (Θ : HVecCand D n m) (Mh : Fin m → Fin (N + 1) → Ω → ℝ)
    (C : Coeffs ν n m d) (T : ℝ) (ξ₀ : Fin n → Ω → ℝ) : ℝ :=
  ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ
    + ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG C c ω) ^ 2 ∂μ
    + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂μ)
    + Finset.univ.sup' Finset.univ_nonempty
        (fun i => ∑ c, ∫ ω, resYWith Θ Mh C T i c ω ^ 2 ∂μ)

/-- The true discrete error (1.2) of the tuple with the states and integrands of `Θ` and the
process `M̂` against the candidate `Θ'`:
`Dπ = maxₖ E|δXₖ|² + maxₖ E|δYₖ|² + ∑ᵢ τ (E|δZᵢ|²_F + E‖δUᵢ‖²_{L²(ν)}) + E|M̂_N − M'_N|²`. -/
noncomputable def dpiWith (Θ : HVecCand D n m) (Mh : Fin m → Fin (N + 1) → Ω → ℝ)
    (Θ' : HVecCand D n m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
      (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂μ)
    + Finset.univ.sup' Finset.univ_nonempty
      (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂μ)
    + ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂μ
    + ∑ c, ∫ ω, (Mh c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂μ

end Candidate

/-- The equivalence (1.4) as the abstract and §1 print it, for every square-integrable adapted
candidate, read in its weakest form: under the hypotheses of Theorem 4.1 there is a mesh
`τ₀ > 0` such that on every grid of `N` steps with `0 < τ = T / N < τ₀` at which Convention 3.1
holds, for every exact discrete solution `Θπ` with initial value `ξ₀` there are constants `c > 0`
and `C`, which may depend on all these data, with `c Eπ ≤ Dπ ≤ C Eπ` for every tuple with the
states and integrands of a candidate `Θ ∈ 𝒮_π` and a square-integrable adapted process `M̂`. -/
def thm_discrete_printed : Prop :=
  ∀ {Ω : Type} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
      Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C → T / N < τ₀ →
      ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θπ.IsScheme →
        Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
        ∃ c C' : ℝ, 0 < c ∧
          ∀ (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
            (Mh : Fin m → Fin (N + 1) → Ω → ℝ), (∀ k i, MemLp (Mh k i) 2 P) →
            (∀ k i, StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i]
              (Mh k i)) →
            c * epiWith Θ Mh C T (fun a ω => ξ₀ ω a) ≤ dpiWith Θ Mh Θπ.cand
              ∧ dpiWith Θ Mh Θπ.cand ≤ C' * epiWith Θ Mh C T (fun a ω => ξ₀ ω a)

/-- The efficiency half of (1.4) on arbitrary grids, as the abstract and §1 print it, for every
square-integrable adapted candidate, read in its weakest form: under all the hypotheses of
Theorem 4.1, monotonicity included (§1 lifts only the mesh restriction; the abstract lifts both),
on every grid of `N ≥ 1` steps with `τ = T / N > 0` at which Convention 3.1 holds, with no mesh
restriction, for every exact discrete solution `Θπ` with initial value `ξ₀` there is a constant
`C_eff`, which may depend on all these data, with `Eπ ≤ C_eff Dπ` for every tuple with the states
and integrands of a candidate `Θ ∈ 𝒮_π` and a square-integrable adapted process `M̂`. -/
def thm_eff_printed : Prop :=
  ∀ {Ω : Type} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N), Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C →
    ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θπ.IsScheme →
      Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
      ∃ Ceff : ℝ,
        ∀ (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
          (Mh : Fin m → Fin (N + 1) → Ω → ℝ), (∀ k i, MemLp (Mh k i) 2 P) →
          (∀ k i, StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i]
            (Mh k i)) →
          epiWith Θ Mh C T (fun a ω => ξ₀ ω a) ≤ Ceff * dpiWith Θ Mh Θπ.cand

end APosteriori.PaperSpec
