/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.Benchmark
import APosteriori.EnlGridDrivers

/-!
# Section 6.1.1 of the a-posteriori paper: the exact discrete reference

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`. The standing setting
is that of `APosteriori.PaperSpec.rem_exact_effectivity`: a Brownian motion of dimension `d`
and an independent Poisson random measure with intensity `dt ν(de)`, the augmented filtration with
an independent initial σ-field, and the uniform grid of `N ≥ 1` steps of size `τ = T / N > 0`,
whose discrete drivers are `levyL2GridDriversEnl`. An exact discrete solution is a vector tuple
solving the scheme and following the coefficients. The linear benchmark of §6.1.1 has, with
`G ∈ ℝ^{m×n}` and `G⁺G` the orthogonal projector onto `(ker G)^⊥`,

`b = ā G⁺G 𝔼X − β₁ Gᵀ Y`, `σ = σ₀ − β₁ Gᵀ Z`, `h = h₀ − β₁ Gᵀ U`, `f = β₂ G X + c̄ G 𝔼X`,
`g = G X + Ḡ G 𝔼X`,

and `Pᵢ` is the backward matrix Riccati recursion `P_N = G`,
`Pᵢ = (I + β₁ τ P_{i+1} Gᵀ)⁻¹ (P_{i+1} + β₂ τ G)`. The Brownian integrand `Zᵢ` of a solution is
the `m × d` matrix whose row `c` is the Brownian component of the integrand of the backward
coordinate `c`, and its jump integrand `Uᵢ(e) ∈ ℝᵐ` has coordinate `c` the jump component of that
integrand at the mark `e`.

## Main definitions

* `APosteriori.PaperSpec.sec8_riccati_affine` — the affine relation `Yᵢ = Pᵢ Xᵢ + pᵢ`.
* `APosteriori.PaperSpec.sec8_riccati_centred` — `𝔼Xᵢ = 𝔼Yᵢ = 0` and `pᵢ ≡ 0` for a centred
  initial datum, on every grid.
* `APosteriori.PaperSpec.sec8_riccati_feedback` — the feedback systems
  `(I + β₁ P_{i+1} Gᵀ) Zᵢ = P_{i+1} σ₀`, `(I + β₁ P_{i+1} Gᵀ) Uᵢ = P_{i+1} h₀`.
* `APosteriori.PaperSpec.sec8_riccati_feedback_explicit` — their solutions
  `Zᵢ = (I + β₁ P_{i+1} Gᵀ)⁻¹ P_{i+1} σ₀`, `Uᵢ = (I + β₁ P_{i+1} Gᵀ)⁻¹ P_{i+1} h₀`.
* `APosteriori.PaperSpec.sec8_riccati_solvable` — `P_{i+1} Gᵀ` is symmetric positive
  semidefinite, `I + β₁ P_{i+1} Gᵀ` has eigenvalues at least `1`, and both systems are uniquely
  solvable.
* `APosteriori.PaperSpec.sec8_riccati_invertible` — `I + β₁ τ P_{i+1} Gᵀ` and
  `I + β₁ P_{i+1} Gᵀ` are invertible.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori

universe u v w

/-- §6.1.1, the affine relation of the exact discrete reference. For the linear benchmark with
`β₁, β₂ ≥ 0` on the uniform grid `τ = T / N`, with `Pᵢ` the backward matrix Riccati recursion, every
exact discrete solution has, at every node `i`, `Yᵢ = Pᵢ Xᵢ + pᵢ` almost surely for a deterministic
`pᵢ ∈ ℝᵐ`. -/
def sec8_riccati_affine : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (Pr : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ)
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    0 ≤ β₁ → 0 ≤ β₂ → Pr (Fin.last N) = G →
    (∀ i : Fin N, Pr i.castSucc
      = (1 + (β₁ * (T / N)) • (Pr i.succ * Gᵀ))⁻¹ * (Pr i.succ + (β₂ * (T / N)) • G)) →
    Θ.IsScheme → Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    ∀ i : Fin (N + 1), ∃ p : Fin m → ℝ, ∀ c,
      (Θ.bwd c).Y i =ᵐ[P] fun ω => ∑ a, Pr i c a * (Θ.fwd a).X i ω + p c

/-- §6.1.1, the feedback systems of the exact discrete reference. Under the hypotheses of
`sec8_riccati_affine`, every exact discrete solution has, at every step `i`, almost surely,
`(I + β₁ P_{i+1} Gᵀ) Zᵢ = P_{i+1} σ₀`, with `σ₀` read as an `n × d` matrix, and
`(I + β₁ P_{i+1} Gᵀ) Uᵢ(e) = P_{i+1} h₀(e)` for `ν`-almost every mark `e`. -/
def sec8_riccati_feedback : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (Pr : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ)
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    0 ≤ β₁ → 0 ≤ β₂ → Pr (Fin.last N) = G →
    (∀ i : Fin N, Pr i.castSucc
      = (1 + (β₁ * (T / N)) • (Pr i.succ * Gᵀ))⁻¹ * (Pr i.succ + (β₂ * (T / N)) • G)) →
    Θ.IsScheme → Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    ∀ i : Fin N, ∀ᵐ ω ∂P,
      (1 + β₁ • (Pr i.succ * Gᵀ)) * Matrix.of (fun c j => ((Θ.bwd c).Z i ω).fst j)
          = Pr i.succ * Matrix.of (fun a j => σ₀ (a, j))
        ∧ ∀ᵐ e ∂ν, (1 + β₁ • (Pr i.succ * Gᵀ)) *ᵥ (fun c => ((Θ.bwd c).Z i ω).snd e)
          = Pr i.succ *ᵥ (h₀ e).ofLp

/-- §6.1.1, the explicit feedback of the exact discrete reference. Under the hypotheses of
`sec8_riccati_affine`, every exact discrete solution has, at every step `i`, almost surely,
`Zᵢ = (I + β₁ P_{i+1} Gᵀ)⁻¹ P_{i+1} σ₀` and `Uᵢ(e) = (I + β₁ P_{i+1} Gᵀ)⁻¹ P_{i+1} h₀(e)` for
`ν`-almost every mark `e`. -/
def sec8_riccati_feedback_explicit : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (Pr : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ)
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    0 ≤ β₁ → 0 ≤ β₂ → Pr (Fin.last N) = G →
    (∀ i : Fin N, Pr i.castSucc
      = (1 + (β₁ * (T / N)) • (Pr i.succ * Gᵀ))⁻¹ * (Pr i.succ + (β₂ * (T / N)) • G)) →
    Θ.IsScheme → Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    ∀ i : Fin N, ∀ᵐ ω ∂P,
      Matrix.of (fun c j => ((Θ.bwd c).Z i ω).fst j)
          = (1 + β₁ • (Pr i.succ * Gᵀ))⁻¹ * Pr i.succ * Matrix.of (fun a j => σ₀ (a, j))
        ∧ ∀ᵐ e ∂ν, (fun c => ((Θ.bwd c).Z i ω).snd e)
          = ((1 + β₁ • (Pr i.succ * Gᵀ))⁻¹ * Pr i.succ) *ᵥ (h₀ e).ofLp

/-- §6.1.1, unique solvability of the feedback systems. On a uniform grid `τ = T / N > 0`, for
`β₁, β₂ ≥ 0` and `Pᵢ` the backward matrix Riccati recursion, at every step `i` the matrix
`P_{i+1} Gᵀ` is symmetric positive semidefinite, `I + β₁ P_{i+1} Gᵀ` has its eigenvalues (real,
by symmetry) at least `1`, the system
`(I + β₁ P_{i+1} Gᵀ) Z = P_{i+1} σ₀` has exactly one solution `Z ∈ ℝ^{m×d}`, and the system
`(I + β₁ P_{i+1} Gᵀ) U(e) = P_{i+1} h₀(e)`, `ν`-almost every `e`, has exactly one solution
`U ∈ L²(ν; ℝᵐ)`. -/
def sec8_riccati_solvable : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) (T : ℝ) (N : ℕ) [NeZero N], 0 < T / N →
    ∀ {n m d : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (Pr : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ),
    0 ≤ β₁ → 0 ≤ β₂ → Pr (Fin.last N) = G →
    (∀ i : Fin N, Pr i.castSucc
      = (1 + (β₁ * (T / N)) • (Pr i.succ * Gᵀ))⁻¹ * (Pr i.succ + (β₂ * (T / N)) • G)) →
    ∀ i : Fin N, (Pr i.succ * Gᵀ).PosSemidef
      ∧ (∀ x ∈ spectrum ℝ (1 + β₁ • (Pr i.succ * Gᵀ)), 1 ≤ x)
      ∧ (∃! Z : Matrix (Fin m) (Fin d) ℝ,
          (1 + β₁ • (Pr i.succ * Gᵀ)) * Z = Pr i.succ * Matrix.of (fun a j => σ₀ (a, j)))
      ∧ ∃! U : Lp (EuclideanSpace ℝ (Fin m)) 2 ν, ∀ᵐ e ∂ν,
          (1 + β₁ • (Pr i.succ * Gᵀ)) *ᵥ (U e).ofLp = Pr i.succ *ᵥ (h₀ e).ofLp

/-- §6.1.1, the centred benchmark has zero means and no offset ("By centring and uniqueness,
`𝔼Xᵢ = 𝔼Yᵢ = 0`, and hence `pᵢ = 0`"). In the standing setting, for the linear benchmark with
nonnegative coefficients `ā, c̄, ḡ, κ_F, κ_B ≥ 0` (`Gbar = ḡ`, `β₁ = κ_F`, `β₂ = κ_B`), on every
uniform grid `τ = T / N > 0`, every exact discrete solution whose initial datum
`ξ₀ ∈ L²(Ω, 𝒢₀; ℝⁿ)` is centred, `𝔼ξ₀ = 0`, has `𝔼Xᵢ = 0` and `𝔼Yᵢ = 0` at every node, and
`Yᵢ = Pᵢ Xᵢ` almost surely at every node, `Pᵢ` the backward matrix Riccati recursion. -/
def sec8_riccati_centred : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (ξ₀ : Fin n → Ω → ℝ) (Pr : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ)
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    0 ≤ abar → 0 ≤ cbar → 0 ≤ Gbar → 0 ≤ β₁ → 0 ≤ β₂ →
    (∀ a, MemLp (ξ₀ a) 2 P) → (∀ a, StronglyMeasurable[𝒢₀] (ξ₀ a)) →
    (∀ a, ∫ ω, ξ₀ a ω ∂P = 0) → Pr (Fin.last N) = G →
    (∀ i : Fin N, Pr i.castSucc
      = (1 + (β₁ * (T / N)) • (Pr i.succ * Gᵀ))⁻¹ * (Pr i.succ + (β₂ * (T / N)) • G)) →
    Θ.IsScheme → Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    (∀ a, (Θ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
    (∀ (i : Fin (N + 1)) (a : Fin n), ∫ ω, (Θ.fwd a).X i ω ∂P = 0)
      ∧ (∀ (i : Fin (N + 1)) (c : Fin m), ∫ ω, (Θ.bwd c).Y i ω ∂P = 0)
      ∧ ∀ (i : Fin (N + 1)) (c : Fin m),
        (Θ.bwd c).Y i =ᵐ[P] fun ω => ∑ a, Pr i c a * (Θ.fwd a).X i ω

/-- §6.1.1, the matrices inverted in the exact discrete reference ("Both matrices inverted above
are invertible along the positive Riccati branch"). On a uniform grid `τ = T / N > 0`, for
`κ_F, κ_B ≥ 0` (`β₁ = κ_F`, `β₂ = κ_B`) and `Pᵢ` the backward matrix Riccati recursion
`P_N = G`, `Pᵢ = (I + κ_F τ P_{i+1} Gᵀ)⁻¹ (P_{i+1} + κ_B τ G)`, at every step `i` the matrix
`I + κ_F τ P_{i+1} Gᵀ` of the recursion (6.2) and the matrix `I + κ_F P_{i+1} Gᵀ` of the solved
integrands are invertible. -/
def sec8_riccati_invertible : Prop :=
  ∀ (T : ℝ) (N : ℕ) [NeZero N], 0 < T / N →
    ∀ {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ)
    (Pr : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ),
    0 ≤ β₁ → 0 ≤ β₂ → Pr (Fin.last N) = G →
    (∀ i : Fin N, Pr i.castSucc
      = (1 + (β₁ * (T / N)) • (Pr i.succ * Gᵀ))⁻¹ * (Pr i.succ + (β₂ * (T / N)) • G)) →
    ∀ i : Fin N, IsUnit (1 + (β₁ * (T / N)) • (Pr i.succ * Gᵀ))
      ∧ IsUnit (1 + β₁ • (Pr i.succ * Gᵀ))

end APosteriori.PaperSpec
