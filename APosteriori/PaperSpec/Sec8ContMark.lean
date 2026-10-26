/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.Benchmark
import APosteriori.EnlGridDrivers
import APosteriori.CutoffCompletion
import LevyStochCalc.Poisson.CompensatedProfile

/-!
# §6.1.4 of the a-posteriori paper: the continuous-mark benchmark

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`. The continuous-mark
benchmark is the linear benchmark (`benchCoeffs`) at `n = m = 1`, `G = 1`, over the marks
`E = [0, 1]` with `ν(de) = Λ de`, with the jump coefficient `h(e) = h₀ χ(e) − β₁ U(e)`,
`χ(e) = 1 + (√2/2) cos(πe)`. Candidate jump integrands are represented in the cosine basis
`φ₀ = 1`, `φⱼ(e) = √2 cos(jπe)` (`cosBasis`).

## Main definitions

* `APosteriori.PaperSpec.sec8_contmark_reference` — `Yᵢ = Aᵢ Xᵢ + pᵢ` with the scalar Riccati
  recursion `A`, and `Uᵢ(e) = A_{i+1} h₀ χ(e) / (1 + β₁ A_{i+1})`, which depends nontrivially on
  the mark.
* `APosteriori.PaperSpec.sec8_contmark_basis` — the cosine basis has the Gram matrix `Λ I` in
  `L²(ν)`, `χ = φ₀ + ½ φ₁`, and `φⱼ` is orthogonal to `χ` for `j ≥ 2`.
* `APosteriori.PaperSpec.sec8_contmark_isometry` — the compensated-Poisson isometry on a grid
  cell.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori

universe u w

/-- §6.1.4, the exact discrete reference of the continuous-mark benchmark ("Because the
compensated integral has zero conditional mean, the affine coefficient `A_i` satisfies the
Riccati recursion of Section 6.1.1. The exact jump integrand is
`U_i(e) = A_{i+1} h_0 χ(e) / (1 + β_1 A_{i+1})`, an element of `L²_ν` per step, depending
nontrivially on the mark `e`"). For a σ-finite mark measure `ν` on `ℝ` and the linear benchmark
at `n = m = 1`, `G = 1`, `β₁, β₂ ≥ 0`, any `ā, c̄, Ḡ` and `σ₀`, on the uniform grid `τ = T / N`,
with a jump floor `h₀ ∈ L²(ν)` equal to `h χ` `ν`-almost everywhere: let `A_N = 1`,
`Aᵢ = (A_{i+1} + τ β₂) / (1 + τ β₁ A_{i+1})`. Then every exact discrete solution has
`Yᵢ = Aᵢ Xᵢ + pᵢ` almost surely for some `pᵢ ∈ ℝ` at every node, and, almost surely,
`Uᵢ(e) = A_{i+1} h χ(e) / (1 + β₁ A_{i+1})` for `ν`-almost every `e` at every step; and if
moreover `ν = Λ de` on `E = [0, 1]` with `Λ > 0` and `h ≠ 0`, then at every step, almost surely,
`e ↦ Uᵢ(e)` is not `ν`-almost everywhere equal to a constant. -/
def sec8_contmark_reference : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (ν : Measure ℝ)
    [SigmaFinite ν] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, 0, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (abar cbar Gbar β₁ β₂ h : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d))
    (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (A : Fin (N + 1) → ℝ)
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
    0 ≤ β₁ → 0 ≤ β₂ → A (Fin.last N) = 1 →
    (∀ i : Fin N, A i.castSucc = (A i.succ + T / N * β₂) / (1 + T / N * β₁ * A i.succ)) →
    (∀ᵐ e ∂ν, h₀ e 0 = h * (1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e))) →
    Θ.IsScheme →
    Θ.Follows (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    (∀ k : Fin (N + 1), ∃ p : ℝ, (Θ.bwd 0).Y k =ᵐ[P] fun ω => A k * (Θ.fwd 0).X k ω + p)
    ∧ (∀ i : Fin N, ∀ᵐ ω ∂P, ∀ᵐ e ∂ν, ((Θ.bwd 0).Z i ω).snd e
      = A i.succ * h / (1 + β₁ * A i.succ) * (1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e)))
    ∧ ∀ Λ : ℝ, 0 < Λ → ν = ENNReal.ofReal Λ • volume.restrict (Set.Icc (0 : ℝ) 1) → h ≠ 0 →
      ∀ i : Fin N, ∀ᵐ ω ∂P, ¬ ∃ r : ℝ, ∀ᵐ e ∂ν, ((Θ.bwd 0).Z i ω).snd e = r

/-- §6.1.4, the cosine basis and the off-profile directions ("Candidate `U`-fields are
represented in the orthonormal cosine basis of `L²([0,1], de)`, so their `L²_ν` norms ... are
computed exactly in that basis. Besides perturbing along `χ`, we perturb along a basis direction
orthogonal to it. Such an off-profile error changes the shape of `U_i(e)` while leaving its
component along the exact profile intact"). For `Λ > 0` and `ν = Λ de` on `[0, 1]`: every `φⱼ`
lies in `L²(ν)` and `∫ φⱼ φₖ dν = Λ δⱼₖ`; `χ = φ₀ + ½ φ₁`; and `∫ φⱼ χ dν = 0` for `j ≥ 2`. -/
def sec8_contmark_basis : Prop :=
  ∀ Λ : ℝ, 0 < Λ →
    (∀ j : ℕ, MemLp (cosBasis j) 2 (ENNReal.ofReal Λ • volume.restrict (Set.Icc (0 : ℝ) 1)))
    ∧ (∀ j k : ℕ, ∫ e, cosBasis j e * cosBasis k e
        ∂(ENNReal.ofReal Λ • volume.restrict (Set.Icc (0 : ℝ) 1)) = if j = k then Λ else 0)
    ∧ (∀ e : ℝ, 1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e)
        = cosBasis 0 e + 1 / 2 * cosBasis 1 e)
    ∧ ∀ j : ℕ, 2 ≤ j → ∫ e, cosBasis j e * (1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e))
        ∂(ENNReal.ofReal Λ • volume.restrict (Set.Icc (0 : ℝ) 1)) = 0

/-- §6.1.4, the compensated-Poisson isometry ("Its contribution to `Eπ` is determined by the
compensated-Poisson isometry `E[(∫_E g(e) ΔÑ_i(de))²] = τ ‖g‖²_{L²_ν}`"). For a σ-finite mark
measure `ν` on `ℝ`, a Lévy driver with intensity `ν`, the uniform grid `τ = T / N` with `T ≥ 0`,
every step `i` and every `g ∈ L²(ν)`, the compensated integral of `g` against the driver's Poisson
random measure over the cell `(iτ, (i+1)τ]` has second moment `τ ∫ g² dν`. -/
def sec8_contmark_isometry : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (ν : Measure ℝ) [SigmaFinite ν] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (D : LevyStochCalc.Driver.LevyDriver.{u, 0, w} P d ν)
    (T : ℝ) (N : ℕ), 0 ≤ T → ∀ (i : Fin N) (g : ℝ → ℝ), MemLp g 2 ν →
      ∫ ω, LevyStochCalc.Poisson.compensatedProfile D.N g ((i : ℕ) * (T / N))
          (((i : ℕ) + 1) * (T / N)) ω ^ 2 ∂P
        = T / N * ∫ e, g e ^ 2 ∂ν

end APosteriori.PaperSpec
