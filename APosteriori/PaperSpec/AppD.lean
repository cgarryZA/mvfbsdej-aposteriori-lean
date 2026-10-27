/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Appendix D of the a-posteriori paper: the dissipation certificates of the benchmarks

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`.

## Main definitions

* `APosteriori.PaperSpec.fulllawDissipation` — the `4 × 4` dissipation matrix of Remark D.2.
* `APosteriori.PaperSpec.rem_fulllaw_dissipation_schur` — Remark D.2, the Schur reduction of
  its positivity to the `2 × 2` Schur complement and Sylvester's criterion for it.
* `APosteriori.PaperSpec.rem_fulllaw_dissipation_min_corr` — Remark D.2, its smallest
  eigenvalue at the parameters of §6.1.2 and its lower bound `0.84`.
* `APosteriori.PaperSpec.rem_fulllaw_dissipation_spectrum` — Remark D.2, its spectrum at the
  parameters of §6.1.2, with multiplicities.
-/

namespace APosteriori.PaperSpec
open APosteriori APosteriori.PaperSpec

/-- The `4 × 4` dissipation matrix of Remark D.2 for the full-tuple benchmark, rows and columns
ordered by the channel means `(δX, δY, δZ, δU)`. -/
noncomputable def fulllawDissipation (β₁ β₂ νE cG lX lY lZ lU : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![β₂, -lX * Real.sqrt cG / 2, 0, 0;
    -lX * Real.sqrt cG / 2, β₁ - lY, -lZ / 2, -lU * νE / 2;
    0, -lZ / 2, β₁, 0;
    0, -lU * νE / 2, 0, β₁ * νE]

/-- Remark D.2, the Schur reduction ("For `β₁, ν(E) > 0` the diagonal `(Z, U)` block is positive
definite, and eliminating it shows that `M` is positive definite if and only if the Schur complement
`S` is, that is, `β₂ > 0`, `β₂ [β₁ − λ_Y − (λ_Z² + λ_U² ν(E)) / (4 β₁)] > λ_X² c_G / 4`"). For
`β₁ > 0`, `ν(E) > 0` and `c_G ≥ 0`, with
`S = [[β₂, −λ_X √c_G / 2], [−λ_X √c_G / 2, β₁ − λ_Y − (λ_Z² + λ_U² ν(E)) / (4 β₁)]]`: the diagonal
`(Z, U)` block `[[β₁, 0], [0, β₁ ν(E)]]` of the `4 × 4` dissipation matrix `M` is positive definite,
`M` is positive definite exactly when `S` is, and `S` is positive definite exactly when `β₂ > 0` and
`β₂ [β₁ − λ_Y − (λ_Z² + λ_U² ν(E)) / (4 β₁)] > λ_X² c_G / 4`. -/
def rem_fulllaw_dissipation_schur : Prop :=
  ∀ β₁ β₂ νE cG lX lY lZ lU : ℝ, 0 < β₁ → 0 < νE → 0 ≤ cG →
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      !![β₂, -lX * Real.sqrt cG / 2;
        -lX * Real.sqrt cG / 2, β₁ - lY - (lZ ^ 2 + lU ^ 2 * νE) / (4 * β₁)]
    (!![β₁, 0; 0, β₁ * νE] : Matrix (Fin 2) (Fin 2) ℝ).PosDef
    ∧ ((fulllawDissipation β₁ β₂ νE cG lX lY lZ lU).PosDef ↔ S.PosDef)
    ∧ (S.PosDef ↔
      (0 < β₂ ∧ lX ^ 2 * cG / 4 < β₂ * (β₁ - lY - (lZ ^ 2 + lU ^ 2 * νE) / (4 * β₁))))

/-- Remark D.2 at the parameters of §6.1.2, `β₁ = β₂ = ν(E) = c_G = 1` and
`(λ_X, λ_Y, λ_Z, λ_U) = (0.15, 0.10, 0.08, 0.06)`: the smallest eigenvalue of the `4 × 4`
dissipation matrix is `(38 − √17) / 40`, and `0.84` is a strict lower bound for it. -/
def rem_fulllaw_dissipation_min_corr : Prop :=
  IsLeast (spectrum ℝ (fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06))
      ((38 - Real.sqrt 17) / 40)
    ∧ (0.84 : ℝ) < (38 - Real.sqrt 17) / 40

/-- Remark D.2 at the parameters of §6.1.2, the spectrum: the characteristic polynomial of the
`4 × 4` dissipation matrix is `(X − 1)² (X − λ₋) (X − λ₊)` with `λ± = (38 ± √17) / 40`, so its
eigenvalues with multiplicity are `1, 1, λ₋, λ₊`; `λ₋ = 0.8469223594` to ten decimals, and `0.84`
is its lower bound to two decimals. -/
def rem_fulllaw_dissipation_spectrum : Prop :=
  (fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06).charpoly
      = (Polynomial.X - Polynomial.C 1) ^ 2
        * (Polynomial.X - Polynomial.C ((38 - Real.sqrt 17) / 40))
        * (Polynomial.X - Polynomial.C ((38 + Real.sqrt 17) / 40))
    ∧ |(38 - Real.sqrt 17) / 40 - 0.8469223594| < 5e-11
    ∧ (0.84 : ℝ) ≤ (38 - Real.sqrt 17) / 40 ∧ (38 - Real.sqrt 17) / 40 < 0.85

end APosteriori.PaperSpec
