/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Benchmark

/-!
# §8.1.1 of the a-posteriori paper: the projection `G⁺G` of the linear benchmark

Statement and equation numbers refer to the a-posteriori paper at `9d76681b`. The linear benchmark
of §8.1.1 has the drift `b = ā G⁺G 𝔼X − β₁ Gᵀ Y` with `G⁺` the Moore–Penrose pseudoinverse of the
coupling matrix `G ∈ ℝ^{m×n}`: the matrix `H = G⁺ ∈ ℝ^{n×m}` with

`G H G = G`,   `H G H = H`,   `(G H)ᵀ = G H`,   `(H G)ᵀ = H G`.

The benchmark's coefficients (`benchCoeffs`) carry `G⁺G` as `kerPerpProj G`, the orthogonal
projection of `ℝⁿ` onto `(ker G)^⊥`.

## Main definitions

* `APosteriori.PaperSpec.sec8_benchmark_pinv` — every real matrix has exactly one
  Moore–Penrose pseudoinverse `G⁺`, and `x ↦ G⁺G x` is the orthogonal projection onto
  `(ker G)^⊥`.
-/

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
open scoped Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori

/-- §8.1.1, the Moore–Penrose pseudoinverse and the projection `G⁺G` ("Here `G⁺` is the
Moore–Penrose pseudoinverse, so `G⁺G` is the orthogonal projector onto `(ker G)^⊥`"). For every
real matrix `G ∈ ℝ^{m×n}` exactly one `H ∈ ℝ^{n×m}` satisfies the four Penrose equations
`G H G = G`, `H G H = H`, `(G H)ᵀ = G H`, `(H G)ᵀ = H G`; and for every such `H` the map
`x ↦ H G x` on `ℝⁿ` is the orthogonal projection onto `(ker G)^⊥`, `kerPerpProj G`. -/
def sec8_benchmark_pinv : Prop :=
  ∀ {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ),
    (∃! H : Matrix (Fin n) (Fin m) ℝ,
      G * H * G = G ∧ H * G * H = H ∧ (G * H)ᵀ = G * H ∧ (H * G)ᵀ = H * G)
    ∧ ∀ H : Matrix (Fin n) (Fin m) ℝ,
      G * H * G = G → H * G * H = H → (G * H)ᵀ = G * H → (H * G)ᵀ = H * G →
        GX (H * G) = kerPerpProj G

end APosteriori.PaperSpec
