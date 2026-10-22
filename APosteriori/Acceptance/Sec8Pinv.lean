/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8Pinv
import APosteriori.MoorePenrose

/-!
# §8.1.1 of the a-posteriori paper: proofs for the pseudoinverse

## Main statements

* `APosteriori.Acceptance.sec8_benchmark_pinv` — every real matrix has exactly one
  Moore–Penrose pseudoinverse `G⁺`, and `x ↦ G⁺G x` is the orthogonal projection onto
  `(ker G)^⊥`.
-/

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori

/-- §8.1.1, the Moore–Penrose pseudoinverse and the projection `G⁺G`. -/
theorem sec8_benchmark_pinv : APosteriori.PaperSpec.sec8_benchmark_pinv := by
  intro m n G
  obtain ⟨H, hH⟩ := exists_isMoorePenrose G
  exact ⟨⟨H, hH, fun H' hH' => isMoorePenrose_unique hH' hH⟩,
    fun H h1 _ _ h4 => GX_mul_eq_kerPerpProj h1 h4⟩

end APosteriori.Acceptance
