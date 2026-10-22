/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Benchmark

/-!
# The Moore–Penrose pseudoinverse and the projection `G⁺G`

For a real matrix `G ∈ ℝ^{m×n}`, a matrix `H ∈ ℝ^{n×m}` is a Moore–Penrose pseudoinverse of `G`
when it satisfies the four Penrose equations

`G H G = G`,   `H G H = H`,   `(G H)ᵀ = G H`,   `(H G)ᵀ = H G`.

Such an `H` exists: with `K = ker G`, the restriction of `G` to `Kᗮ` is injective, and a left
inverse `l` of it composed with the orthogonal projection onto the range of `G` gives
`H = l ∘ proj_{ran G}`, for which `H G` is the orthogonal projection onto `Kᗮ` and `G H` the
orthogonal projection onto `ran G`. It is unique. For every `H` with `G H G = G` and
`(H G)ᵀ = H G`, the map `x ↦ H G x` is the orthogonal projection of `ℝⁿ` onto `(ker G)^⊥`, which
is `kerPerpProj G`.

## Main definitions

* `IsMoorePenrose` — the four Penrose equations.

## Main statements

* `GX_mul`, `GX_injective`, `exists_GX_eq`, `GX_transpose` — the map `A ↦ (x ↦ A x)` from
  matrices to operators between Euclidean spaces is multiplicative, injective, onto, and takes
  the transpose to the adjoint.
* `GX_mul_eq_kerPerpProj` — `x ↦ H G x` is `kerPerpProj G` when `G H G = G`, `(H G)ᵀ = H G`.
* `exists_isMoorePenrose` — every real matrix has a pseudoinverse.
* `isMoorePenrose_unique` — the pseudoinverse is unique.
-/

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
open scoped Matrix

namespace APosteriori
open MVFBSDEJ APosteriori

variable {m n k : ℕ}

/-- `H` satisfies the four Penrose equations for `G`: `G H G = G`, `H G H = H`, `(G H)ᵀ = G H`
and `(H G)ᵀ = H G`. -/
def IsMoorePenrose (G : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  G * H * G = G ∧ H * G * H = H ∧ (G * H)ᵀ = G * H ∧ (H * G)ᵀ = H * G

/-- The operator of a product of matrices is the composition of their operators. -/
theorem GX_mul (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    GX (A * B) = (GX A).comp (GX B) := by
  ext1 x
  simp only [GX, LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_comp,
    Function.comp_apply, Matrix.toLpLin_mul_same]
  rfl

/-- A matrix is determined by its operator. -/
theorem GX_injective : Function.Injective (GX : Matrix (Fin m) (Fin n) ℝ → _) := by
  intro A B h
  have h' : Matrix.toEuclideanLin A = Matrix.toEuclideanLin B := by
    ext1 x
    exact congrArg (fun f => f x) h
  exact Matrix.toEuclideanLin.injective h'

/-- Every operator `ℝⁿ → ℝᵐ` is the operator of a matrix. -/
theorem exists_GX_eq (f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ, GX A = f := by
  refine ⟨Matrix.toEuclideanLin.symm f.toLinearMap, ?_⟩
  ext1 x
  simp [GX]

/-- The operator of the transpose is the adjoint. -/
theorem GX_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    GX Aᵀ = ContinuousLinearMap.adjoint (GX A) :=
  (adjoint_GX A).symm

/-- **`H G` is the orthogonal projection onto `(ker G)^⊥`** when `G H G = G` and
`(H G)ᵀ = H G`. -/
theorem GX_mul_eq_kerPerpProj {G : Matrix (Fin m) (Fin n) ℝ} {H : Matrix (Fin n) (Fin m) ℝ}
    (h1 : G * H * G = G) (h4 : (H * G)ᵀ = H * G) : GX (H * G) = kerPerpProj G := by
  ext1 x
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · rw [Submodule.mem_orthogonal]
    intro u hu
    have hu' : GX G u = 0 := hu
    rw [← ContinuousLinearMap.adjoint_inner_left, ← GX_transpose, h4, GX_mul,
      ContinuousLinearMap.comp_apply, hu', map_zero, inner_zero_left]
  · have hk : x - GX (H * G) x ∈ LinearMap.ker (GX G).toLinearMap := by
      change GX G (x - GX (H * G) x) = 0
      rw [map_sub, ← ContinuousLinearMap.comp_apply, ← GX_mul, ← Matrix.mul_assoc, h1, sub_self]
    exact Submodule.inner_right_of_mem_orthogonal hk hw

/-- **Every real matrix has a Moore–Penrose pseudoinverse.** -/
theorem exists_isMoorePenrose (G : Matrix (Fin m) (Fin n) ℝ) :
    ∃ H : Matrix (Fin n) (Fin m) ℝ, IsMoorePenrose G H := by
  set g := GX G with hg
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker g.toLinearMap with hK
  set R : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.range g.toLinearMap with hR
  set g' : Kᗮ →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := g.toLinearMap ∘ₗ Kᗮ.subtype with hg'
  have hker : LinearMap.ker g' = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : (x : EuclideanSpace ℝ (Fin n)) ∈ K := hx
    have h2 := Submodule.inner_right_of_mem_orthogonal h1 x.2
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h2
    exact Subtype.ext h2
  obtain ⟨l, hl⟩ := g'.exists_leftInverse_of_injective hker
  have hl' : ∀ x : Kᗮ, l (g' x) = x := fun x => by
    have := congrArg (fun f => f x) hl
    simpa using this
  have hpK : ∀ x, kerPerpProj G x ∈ Kᗮ := fun x => Kᗮ.starProjection_apply_mem x
  have hgp : ∀ x, g' ⟨kerPerpProj G x, hpK x⟩ = g x := fun x => GX_kerPerpProj G x
  let h : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Kᗮ.subtype ∘ₗ l ∘ₗ R.starProjection.toLinearMap
  have hh : ∀ y, h y = (l (R.starProjection y) : EuclideanSpace ℝ (Fin n)) := fun y => rfl
  have hhg : ∀ x, h (g x) = kerPerpProj G x := by
    intro x
    have hR1 : R.starProjection (g x) = g x :=
      Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ x)
    rw [hh, hR1, ← hgp x, hl']
  have hgh : ∀ y, g (h y) = R.starProjection y := by
    intro y
    obtain ⟨z, hz⟩ : R.starProjection y ∈ R := R.starProjection_apply_mem y
    have hz' : g z = R.starProjection y := hz
    rw [hh, ← hz', ← hgp z, hl']
    rfl
  have hhK : ∀ y, kerPerpProj G (h y) = h y := fun y =>
    Submodule.starProjection_eq_self_iff.mpr (l (R.starProjection y)).2
  obtain ⟨H, hH⟩ := exists_GX_eq (LinearMap.toContinuousLinearMap h)
  have hHapp : ∀ y, GX H y = h y := fun y => by rw [hH]; rfl
  have hHG : GX (H * G) = kerPerpProj G := by
    ext1 x
    rw [GX_mul, ContinuousLinearMap.comp_apply, hHapp, ← hg, hhg]
  have hGH : GX (G * H) = R.starProjection := by
    ext1 y
    rw [GX_mul, ContinuousLinearMap.comp_apply, hHapp, ← hg, hgh]
  refine ⟨H, GX_injective ?_, GX_injective ?_, GX_injective ?_, GX_injective ?_⟩
  · ext1 x
    rw [GX_mul, GX_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hHapp,
      ← hg, hhg]
    exact GX_kerPerpProj G x
  · ext1 y
    rw [GX_mul, GX_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hHapp,
      hHapp, ← hg, hhg, hhK]
  · rw [GX_transpose, hGH]
    exact (isSelfAdjoint_starProjection R).adjoint_eq
  · rw [GX_transpose, hHG]
    exact (isSelfAdjoint_starProjection Kᗮ).adjoint_eq

/-- **The Moore–Penrose pseudoinverse is unique.** -/
theorem isMoorePenrose_unique {G : Matrix (Fin m) (Fin n) ℝ} {H₁ H₂ : Matrix (Fin n) (Fin m) ℝ}
    (h₁ : IsMoorePenrose G H₁) (h₂ : IsMoorePenrose G H₂) : H₁ = H₂ := by
  obtain ⟨a1, b1, c1, d1⟩ := h₁
  obtain ⟨a2, b2, c2, d2⟩ := h₂
  have hGH : G * H₁ = G * H₂ := by
    calc G * H₁ = (G * H₂ * G) * H₁ := by rw [a2]
      _ = (G * H₂)ᵀ * (G * H₁)ᵀ := by rw [c1, c2, Matrix.mul_assoc (G * H₂)]
      _ = H₂ᵀ * (G * H₁ * G)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = G * H₂ := by rw [a1, ← Matrix.transpose_mul, c2]
  have hHG : H₁ * G = H₂ * G := by
    calc H₁ * G = H₁ * (G * H₂ * G) := by rw [a2]
      _ = (H₁ * G)ᵀ * (H₂ * G)ᵀ := by
          rw [d1, d2]
          simp only [Matrix.mul_assoc]
      _ = (G * H₁ * G)ᵀ * H₂ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = H₂ * G := by rw [a1, ← Matrix.transpose_mul, d2]
  calc H₁ = H₁ * G * H₁ := b1.symm
    _ = H₁ * (G * H₂) := by rw [Matrix.mul_assoc, hGH]
    _ = H₂ * G * H₂ := by rw [← Matrix.mul_assoc, hHG]
    _ = H₂ := b2

end APosteriori
