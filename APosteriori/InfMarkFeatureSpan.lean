/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.InfMarkFeatures

/-!
# The feature span of the infinite-activity benchmark

For the Lévy measure `ν_∞(de) = Λ e⁻² de` on `(0, 1]` of §6.1.5 of the a-posteriori paper,
`Λ > 0`, the weighted features `qⱼ ∈ L²(ν_∞)` are orthogonal with `‖qⱼ‖² = Λ`, so the coordinates
of `u` in the feature span `V_J = span{q₀, …, q_{J−1}}` are `Λ⁻¹ ⟪qⱼ, u⟫` and
`‖u‖² = Λ ∑ⱼ (Λ⁻¹ ⟪qⱼ, u⟫)²`. On the integrands `ℝ ⊕₂ V_J` the Brownian coordinate and these
coordinates have the Gram matrix `diag(1, Λ, …, Λ)`.

## Main definitions

* `APosteriori.featureLp` — the feature `qⱼ` as an element of `L²(ν_∞)`.
* `APosteriori.featureSpan` — the feature span `V_J`.
* `APosteriori.completedCoord` — the coordinates of `ℝ ⊕₂ V_J`.
* `APosteriori.completedGram` — their Gram matrix `diag(1, Λ, …, Λ)`.

## Main statements

* `APosteriori.inner_featureLp` — `⟪qⱼ, qₖ⟫ = Λ δⱼₖ`.
* `APosteriori.norm_sq_eq_of_mem_featureSpan` — Parseval in `V_J`.
* `APosteriori.norm_sq_eq_completedCoord` — `‖h‖² = ∑ₖₗ cₖ(h) cₗ(h) Mₖₗ` on `ℝ ⊕₂ V_J`.
-/

open MeasureTheory

namespace APosteriori
open MVFBSDEJ APosteriori

section FeatureSpan

variable {Λ : ℝ}

variable (Λ) in
/-- The weighted feature `qⱼ` as an element of `L²(ν_∞)`. -/
noncomputable def featureLp (j : ℕ) : Lp ℝ 2 (nuInf Λ) :=
  MemLp.toLp (weightedFeature j) (memLp_weightedFeature Λ j)

variable (Λ) in
/-- The feature span `V_J = span{q₀, …, q_{J−1}} ⊆ L²(ν_∞)`. -/
noncomputable def featureSpan (J : ℕ) : Submodule ℝ (Lp ℝ 2 (nuInf Λ)) :=
  Submodule.span ℝ (Set.range fun j : Fin J => featureLp Λ j)

/-- `⟪qⱼ, qₖ⟫_{L²(ν_∞)} = Λ δⱼₖ`. -/
theorem inner_featureLp (hΛ : 0 ≤ Λ) (j k : ℕ) :
    inner ℝ (featureLp Λ j) (featureLp Λ k) = if j = k then Λ else 0 := by
  rw [featureLp, featureLp, OneStep.inner_toLp_toLp, integral_weightedFeature_mul hΛ]

/-- `⟪qⱼ, ∑ₖ aₖ qₖ⟫ = aⱼ Λ`. -/
theorem inner_featureLp_sum (hΛ : 0 ≤ Λ) {J : ℕ} (a : Fin J → ℝ) (j : Fin J) :
    inner ℝ (featureLp Λ j) (∑ k, a k • featureLp Λ k) = a j * Λ := by
  rw [inner_sum]
  simp_rw [inner_smul_right, inner_featureLp hΛ, Fin.val_inj, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **Parseval in the feature span**: `‖u‖² = Λ ∑ⱼ (Λ⁻¹ ⟪qⱼ, u⟫)²` for `u ∈ V_J`. -/
theorem norm_sq_eq_of_mem_featureSpan (hΛ : 0 < Λ) {J : ℕ} {u : Lp ℝ 2 (nuInf Λ)}
    (hu : u ∈ featureSpan Λ J) :
    ‖u‖ ^ 2 = ∑ j : Fin J, Λ⁻¹ * inner ℝ (featureLp Λ j) u * (Λ⁻¹ * inner ℝ (featureLp Λ j) u)
      * Λ := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, inner_featureLp_sum hΛ.le]
  field_simp

variable (Λ) in
/-- The coordinates of `ℝ ⊕₂ V_J`: the Brownian coordinate `z` of `(z, u)` and the coordinates
`Λ⁻¹ ⟪qⱼ, u⟫` of `u` in the orthogonal basis `q₀, …, q_{J−1}` of `V_J`. -/
noncomputable def completedCoord (J : ℕ) :
    Option (Fin J) → WithLp 2 (EuclideanSpace ℝ (Fin 1) × featureSpan Λ J) →L[ℝ] ℝ
  | none => (EuclideanSpace.proj (0 : Fin 1)).comp (WithLp.fstL 2 ℝ _ _)
  | some j => Λ⁻¹ • (innerSL ℝ (featureLp Λ j)).comp
      ((featureSpan Λ J).subtypeL.comp (WithLp.sndL 2 ℝ _ _))

variable (Λ) in
/-- The Gram matrix `diag(1, Λ, …, Λ)` of the coordinates of `ℝ ⊕₂ V_J`. -/
noncomputable def completedGram (J : ℕ) (k l : Option (Fin J)) : ℝ :=
  if k = l then Option.elim k 1 fun _ => Λ else 0

theorem completedCoord_none {J : ℕ}
    (h : WithLp 2 (EuclideanSpace ℝ (Fin 1) × featureSpan Λ J)) :
    completedCoord Λ J none h = h.fst 0 := rfl

theorem completedCoord_some {J : ℕ} (j : Fin J)
    (h : WithLp 2 (EuclideanSpace ℝ (Fin 1) × featureSpan Λ J)) :
    completedCoord Λ J (some j) h = Λ⁻¹ * inner ℝ (featureLp Λ j) (h.snd : Lp ℝ 2 (nuInf Λ)) :=
  rfl

/-- `‖(z, u)‖² = z² + Λ ∑ⱼ (Λ⁻¹ ⟪qⱼ, u⟫)²` on `ℝ ⊕₂ V_J`. -/
theorem norm_sq_eq_completedCoord (hΛ : 0 < Λ) {J : ℕ}
    (h : WithLp 2 (EuclideanSpace ℝ (Fin 1) × featureSpan Λ J)) :
    ‖h‖ ^ 2 = ∑ k, ∑ l,
      completedCoord Λ J k h * completedCoord Λ J l h * completedGram Λ J k l := by
  simp only [completedGram, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fintype.sum_option, WithLp.prod_norm_sq_eq_of_L2, completedCoord_none, Option.elim,
    mul_one, ← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    show ‖h.snd‖ = ‖(h.snd : Lp ℝ 2 (nuInf Λ))‖ from rfl,
    norm_sq_eq_of_mem_featureSpan hΛ h.snd.2]
  simp only [completedCoord_some, Option.elim]

end FeatureSpan

end APosteriori
