/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.System.Coefficients

/-!
# The unweighted dissipativity margin

Remark 2.11 of the well-posedness paper says that the interior inequality (2.7) holds with a
dissipativity margin `c` if, along the diagonal,

`𝔼[⟨δb, Gᵀ δY⟩ + ⟨δσ, Gᵀ δZ⟩_F − ⟨δf, G δX⟩ + ∫_E ⟨δh(e), Gᵀ δU(e)⟩ ν(de)]`
`  ≤ −β₁ 𝔼[|Gᵀ δY|² + |Gᵀ δZ|²_F + ‖Gᵀ δU‖²_{L²(ν)}] − β₂ 𝔼|G δX|² − c 𝔼 Q`,

with, when `m = n`, `Q` the unweighted quantity `|δY|² + |δZ|²_F + ‖δU‖²_{L²(ν)} + |δX|²` in
(2.13). The expectations are Bochner integrals; the quadratic quantities in them are integrable
along two square-integrable tuples.

## Main definitions

* `DiagonalMonotoneMargin` — (2.13), the margin in the unweighted form, along the diagonal.

## Main statements

* `integrable_norm_sq_comp_sub`, `integrable_norm_sq_comp_sub_X`, `integrable_norm_sq_comp_sub_Y`,
  `integrable_norm_sq_comp_sub_Z`, `integrable_norm_sq_comp_sub_U`, `integrable_channelSq_sub` —
  integrability along two square-integrable tuples.
-/

open MeasureTheory Filter Dissertation.Law
open scoped ENNReal

namespace Dissertation.WellPosedness.System

/-! ### Integrability along two square-integrable tuples -/

section Integrable

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Θ Θ' : Ω → TupleH ν n m d}

/-- For a continuous linear map `A` on the tuple space and two square-integrable tuples,
`ω ↦ ‖A (Θ ω − Θ' ω)‖²` is integrable. -/
theorem integrable_norm_sq_comp_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : TupleH ν n m d →L[ℝ] F) (hΘ : MemLp Θ 2 P) (hΘ' : MemLp Θ' 2 P) :
    Integrable (fun ω => ‖A (Θ ω - Θ' ω)‖ ^ 2) P := by
  have h := (A.comp_memLp' (hΘ.sub hΘ')).integrable_norm_pow two_ne_zero
  simpa only [Function.comp_apply, Pi.sub_apply] using h

/-- For a continuous linear map `B` on the forward channel and two square-integrable tuples,
`ω ↦ ‖B δX‖²` is integrable. -/
theorem integrable_norm_sq_comp_sub_X {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (hΘ : MemLp Θ 2 P) (hΘ' : MemLp Θ' 2 P) :
    Integrable (fun ω => ‖B ((Θ ω).1 - (Θ' ω).1)‖ ^ 2) P :=
  integrable_norm_sq_comp_sub (B.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m × Fin d)
      × Lp (EuclideanSpace ℝ (Fin m)) 2 ν))) hΘ hΘ'

/-- For a continuous linear map `B` on the backward channel and two square-integrable tuples,
`ω ↦ ‖B δY‖²` is integrable. -/
theorem integrable_norm_sq_comp_sub_Y {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] F) (hΘ : MemLp Θ 2 P) (hΘ' : MemLp Θ' 2 P) :
    Integrable (fun ω => ‖B ((Θ ω).2.1 - (Θ' ω).2.1)‖ ^ 2) P :=
  integrable_norm_sq_comp_sub (B.comp ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m × Fin d)
        × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)))) hΘ hΘ'

/-- For a continuous linear map `B` on the Brownian channel and two square-integrable tuples,
`ω ↦ ‖B δZ‖²` is integrable. -/
theorem integrable_norm_sq_comp_sub_Z {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : EuclideanSpace ℝ (Fin m × Fin d) →L[ℝ] F) (hΘ : MemLp Θ 2 P) (hΘ' : MemLp Θ' 2 P) :
    Integrable (fun ω => ‖B ((Θ ω).2.2.1 - (Θ' ω).2.2.1)‖ ^ 2) P :=
  integrable_norm_sq_comp_sub (B.comp ((ContinuousLinearMap.fst ℝ
    (EuclideanSpace ℝ (Fin m × Fin d)) (Lp (EuclideanSpace ℝ (Fin m)) 2 ν)).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m × Fin d)
          × Lp (EuclideanSpace ℝ (Fin m)) 2 ν))))) hΘ hΘ'

/-- For a continuous linear map `B` on the jump channel and two square-integrable tuples,
`ω ↦ ‖B δU‖²` is integrable. -/
theorem integrable_norm_sq_comp_sub_U {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Lp (EuclideanSpace ℝ (Fin m)) 2 ν →L[ℝ] F) (hΘ : MemLp Θ 2 P) (hΘ' : MemLp Θ' 2 P) :
    Integrable (fun ω => ‖B ((Θ ω).2.2.2 - (Θ' ω).2.2.2)‖ ^ 2) P :=
  integrable_norm_sq_comp_sub (B.comp ((ContinuousLinearMap.snd ℝ
    (EuclideanSpace ℝ (Fin m × Fin d)) (Lp (EuclideanSpace ℝ (Fin m)) 2 ν)).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m × Fin d)
          × Lp (EuclideanSpace ℝ (Fin m)) 2 ν))))) hΘ hΘ'

/-- For two square-integrable tuples, `ω ↦ |δX|² + |δY|² + |δZ|²_F + ‖δU‖²_{L²(ν)}` is
integrable. -/
theorem integrable_channelSq_sub (hΘ : MemLp Θ 2 P) (hΘ' : MemLp Θ' 2 P) :
    Integrable (fun ω => channelSq (Θ ω - Θ' ω)) P := by
  refine ((((integrable_norm_sq_comp_sub_X (ContinuousLinearMap.id ℝ _) hΘ hΘ').add
    (integrable_norm_sq_comp_sub_Y (ContinuousLinearMap.id ℝ _) hΘ hΘ')).add
    (integrable_norm_sq_comp_sub_Z (ContinuousLinearMap.id ℝ _) hΘ hΘ')).add
    (integrable_norm_sq_comp_sub_U (ContinuousLinearMap.id ℝ _) hΘ hΘ')).congr
    (ae_of_all _ fun ω => ?_)
  simp only [channelSq, Prod.fst_sub, Prod.snd_sub, ContinuousLinearMap.id_apply, Pi.add_apply]

end Integrable

/-! ### The predicates -/

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **(2.13), the margin `c` in the unweighted form, along the diagonal**: for almost every
`t ∈ [0, T]` and any two strongly `ℱ_t`-measurable square-integrable tuples `Θ, Θ'` with laws
`μ, μ'`,
`𝔼[⟨δb, Gᵀ δY⟩ + ⟨δσ, Gᵀ δZ⟩_F − ⟨δf, G δX⟩ + ∫_E ⟨δh(e), Gᵀ δU(e)⟩ ν(de)]
  ≤ −β₁ 𝔼[|Gᵀ δY|² + |Gᵀ δZ|²_F + ‖Gᵀ δU‖²_{L²(ν)}] − β₂ 𝔼|G δX|²
    − c 𝔼[|δY|² + |δZ|²_F + ‖δU‖²_{L²(ν)} + |δX|²]`. -/
def DiagonalMonotoneMargin (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ c : ℝ)
    (C : Coeffs ν n m d) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ Θ Θ' : Ω → TupleH ν n m d,
    StronglyMeasurable[ℱ t] Θ → StronglyMeasurable[ℱ t] Θ' → MemLp Θ 2 P → MemLp Θ' 2 P →
    ∫ ω, interiorPairing (GX G) (GZ G) (GU G ν)
        (diagDiff C t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) ∂P
      ≤ ∫ ω, dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
          (diagDiff C t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) ∂P
        - c * ∫ ω, channelSq (Θ ω - Θ' ω) ∂P

end Dissertation.WellPosedness.System
