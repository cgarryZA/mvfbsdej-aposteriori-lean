/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.Existence.AffineExample
import Dissertation.Law.Assumptions
import Dissertation.WellPosedness.System.HilbertLipschitz
import Dissertation.WellPosedness.System.DiagonalLipschitzH

/-!
# Means and barycentres of laws of finite second moment

Write `θ = (x, y, z, u)` for a point of the tuple space `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`. The
mean of a law `μ` of finite second moment on `H` is the Bochner integral `∫_H θ μ(dθ) ∈ H`, and
the barycentre of a law `ρ` of finite second moment on `ℝⁿ` is `𝔟(ρ) = ∫ x ρ(dx)`. These are the
law statistics of the mean-field coefficients of Example 5.1(ii) of the well-posedness paper.

Along a square-integrable random element `Θ` the mean of its law is the expectation,
`∫ θ Law(Θ)(dθ) = 𝔼 Θ`. The identity map is `1`-Lipschitz, so by (2.10) the mean is `1`-Lipschitz
for the 2-Wasserstein distance of the Hilbert norm, `|∫θ dμ − ∫θ dμ'|_H ≤ W₂(μ, μ')`, and the
barycentre is `1`-Lipschitz for `W₂` on `P₂(ℝⁿ)`.

## Main definitions

* `toL2CLM` — the identification of the tuple space with its Hilbert-norm realisation, as a
  continuous linear map.
* `tupleMean` — the mean `∫_H θ μ(dθ)` of a law of finite second moment on `H`.
* `barycentre` — the barycentre `𝔟(ρ) = ∫ x ρ(dx)` of a law of finite second moment on `ℝⁿ`.

## Main statements

* `integral_id_lawP2`, `tupleMean_lawP2`, `barycentre_lawP2` — along a square-integrable random
  element the mean of its law is its expectation.
* `norm_toL2_tupleMean_sub_le`, `norm_barycentre_sub_le` — the Lipschitz bounds of the mean and
  the barycentre for `W₂`.
* `lipschitzWith_tupleMean` — the mean is `1`-Lipschitz on `P₂(H)` with the Hilbert-norm `W₂`.
-/

open MeasureTheory Filter Dissertation.Law
open scoped NNReal ENNReal

namespace Dissertation.WellPosedness.System

/-! ### The Hilbert norm of the tuple space -/

section ToL2

variable {HX HY HZY HUY : Type*} [NormedAddCommGroup HX] [InnerProductSpace ℝ HX]
  [NormedAddCommGroup HY] [InnerProductSpace ℝ HY] [NormedAddCommGroup HZY]
  [InnerProductSpace ℝ HZY] [NormedAddCommGroup HUY] [InnerProductSpace ℝ HUY]

/-- The identification `toL2` of the tuple space, with the maximum of its channel norms, with the
tuple space with the Hilbert norm, as a continuous linear map. -/
noncomputable def toL2CLM : Tuple HX HY HZY HUY →L[ℝ] TupleL2 HX HY HZY HUY :=
  LinearMap.mkContinuous
    { toFun := toL2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    2 norm_toL2_le

/-- `toL2CLM` is `toL2`. -/
@[simp]
theorem toL2CLM_apply (θ : Tuple HX HY HZY HUY) : toL2CLM θ = toL2 θ :=
  rfl

variable [CompleteSpace HX] [CompleteSpace HY] [CompleteSpace HZY] [CompleteSpace HUY]

/-- `toL2` commutes with the Bochner integral of an integrable random tuple. -/
theorem integral_toL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → Tuple HX HY HZY HUY} (hV : Integrable V P) :
    ∫ ω, toL2 (V ω) ∂P = toL2 (∫ ω, V ω ∂P) :=
  toL2CLM.integral_comp_comm hV

end ToL2

/-! ### Means of laws of finite second moment -/

section Mean

/-- A law of finite second moment on a second-countable Borel normed space integrates the
identity. -/
theorem _root_.Dissertation.Law.P2.integrable_id {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] (μ : P2 F) :
    Integrable (fun x : F => x) μ.law :=
  integrable_of_norm_sub_le (φ := fun x : F => x) stronglyMeasurable_id (K := 1)
    (fun _ _ => (one_mul _).ge) μ.secondMoment_ne_top

/-- **The mean of the law of a random element is its expectation**: for `Θ` square integrable,
`∫ x Law(Θ)(dx) = 𝔼 Θ`. -/
theorem integral_id_lawP2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Ω → F}
    (hΘ : MemLp Θ 2 P) : ∫ x, x ∂(lawP2 P Θ).law = ∫ ω, Θ ω ∂P := by
  rw [lawP2_law hΘ]
  exact integral_map hΘ.aestronglyMeasurable.aemeasurable aestronglyMeasurable_id

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-- The mean `∫_H θ μ(dθ)` of a law of finite second moment on the tuple space
`H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`. -/
noncomputable def tupleMean (μ : P2 (TupleH ν n m d)) : TupleH ν n m d :=
  ∫ θ, θ ∂μ.law

/-- The barycentre `𝔟(ρ) = ∫ x ρ(dx)` of a law of finite second moment on `ℝⁿ`. -/
noncomputable def barycentre (ρ : P2 (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
  ∫ x, x ∂ρ.law

/-- The barycentre of the law of a square-integrable random vector is its expectation. -/
theorem barycentre_lawP2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemLp ξ 2 P) :
    barycentre (lawP2 P ξ) = ∫ ω, ξ ω ∂P :=
  integral_id_lawP2 hξ

/-- The barycentre is `1`-Lipschitz for `W₂` on `P₂(ℝⁿ)`: `|𝔟(ρ) − 𝔟(ρ')| ≤ W₂(ρ, ρ')`. -/
theorem norm_barycentre_sub_le (ρ ρ' : P2 (EuclideanSpace ℝ (Fin n))) :
    ‖barycentre ρ - barycentre ρ'‖ ≤ w2P ρ ρ' := by
  simpa only [one_mul, barycentre, w2P] using norm_integral_sub_le_w2_of_nonneg
    (φ := fun x : EuclideanSpace ℝ (Fin n) => x) stronglyMeasurable_id zero_le_one
    (fun _ _ => (one_mul _).ge) ρ.integrable_id ρ'.integrable_id (w2sq_ne_top ρ ρ')

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- The mean of the law of a square-integrable random tuple is its expectation. -/
theorem tupleMean_lawP2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Ω → TupleH ν n m d} (hΘ : MemLp Θ 2 P) :
    tupleMean (lawP2 P Θ) = ∫ ω, Θ ω ∂P :=
  integral_id_lawP2 hΘ

/-- The mean of the Dirac mass at a tuple is that tuple. -/
theorem tupleMean_dirac (a : TupleH ν n m d) : tupleMean (P2.dirac a) = a := by
  simp [tupleMean, P2.dirac]

/-- **The mean is `1`-Lipschitz for the Hilbert-norm `W₂`**, (2.10) for the identity map:
`|∫_H θ dμ − ∫_H θ dμ'|_H ≤ W₂(μ, μ')`. -/
theorem norm_toL2_tupleMean_sub_le (μ μ' : P2 (TupleH ν n m d)) :
    ‖toL2 (tupleMean μ - tupleMean μ')‖ ≤ w2H μ μ' := by
  have h := norm_integral_sub_le_w2H (φ := fun θ : TupleH ν n m d => toL2 θ) zero_le_one
    (fun θ θ' => (one_mul _).ge) μ μ'
  rw [one_mul, integral_toL2 μ.integrable_id, integral_toL2 μ'.integrable_id, ← toL2_sub] at h
  exact h

/-- The mean is `1`-Lipschitz from `P₂(H)` with the Hilbert-norm `W₂` to the tuple space. -/
theorem lipschitzWith_tupleMean :
    LipschitzWith 1 fun μ : TupleP2WH ν n m d => tupleMean μ.toP2 :=
  LipschitzWith.of_dist_le_mul fun μ μ' => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    exact (norm_le_norm_toL2 _).trans (norm_toL2_tupleMean_sub_le μ.toP2 μ'.toP2)

end Mean

end Dissertation.WellPosedness.System
