/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecSolves
import APosteriori.CoupledFBSDEJ.HGridVectorLinearBase

/-!
# The linear base case for the coefficients of the model

Let the drivers of the discrete scheme carry integrands in `ℝᵈ ⊕₂ L²(ν)`. The linear monotone
generator `C_lin = (−β₁ Gᵀ y, −β₁ Gᵀ z, −β₁ Gᵀ u, β₂ G x, G x)` of the tuple space
`H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`, read at the nodes along the node states of a vector tuple, is
in coordinates

`b_a = −β₁ ∑_c G_{ca} Y_c`,   `(σ_{a·}, h_a) = −β₁ ∑_c G_{ca} (Z_{c·}, U_c)`,
`f_c = β₂ ∑ₐ G_{ca} Xₐ`,   `g_c = ∑ₐ G_{ca} X_{a,N}`,

since the integrand of the forward coordinate `a` of `(Gᵀ z, Gᵀ u)` is `∑_c G_{ca} (z_{c·}, u_c)`.
These are the coefficient values of the vector solution of the linear base case, so that solution
follows `C_lin` and solves its scheme with the given source: step (ii) of Appendix A.3, for
every `β₁, β₂ ≥ 0`, every square-integrable adapted source and every square-integrable
`ℱ₀`-measurable datum. No rank condition on `G` enters.

## Main statements

* `HVecTuple.evalB_linearGenerator`, `HVecTuple.evalS_linearGenerator`,
  `HVecTuple.evalF_linearGenerator`, `HVecTuple.evalG_linearGenerator` — the linear generator
  along the node states, in coordinates.
* `HVecTuple.exists_solves_linearGenerator` — existence for the linear base case.
-/

open MeasureTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec APosteriori APosteriori.OneStep
            Matrix

namespace APosteriori.CoupledFBSDEJ.HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  (Θ : HVecTuple D n m) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ T : ℝ)

/-- The drift of the linear generator along the node state: `b_a = −β₁ ∑_c G_{ca} Y_c`. -/
theorem evalB_linearGenerator (i : Fin N) (a : Fin n) (ω : Ω) :
    Θ.evalB (linearGenerator G β₁ β₂) T i a ω = -β₁ * ∑ c, G c a * (Θ.bwd c).Y i.castSucc ω := by
  simp only [evalB, linearGenerator, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    adjoint_GX_apply, nodeState, yAt_apply]
  ring

/-- The driver of the linear generator along the node state: `f_c = β₂ ∑ₐ G_{ca} Xₐ`. -/
theorem evalF_linearGenerator (i : Fin N) (c : Fin m) (ω : Ω) :
    Θ.evalF (linearGenerator G β₁ β₂) T i c ω = β₂ * ∑ a, G c a * (Θ.fwd a).X i.castSucc ω := by
  simp only [evalF, linearGenerator, PiLp.smul_apply, smul_eq_mul, GX_apply, nodeState,
    xAt_apply]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The terminal function of the linear generator along the terminal state:
`g_c = ∑ₐ G_{ca} X_{a,N}`. -/
theorem evalG_linearGenerator (c : Fin m) (ω : Ω) :
    Θ.evalG (linearGenerator G β₁ β₂ : Coeffs ν n m d) c ω
      = ∑ a, G c a * (Θ.fwd a).X (Fin.last N) ω := by
  simp only [evalG, linearGenerator, GX_apply, xAt_apply]

/-- The forward integrand of the linear generator along the node state:
`(σ_{a·}, h_a) = −β₁ ∑_c G_{ca} (Z_{c·}, U_c)`. -/
theorem evalS_linearGenerator (i : Fin N) (a : Fin n) (ω : Ω) :
    Θ.evalS (linearGenerator G β₁ β₂) T i a ω = -β₁ • ∑ c, G c a • (Θ.bwd c).Z i ω := by
  simp only [evalS, linearGenerator]
  rw [adjoint_GZ, adjoint_GU]
  have h : (toLp 2 (-(β₁ • GZ Gᵀ (Θ.nodeState i ω).2.2.1),
      -(β₁ • GU Gᵀ ν (Θ.nodeState i ω).2.2.2)) : WithLp 2 (_ × _))
      = (-β₁) • toLp 2 (GZ Gᵀ (Θ.nodeState i ω).2.2.1, GU Gᵀ ν (Θ.nodeState i ω).2.2.2) := by
    conv_rhs => rw [← WithLp.toLp_smul, Prod.smul_mk, neg_smul, neg_smul]
  rw [h, map_smul, PiLp.smul_apply, integrandCoordEquiv_G]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.transpose_apply, integrandCoordEquiv_nodeState]

/-- **Existence for the linear base case** (step (ii) of Appendix A.3): for `β₁, β₂ ≥ 0`, every
square-integrable adapted vector source `s` and every square-integrable `ℱ₀`-measurable datum
`ξ₀`, there is a vector tuple solving the scheme of the linear generator
`(−β₁ Gᵀ y, −β₁ Gᵀ z, −β₁ Gᵀ u, β₂ G x, G x)` with source `s` and initial value `ξ₀`, and
following it. -/
theorem exists_solves_linearGenerator {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (s : HVecPert D n m) {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, MemLp (ξ₀ a) 2 μ)
    (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a)) :
    ∃ Θ : HVecTuple D n m, Θ.Solves (linearGenerator G β₁ β₂) T s
      ∧ Θ.Follows (linearGenerator G β₁ β₂) T ∧ ∀ a, (Θ.fwd a).X 0 = ξ₀ a := by
  obtain ⟨Θ, hs, h0, hb, hS, hf, hg⟩ := HVecLinearBase.exists_tuple D G hβ₁ hβ₂ s hξ hξm
  have hF : Θ.Follows (linearGenerator G β₁ β₂) T :=
    ⟨fun i a => funext fun ω => by rw [hb, evalB_linearGenerator],
      fun i a => funext fun ω => by rw [hS, evalS_linearGenerator],
      fun i c => funext fun ω => by rw [hf, evalF_linearGenerator],
      fun c => funext fun ω => by rw [hg, evalG_linearGenerator]⟩
  exact ⟨Θ, solves_of_isPerturbedScheme hs hF, hF, h0⟩

end APosteriori.CoupledFBSDEJ.HVecTuple
