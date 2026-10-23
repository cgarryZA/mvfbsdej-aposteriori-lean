/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.IntegrandEffectivitySpan
import APosteriori.BenchmarkCentred

/-!
# The scalar linear benchmark on the full jump space

On drivers with the integrands `ℝ ⊕₂ L²(ν)` of a Lévy driver, the scalar linear benchmark written
out on a span (`HVecTuple.FollowsScalarBench`, `HVecCand.scalarBenchEpi`) is the linear benchmark
`benchCoeffs` of §6.1.1 at `m = n = d = 1`, `G = 1`: let the floors `(σ₀', h₀')` of the benchmark
read as the integrand `(σ₀, h₀) ∈ ℝ ⊕₂ L²(ν)` of the coordinate. Then a tuple follows the benchmark
coefficients exactly when its coefficient values are `b = ā 𝔼X − β₁ Y`,
`s = (σ₀ − β₁ Z, h₀ − β₁ U)`, `f = β₂ X + c̄ 𝔼X` and `g = X + Ḡ 𝔼X`, and the estimator of
Definition 3.7 of a candidate for the benchmark coefficients is `HVecCand.scalarBenchEpi`.

## Main statements

* `HVecTuple.follows_benchCoeffs_one_iff` — following the benchmark coefficients is
  `FollowsScalarBench`.
* `HVecCand.Epi_benchCoeffs_one` — the estimator of Definition 3.7 for the benchmark is
  `scalarBenchEpi`.
-/

open MeasureTheory Filter WithLp APosteriori.OneStep MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 ν))}
  {abar cbar Gbar β₁ β₂ T : ℝ} {σ₀' : EuclideanSpace ℝ (Fin 1 × Fin 1)}
  {h₀' : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν} {σ₀ : EuclideanSpace ℝ (Fin 1)} {h₀ : Lp ℝ 2 ν}

namespace HVecTuple
open MVFBSDEJ APosteriori

variable (Θ : HVecTuple D 1 1)

/-- The drift of the scalar benchmark along the node state: `bᵢ = ā 𝔼Xᵢ − β₁ Yᵢ`. -/
theorem evalB_benchCoeffs_one (i : Fin N) :
    Θ.evalB (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀' h₀') T i 0
      = fun ω => abar * ∫ ω', (Θ.fwd 0).X i.castSucc ω' ∂μ - β₁ * (Θ.bwd 0).Y i.castSucc ω := by
  funext ω
  rw [evalB_benchCoeffs, kerPerpProj_one, ContinuousLinearMap.id_apply,
    fst_tupleMean_nodeState_eq_xMean, Fin.sum_univ_one, Matrix.one_apply_eq, one_mul]
  rfl

/-- The driver of the scalar benchmark along the node state: `fᵢ = β₂ Xᵢ + c̄ 𝔼Xᵢ`. -/
theorem evalF_benchCoeffs_one (i : Fin N) :
    Θ.evalF (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀' h₀') T i 0
      = fun ω => β₂ * (Θ.fwd 0).X i.castSucc ω + cbar * ∫ ω', (Θ.fwd 0).X i.castSucc ω' ∂μ := by
  funext ω
  rw [evalF_benchCoeffs, GX_one, ContinuousLinearMap.id_apply, fst_tupleMean_nodeState_eq_xMean,
    Fin.sum_univ_one, Matrix.one_apply_eq, one_mul]
  rfl

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The terminal value of the scalar benchmark: `g = X_N + Ḡ 𝔼X_N`. -/
theorem evalG_benchCoeffs_one :
    Θ.evalG (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀' h₀') 0
      = fun ω => (Θ.fwd 0).X (Fin.last N) ω
        + Gbar * ∫ ω', (Θ.fwd 0).X (Fin.last N) ω' ∂μ := by
  funext ω
  rw [evalG_benchCoeffs, GX_one, ContinuousLinearMap.id_apply, barycentre_xAt, Fin.sum_univ_one,
    Matrix.one_apply_eq, one_mul]
  rfl

/-- The forward integrand of the scalar benchmark along the node state, for floors read as the
integrand `(σ₀, h₀)` of the coordinate: `sᵢ = (σ₀ − β₁ Zᵢ, h₀ − β₁ Uᵢ)`. -/
theorem evalS_benchCoeffs_one
    (hs₀ : integrandCoordEquiv ν (Fin 1) (Fin 1) (toLp 2 (σ₀', h₀')) 0 = toLp 2 (σ₀, h₀))
    (i : Fin N) :
    Θ.evalS (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀' h₀') T i 0
      = fun ω => toLp 2 (σ₀ - β₁ • ((Θ.bwd 0).Z i ω).fst, h₀ - β₁ • ((Θ.bwd 0).Z i ω).snd) := by
  funext ω
  have e : (toLp 2 (σ₀' - β₁ • ContinuousLinearMap.adjoint (GZ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (Θ.nodeState i ω).2.2.1,
        h₀' - β₁ • ContinuousLinearMap.adjoint (GU (1 : Matrix (Fin 1) (Fin 1) ℝ) ν)
          (Θ.nodeState i ω).2.2.2)
      : WithLp 2 (EuclideanSpace ℝ (Fin 1 × Fin 1) × Lp (EuclideanSpace ℝ (Fin 1)) 2 ν))
      = toLp 2 (σ₀', h₀') - β₁ • Θ.zuAt i ω := by
    rw [GZ_one, GU_one, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
    rfl
  simp only [evalS, benchCoeffs]
  rw [e, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, integrandCoordEquiv_zuAt, hs₀,
    HVecCand.scalarBench_s_eq]

/-- **Following the scalar benchmark coefficients** of §6.1.1 (`m = n = d = 1`, `G = 1`) is
`FollowsScalarBench`, for floors read as the integrand `(σ₀, h₀)` of the coordinate. -/
theorem follows_benchCoeffs_one_iff
    (hs₀ : integrandCoordEquiv ν (Fin 1) (Fin 1) (toLp 2 (σ₀', h₀')) 0 = toLp 2 (σ₀, h₀)) :
    Θ.Follows (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀' h₀') T
      ↔ Θ.FollowsScalarBench abar cbar Gbar β₁ β₂ σ₀ h₀ := by
  constructor
  · intro h
    exact ⟨fun i => (h.b i 0).trans (Θ.evalB_benchCoeffs_one i),
      fun i => (h.s i 0).trans (Θ.evalS_benchCoeffs_one hs₀ i),
      fun i => (h.f i 0).trans (Θ.evalF_benchCoeffs_one i), (h.g 0).trans Θ.evalG_benchCoeffs_one⟩
  · intro h
    refine ⟨fun i a => ?_, fun i a => ?_, fun i c => ?_, fun c => ?_⟩
    · rw [Fin.fin_one_eq_zero a, h.b i, Θ.evalB_benchCoeffs_one i]
    · rw [Fin.fin_one_eq_zero a, h.s i, Θ.evalS_benchCoeffs_one hs₀ i]
    · rw [Fin.fin_one_eq_zero c, h.f i, Θ.evalF_benchCoeffs_one i]
    · rw [Fin.fin_one_eq_zero c, h.g, Θ.evalG_benchCoeffs_one]

end HVecTuple

namespace HVecCand
open MVFBSDEJ APosteriori

/-- **The estimator of Definition 3.7 for the scalar benchmark** of §6.1.1
(`m = n = d = 1`, `G = 1`) is `scalarBenchEpi`, for floors read as the integrand `(σ₀, h₀)` of
the coordinate. -/
theorem Epi_benchCoeffs_one [NeZero N] (Θ : HVecCand D 1 1)
    (hs₀ : integrandCoordEquiv ν (Fin 1) (Fin 1) (toLp 2 (σ₀', h₀')) 0 = toLp 2 (σ₀, h₀))
    (ξ₀ : Fin 1 → Ω → ℝ) :
    Θ.Epi (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀' h₀') T ξ₀
      = Θ.scalarBenchEpi abar cbar Gbar β₁ β₂ σ₀ h₀ (ξ₀ 0) := by
  have hb := fun i => Θ.toTuple.evalB_benchCoeffs_one (abar := abar) (cbar := cbar)
    (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀' := σ₀') (h₀' := h₀') (T := T) i
  have hs := fun i => Θ.toTuple.evalS_benchCoeffs_one (abar := abar) (cbar := cbar)
    (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (T := T) hs₀ i
  have hf := fun i => Θ.toTuple.evalF_benchCoeffs_one (abar := abar) (cbar := cbar)
    (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀' := σ₀') (h₀' := h₀') (T := T) i
  have hg := Θ.toTuple.evalG_benchCoeffs_one (abar := abar) (cbar := cbar)
    (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀' := σ₀') (h₀' := h₀')
  unfold Epi resX resY scalarBenchEpi
  simp only [Fin.sum_univ_one, hb, hs, hf, hg]
  rfl

end HVecCand

end APosteriori.CoupledFBSDEJ
