/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.IntegrandEffectivity

/-!
# The quadratic scaling of the estimator and the true error on the linear benchmark

Let `Θπ` be an exact discrete solution of the linear benchmark of §8.1.1 with initial datum `ξ₀`,
and let the candidates `Θ¹` and `Θᵉ` satisfy `Θᵉ = Θπ + ε (Θ¹ − Θπ)` in every channel: the forward
and backward states, the integrands `(Z, U)` and the orthogonal martingale. The coefficients of
the benchmark,

`b = ā G⁺G 𝔼X − β₁ Gᵀ Y`, `σ = σ₀ − β₁ Gᵀ Z`, `h = h₀ − β₁ Gᵀ U`, `f = β₂ G X + c̄ G 𝔼X`,
`g = G X + Ḡ G 𝔼X`,

are affine in the state and in the state mean, and the state mean of `Θᵉ` is
`𝔼Xπ + ε (𝔼X¹ − 𝔼Xπ)`. So every coefficient read along `Θᵉ` with its own laws is the one read
along `Θπ` plus `ε` times the difference along `Θ¹`, the step increments are linear, and the
residuals of `Θπ` vanish. Every residual of `Θᵉ` is therefore `ε` times the one of `Θ¹`, and so is
every error of `Θᵉ` against `Θπ`:

`Dπ(Θᵉ) = ε² Dπ(Θ¹)`, `Eπ(Θᵉ) = ε² Eπ(Θ¹)`.

## Main statements

* `bench_b_sub`, `bench_σ_sub`, `bench_h_sub`, `bench_f_sub`, `bench_g_sub` — the differences of
  the benchmark coefficients.
* `HVecTuple.CX_fwdTuple_smul`, `HVecTuple.CY_bwdTuple_smul`, `HVecTuple.rYT_bwdTuple_smul` — the
  residuals of `Θᵉ` are `ε` times those of `Θ¹`.
* `HVecTuple.Epi_apostOf_smul` — the estimator of the record scales with `ε²`.
* `HVecCand.Dpi_smul_sub` — the true discrete error of Definition 3.10 scales with `ε²`.
* `HVecCand.Epi_bench_smul_sub` — the estimator of Definition 3.9 on the benchmark scales with
  `ε²`.
-/

open MeasureTheory Filter WithLp APosteriori.OneStep MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
            APosteriori
open scoped Matrix

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### Classes in `L²` -/

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- If `f − h = ε (g − h)` almost everywhere, the same holds for the classes in `L²`. -/
theorem toLp_sub_eq_smul_of_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g h : Ω → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) {ε : ℝ}
    (e : ∀ᵐ ω ∂μ, f ω - h ω = ε • (g ω - h ω)) :
    hf.toLp f - hh.toLp h = ε • (hg.toLp g - hh.toLp h) := by
  rw [← MemLp.toLp_sub, ← MemLp.toLp_sub, ← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ e

end Helpers

/-! ### The differences of the benchmark coefficients -/

section Bench

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

/-- The difference of two drifts of the benchmark:
`δb = ā G⁺G δm_X − β₁ Gᵀ δy`. -/
theorem bench_b_sub (t : ℝ) (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) :
    (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).b t θ μ
      - (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).b t θ' μ'
      = abar • kerPerpProj G ((tupleMean μ).1 - (tupleMean μ').1)
        - β₁ • ContinuousLinearMap.adjoint (GX G) (θ.2.1 - θ'.2.1) := by
  simp only [benchCoeffs, map_sub]
  module

/-- The difference of two diffusions of the benchmark: `δσ = −β₁ Gᵀ δz`. -/
theorem bench_σ_sub (t : ℝ) (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) :
    (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ μ
      - (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ' μ'
      = (-β₁) • ContinuousLinearMap.adjoint (GZ G) (θ.2.2.1 - θ'.2.2.1) := by
  simp only [benchCoeffs, map_sub]
  module

/-- The difference of two jump coefficients of the benchmark: `δh = −β₁ Gᵀ δu`. -/
theorem bench_h_sub (t : ℝ) (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) :
    (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ μ
      - (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ' μ'
      = (-β₁) • ContinuousLinearMap.adjoint (GU G ν) (θ.2.2.2 - θ'.2.2.2) := by
  simp only [benchCoeffs, map_sub]
  module

/-- The difference of two drivers of the benchmark: `δf = β₂ G δx + c̄ G δm_X`. -/
theorem bench_f_sub (t : ℝ) (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) :
    (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).f t θ μ
      - (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).f t θ' μ'
      = β₂ • GX G (θ.1 - θ'.1) + cbar • GX G ((tupleMean μ).1 - (tupleMean μ').1) := by
  simp only [benchCoeffs, map_sub]
  module

/-- The difference of two terminal values of the benchmark: `δg = G δx + Ḡ G δ𝔟`. -/
theorem bench_g_sub (x x' : EuclideanSpace ℝ (Fin n)) (ρ ρ' : P2 (EuclideanSpace ℝ (Fin n))) :
    (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g x ρ
      - (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g x' ρ'
      = GX G (x - x') + Gbar • GX G (barycentre ρ - barycentre ρ') := by
  simp only [benchCoeffs, map_sub]
  module

end Bench

section Tuple

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Θe Θ1 Θπ : HVecTuple D n m} {ε : ℝ}

/-! ### The node states of `Θᵉ = Θπ + ε (Θ¹ − Θπ)` and their laws

Throughout, `Θe`, `Θ1` and `Θπ` are vector tuples with `Θe − Θπ = ε (Θ1 − Θπ)` almost surely in
the states and the integrands, and in the residual identities also in the martingales. -/

section States

variable (hX : ∀ a k, ∀ᵐ ω ∂μ, (Θe.fwd a).X k ω - (Θπ.fwd a).X k ω
    = ε * ((Θ1.fwd a).X k ω - (Θπ.fwd a).X k ω))
  (hY : ∀ c k, ∀ᵐ ω ∂μ, (Θe.bwd c).Y k ω - (Θπ.bwd c).Y k ω
    = ε * ((Θ1.bwd c).Y k ω - (Θπ.bwd c).Y k ω))
  (hZ : ∀ c i, ∀ᵐ ω ∂μ, (Θe.bwd c).Z i ω - (Θπ.bwd c).Z i ω
    = ε • ((Θ1.bwd c).Z i ω - (Θπ.bwd c).Z i ω))

include hX in
omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The forward states: `Xᵉₖ − Xπₖ = ε (X¹ₖ − Xπₖ)` in `ℝⁿ`. -/
theorem xAt_sub_ae (k : Fin (N + 1)) :
    ∀ᵐ ω ∂μ, Θe.xAt k ω - Θπ.xAt k ω = ε • (Θ1.xAt k ω - Θπ.xAt k ω) := by
  filter_upwards [ae_all_iff.mpr fun a => hX a k] with ω hω
  ext a
  simp only [PiLp.sub_apply, PiLp.smul_apply, xAt_apply, hω a, smul_eq_mul]

include hY in
omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The backward states: `Yᵉₖ − Yπₖ = ε (Y¹ₖ − Yπₖ)` in `ℝᵐ`. -/
theorem yAt_sub_ae (k : Fin (N + 1)) :
    ∀ᵐ ω ∂μ, Θe.yAt k ω - Θπ.yAt k ω = ε • (Θ1.yAt k ω - Θπ.yAt k ω) := by
  filter_upwards [ae_all_iff.mpr fun c => hY c k] with ω hω
  ext c
  simp only [PiLp.sub_apply, PiLp.smul_apply, yAt_apply, hω c, smul_eq_mul]

include hZ in
omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The integrand states: `(Zᵉᵢ, Uᵉᵢ) − (Zπᵢ, Uπᵢ) = ε ((Z¹ᵢ, U¹ᵢ) − (Zπᵢ, Uπᵢ))`. -/
theorem zuAt_sub_ae (i : Fin N) :
    ∀ᵐ ω ∂μ, Θe.zuAt i ω - Θπ.zuAt i ω = ε • (Θ1.zuAt i ω - Θπ.zuAt i ω) := by
  filter_upwards [ae_all_iff.mpr fun c => hZ c i] with ω hω
  have e : (toLp 2 fun c => (Θe.bwd c).Z i ω : PiLp 2 fun _ : Fin m =>
        WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)) - toLp 2 (fun c => (Θπ.bwd c).Z i ω)
      = ε • (toLp 2 (fun c => (Θ1.bwd c).Z i ω) - toLp 2 fun c => (Θπ.bwd c).Z i ω) := by
    ext c
    simp only [PiLp.sub_apply, PiLp.smul_apply, hω c]
  simp only [zuAt, ← map_sub, ← map_smul, e]

include hX in
/-- The state means of the node laws: `𝔼Xᵉᵢ − 𝔼Xπᵢ = ε (𝔼X¹ᵢ − 𝔼Xπᵢ)`. -/
theorem fst_tupleMean_sub (i : Fin N) :
    (tupleMean (lawP2 μ (Θe.nodeState i))).1 - (tupleMean (lawP2 μ (Θπ.nodeState i))).1
      = ε • ((tupleMean (lawP2 μ (Θ1.nodeState i))).1
        - (tupleMean (lawP2 μ (Θπ.nodeState i))).1) := by
  have hm : ∀ Θ : HVecTuple D n m,
      (tupleMean (lawP2 μ (Θ.nodeState i))).1 = ∫ ω, Θ.xAt i.castSucc ω ∂μ := fun Θ => by
    rw [tupleMean_lawP2 (Θ.memLp_nodeState i),
      fst_integral ((Θ.memLp_nodeState i).integrable one_le_two)]
    rfl
  have hI : ∀ Θ : HVecTuple D n m, Integrable (Θ.xAt i.castSucc) μ := fun Θ =>
    (Θ.memLp_xAt _).integrable one_le_two
  rw [hm, hm, hm, ← integral_sub (hI _) (hI _), ← integral_sub (hI _) (hI _),
    ← integral_smul]
  exact integral_congr_ae (xAt_sub_ae hX i.castSucc)

include hX in
omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The barycentres of the terminal state laws: `𝔼Xᵉ_N − 𝔼Xπ_N = ε (𝔼X¹_N − 𝔼Xπ_N)`. -/
theorem barycentre_sub :
    barycentre (lawP2 μ (Θe.xAt (Fin.last N))) - barycentre (lawP2 μ (Θπ.xAt (Fin.last N)))
      = ε • (barycentre (lawP2 μ (Θ1.xAt (Fin.last N)))
        - barycentre (lawP2 μ (Θπ.xAt (Fin.last N)))) := by
  have hI : ∀ Θ : HVecTuple D n m, Integrable (Θ.xAt (Fin.last N)) μ := fun Θ =>
    (Θ.memLp_xAt _).integrable one_le_two
  rw [barycentre_lawP2 (Θe.memLp_xAt _), barycentre_lawP2 (Θπ.memLp_xAt _),
    barycentre_lawP2 (Θ1.memLp_xAt _), ← integral_sub (hI _) (hI _),
    ← integral_sub (hI _) (hI _), ← integral_smul]
  exact integral_congr_ae (xAt_sub_ae hX _)

variable {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ T : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

include hX hY in
/-- The drifts of the benchmark along the node states and their laws:
`bᵉᵢ − bπᵢ = ε (b¹ᵢ − bπᵢ)`. -/
theorem evalB_bench_sub_ae (i : Fin N) (a : Fin n) :
    ∀ᵐ ω ∂μ, Θe.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω
        - Θπ.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω
      = ε * (Θ1.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω
        - Θπ.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω) := by
  filter_upwards [yAt_sub_ae hY i.castSucc] with ω hω
  unfold evalB
  rw [← PiLp.sub_apply, ← PiLp.sub_apply, bench_b_sub, bench_b_sub, fst_tupleMean_sub hX]
  change (abar • kerPerpProj G (ε • _) - β₁ • ContinuousLinearMap.adjoint (GX G)
    (Θe.yAt i.castSucc ω - Θπ.yAt i.castSucc ω)) a = _
  rw [hω]
  simp only [map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change _ = ε * ((abar • kerPerpProj G _ - β₁ • ContinuousLinearMap.adjoint (GX G)
    (Θ1.yAt i.castSucc ω - Θπ.yAt i.castSucc ω)) a)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

include hZ in
/-- The forward integrands of the benchmark along the node states:
`(σ, h)ᵉᵢ − (σ, h)πᵢ = ε ((σ, h)¹ᵢ − (σ, h)πᵢ)`. -/
theorem evalS_bench_sub_ae (i : Fin N) (a : Fin n) :
    ∀ᵐ ω ∂μ, Θe.evalS (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω
        - Θπ.evalS (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω
      = ε • (Θ1.evalS (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω
        - Θπ.evalS (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω) := by
  filter_upwards [zuAt_sub_ae hZ i] with ω hω
  have hz : (Θe.nodeState i ω).2.2.1 - (Θπ.nodeState i ω).2.2.1
      = ε • ((Θ1.nodeState i ω).2.2.1 - (Θπ.nodeState i ω).2.2.1) := by
    change (Θe.zuAt i ω).fst - (Θπ.zuAt i ω).fst = ε • ((Θ1.zuAt i ω).fst - (Θπ.zuAt i ω).fst)
    rw [← WithLp.sub_fst, hω, WithLp.smul_fst, WithLp.sub_fst]
  have hu : (Θe.nodeState i ω).2.2.2 - (Θπ.nodeState i ω).2.2.2
      = ε • ((Θ1.nodeState i ω).2.2.2 - (Θπ.nodeState i ω).2.2.2) := by
    change (Θe.zuAt i ω).snd - (Θπ.zuAt i ω).snd = ε • ((Θ1.zuAt i ω).snd - (Θπ.zuAt i ω).snd)
    rw [← WithLp.sub_snd, hω, WithLp.smul_snd, WithLp.sub_snd]
  unfold evalS
  rw [integrandCoord_sub, integrandCoord_sub, bench_σ_sub, bench_h_sub, bench_σ_sub,
    bench_h_sub, hz, hu, map_smul, map_smul, smul_comm (-β₁) ε, smul_comm (-β₁) ε,
    ← Prod.smul_mk, WithLp.toLp_smul, map_smul, PiLp.smul_apply]

include hX in
/-- The drivers of the benchmark along the node states and their laws:
`fᵉᵢ − fπᵢ = ε (f¹ᵢ − fπᵢ)`. -/
theorem evalF_bench_sub_ae (i : Fin N) (c : Fin m) :
    ∀ᵐ ω ∂μ, Θe.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c ω
        - Θπ.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c ω
      = ε * (Θ1.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c ω
        - Θπ.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c ω) := by
  filter_upwards [xAt_sub_ae hX i.castSucc] with ω hω
  have hx : (Θe.nodeState i ω).1 - (Θπ.nodeState i ω).1
      = ε • ((Θ1.nodeState i ω).1 - (Θπ.nodeState i ω).1) := hω
  unfold evalF
  rw [← PiLp.sub_apply, ← PiLp.sub_apply, bench_f_sub, bench_f_sub, fst_tupleMean_sub hX, hx,
    map_smul, map_smul, smul_comm β₂ ε, smul_comm cbar ε, ← smul_add, PiLp.smul_apply,
    smul_eq_mul]

include hX in
omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The terminal values of the benchmark along the terminal states and their laws:
`gᵉ − gπ = ε (g¹ − gπ)`. -/
theorem evalG_bench_sub_ae (c : Fin m) :
    ∀ᵐ ω ∂μ, Θe.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c ω
        - Θπ.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c ω
      = ε * (Θ1.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c ω
        - Θπ.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c ω) := by
  filter_upwards [xAt_sub_ae hX (Fin.last N)] with ω hω
  unfold evalG
  rw [← PiLp.sub_apply, ← PiLp.sub_apply, bench_g_sub, bench_g_sub, barycentre_sub hX, hω,
    map_smul, map_smul, smul_comm Gbar ε, ← smul_add, PiLp.smul_apply, smul_eq_mul]

end States

/-! ### The errors and residuals of `Θᵉ` -/

section Records

variable {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ T : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  (hX : ∀ a k, ∀ᵐ ω ∂μ, (Θe.fwd a).X k ω - (Θπ.fwd a).X k ω
    = ε * ((Θ1.fwd a).X k ω - (Θπ.fwd a).X k ω))
  (hY : ∀ c k, ∀ᵐ ω ∂μ, (Θe.bwd c).Y k ω - (Θπ.bwd c).Y k ω
    = ε * ((Θ1.bwd c).Y k ω - (Θπ.bwd c).Y k ω))
  (hZ : ∀ c i, ∀ᵐ ω ∂μ, (Θe.bwd c).Z i ω - (Θπ.bwd c).Z i ω
    = ε • ((Θ1.bwd c).Z i ω - (Θπ.bwd c).Z i ω))
  (hM : ∀ c k, ∀ᵐ ω ∂μ, (Θe.bwd c).M k ω - (Θπ.bwd c).M k ω
    = ε * ((Θ1.bwd c).M k ω - (Θπ.bwd c).M k ω))

include hX in
omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The forward error of `Θᵉ` against `Θπ` is `ε` times that of `Θ¹`. -/
theorem dX_fwdTuple_smul (a : Fin n) (k : Fin (N + 1)) :
    (Θe.fwdTuple a).dX (Θπ.fwdTuple a) k = ε • (Θ1.fwdTuple a).dX (Θπ.fwdTuple a) k :=
  toLp_sub_eq_smul_of_ae _ _ _ ((hX a k).mono fun ω h => by rw [smul_eq_mul]; exact h)

include hY in
omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The backward error of `Θᵉ` against `Θπ` is `ε` times that of `Θ¹`. -/
theorem dY_bwdTuple_smul (c : Fin m) (k : Fin (N + 1)) :
    (Θe.bwdTuple c).dY (Θπ.bwdTuple c) k = ε • (Θ1.bwdTuple c).dY (Θπ.bwdTuple c) k :=
  toLp_sub_eq_smul_of_ae _ _ _ ((hY c k).mono fun ω h => by rw [smul_eq_mul]; exact h)

include hM in
omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The martingale error of `Θᵉ` against `Θπ` is `ε` times that of `Θ¹`. -/
theorem dM_bwdTuple_smul (c : Fin m) (k : Fin (N + 1)) :
    (Θe.bwdTuple c).dM (Θπ.bwdTuple c) k = ε • (Θ1.bwdTuple c).dM (Θπ.bwdTuple c) k :=
  toLp_sub_eq_smul_of_ae _ _ _ ((hM c k).mono fun ω h => by rw [smul_eq_mul]; exact h)

include hZ in
omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The integrand-increment difference of `Θᵉ` against `Θπ` is `ε` times that of `Θ¹`. -/
theorem dzIncr_bwdTuple_smul (c : Fin m) (j : Fin N) :
    (Θe.bwdTuple c).dzIncr (Θπ.bwdTuple c) j = ε • (Θ1.bwdTuple c).dzIncr (Θπ.bwdTuple c) j := by
  rw [HGridTuple.dzIncr_eq, HGridTuple.dzIncr_eq, ← map_smul, ← toLpMeas_smul]
  exact congrArg _ (toLpMeas_congr _ _ _ _ _ (hZ c j))

variable
  (hfe : Θe.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T)
  (hf1 : Θ1.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T)
  (hfπ : Θπ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T)

include hfe hf1 hfπ hX hY in
/-- The drift difference of `Θᵉ` against `Θπ` is `ε` times that of `Θ¹`. -/
theorem db_fwdTuple_smul (a : Fin n) (j : Fin N) :
    (Θe.fwdTuple a).db (Θπ.fwdTuple a) j = ε • (Θ1.fwdTuple a).db (Θπ.fwdTuple a) j := by
  refine toLp_sub_eq_smul_of_ae _ _ _ ?_
  change ∀ᵐ ω ∂μ, (Θe.fwd a).b j ω - (Θπ.fwd a).b j ω = ε • ((Θ1.fwd a).b j ω - (Θπ.fwd a).b j ω)
  rw [hfe.b j a, hf1.b j a, hfπ.b j a]
  simpa only [smul_eq_mul] using evalB_bench_sub_ae hX hY j a

include hfe hf1 hfπ hZ in
/-- The forward-increment difference of `Θᵉ` against `Θπ` is `ε` times that of `Θ¹`. -/
theorem dsIncr_fwdTuple_smul (a : Fin n) (j : Fin N) :
    (Θe.fwdTuple a).dsIncr (Θπ.fwdTuple a) j = ε • (Θ1.fwdTuple a).dsIncr (Θπ.fwdTuple a) j := by
  rw [HGridTuple.dsIncr_eq, HGridTuple.dsIncr_eq, ← map_smul, ← toLpMeas_smul]
  refine congrArg _ (toLpMeas_congr _ _ _ _ _ ?_)
  filter_upwards [evalS_bench_sub_ae (T := T) (G := G) (abar := abar) (cbar := cbar)
    (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) hZ j a] with ω hω
  change (Θe.fwd a).s j ω - (Θπ.fwd a).s j ω = ε • ((Θ1.fwd a).s j ω - (Θπ.fwd a).s j ω)
  rw [hfe.s j a, hf1.s j a, hfπ.s j a]
  exact hω

include hfe hf1 hfπ hX in
/-- The driver difference of `Θᵉ` against `Θπ` is `ε` times that of `Θ¹`. -/
theorem df_bwdTuple_smul (c : Fin m) (j : Fin N) :
    (Θe.bwdTuple c).df (Θπ.bwdTuple c) j = ε • (Θ1.bwdTuple c).df (Θπ.bwdTuple c) j := by
  refine toLp_sub_eq_smul_of_ae _ _ _ ?_
  change ∀ᵐ ω ∂μ, (Θe.bwd c).f j ω - (Θπ.bwd c).f j ω = ε • ((Θ1.bwd c).f j ω - (Θπ.bwd c).f j ω)
  rw [hfe.f j c, hf1.f j c, hfπ.f j c]
  simpa only [smul_eq_mul] using evalF_bench_sub_ae hX j c

include hfe hf1 hfπ hX in
/-- The terminal-value difference of `Θᵉ` against `Θπ` is `ε` times that of `Θ¹`. -/
theorem dg_bwdTuple_smul (c : Fin m) :
    (Θe.bwdTuple c).dg (Θπ.bwdTuple c) = ε • (Θ1.bwdTuple c).dg (Θπ.bwdTuple c) := by
  refine toLp_sub_eq_smul_of_ae _ _ _ ?_
  change ∀ᵐ ω ∂μ, (Θe.bwd c).g ω - (Θπ.bwd c).g ω = ε • ((Θ1.bwd c).g ω - (Θπ.bwd c).g ω)
  rw [hfe.g c, hf1.g c, hfπ.g c]
  simpa only [smul_eq_mul] using evalG_bench_sub_ae hX c

variable (hπ : Θπ.IsScheme)

include hπ hfe hf1 hfπ hX hY hZ in
/-- The cumulative forward residuals: `Cˣᵢ(Θᵉ) = ε Cˣᵢ(Θ¹)`. -/
theorem CX_fwdTuple_smul (a : Fin n) (i : Fin N) :
    (Θe.fwdTuple a).CX i = ε • (Θ1.fwdTuple a).CX i := by
  have e : (fun j => D.τ • (Θe.fwdTuple a).db (Θπ.fwdTuple a) j
      + (Θe.fwdTuple a).dsIncr (Θπ.fwdTuple a) j)
      = fun j => ε • (D.τ • (Θ1.fwdTuple a).db (Θπ.fwdTuple a) j
        + (Θ1.fwdTuple a).dsIncr (Θπ.fwdTuple a) j) :=
    funext fun j => by
      rw [db_fwdTuple_smul hX hY hfe hf1 hfπ, dsIncr_fwdTuple_smul hZ hfe hf1 hfπ,
        smul_comm D.τ ε, smul_add]
  rw [HGridTuple.CX_eq _ _ (hπ.fwdTuple a) i, HGridTuple.CX_eq _ _ (hπ.fwdTuple a) i,
    dX_fwdTuple_smul hX, dX_fwdTuple_smul hX, e, cum_smul, smul_sub, smul_sub]

include hπ hfe hf1 hfπ hX hY hZ hM in
/-- The cumulative backward residuals: `Cʸᵢ(Θᵉ) = ε Cʸᵢ(Θ¹)`. -/
theorem CY_bwdTuple_smul (c : Fin m) (i : Fin N) :
    (Θe.bwdTuple c).CY i = ε • (Θ1.bwdTuple c).CY i := by
  have e : (fun j => D.τ • (Θe.bwdTuple c).df (Θπ.bwdTuple c) j
      - (Θe.bwdTuple c).dzIncr (Θπ.bwdTuple c) j)
      = fun j => ε • (D.τ • (Θ1.bwdTuple c).df (Θπ.bwdTuple c) j
        - (Θ1.bwdTuple c).dzIncr (Θπ.bwdTuple c) j) :=
    funext fun j => by
      rw [df_bwdTuple_smul hX hfe hf1 hfπ, dzIncr_bwdTuple_smul hZ, smul_comm D.τ ε, smul_sub]
  rw [HGridTuple.CY_eq _ _ (hπ.bwdTuple c) i, HGridTuple.CY_eq _ _ (hπ.bwdTuple c) i,
    dY_bwdTuple_smul hY, dY_bwdTuple_smul hY, dM_bwdTuple_smul hM, e, cum_smul, smul_sub,
    smul_add, smul_sub]

include hπ hfe hf1 hfπ hX hY in
/-- The terminal residuals: `rʸ_T(Θᵉ) = ε rʸ_T(Θ¹)`. -/
theorem rYT_bwdTuple_smul (c : Fin m) : (Θe.bwdTuple c).rYT = ε • (Θ1.bwdTuple c).rYT := by
  have h1 := dY_bwdTuple_smul hY c (Fin.last N)
  have h2 := dg_bwdTuple_smul hX hfe hf1 hfπ c
  have h3 := (hπ.bwdTuple c).rYT_eq_zero
  unfold HGridTuple.dY at h1
  unfold HGridTuple.dg at h2
  unfold HGridTuple.rYT at h3 ⊢
  rw [sub_eq_iff_eq_add] at h1 h2
  rw [sub_eq_zero] at h3
  rw [h1, h2, h3]
  module

include hπ hfe hf1 hfπ hX hY hZ hM in
/-- **The estimator of the record scales quadratically**: for `Θᵉ = Θπ + ε (Θ¹ − Θπ)` along
the linear benchmark, against its exact solution `Θπ`, `Eπ(Θᵉ) = ε² Eπ(Θ¹)`. -/
theorem Epi_apostOf_smul [NeZero N] : (Θe.apostOf Θπ).Epi = ε ^ 2 * (Θ1.apostOf Θπ).Epi := by
  have h0 : ∀ a, (Θe.fwdTuple a).rX0 (Θπ.fwdTuple a) = ε • (Θ1.fwdTuple a).rX0 (Θπ.fwdTuple a) :=
    fun a => dX_fwdTuple_smul hX a 0
  change ∑ a, ‖(Θe.fwdTuple a).rX0 (Θπ.fwdTuple a)‖ ^ 2 + ∑ c, ‖(Θe.bwdTuple c).rYT‖ ^ 2
      + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ‖(Θe.fwdTuple a).CX i‖ ^ 2)
      + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ‖(Θe.bwdTuple c).CY i‖ ^ 2)
    = ε ^ 2 * (∑ a, ‖(Θ1.fwdTuple a).rX0 (Θπ.fwdTuple a)‖ ^ 2 + ∑ c, ‖(Θ1.bwdTuple c).rYT‖ ^ 2
      + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ‖(Θ1.fwdTuple a).CX i‖ ^ 2)
      + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ‖(Θ1.bwdTuple c).CY i‖ ^ 2))
  simp only [h0, rYT_bwdTuple_smul hX hY hfe hf1 hfπ hπ,
    CX_fwdTuple_smul hX hY hZ hfe hf1 hfπ hπ, CY_bwdTuple_smul hX hY hZ hM hfe hf1 hfπ hπ,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
  rw [← Finset.mul₀_sup' (sq_nonneg ε), ← Finset.mul₀_sup' (sq_nonneg ε)]
  ring

end Records

end HVecTuple

namespace HVecCand
open MVFBSDEJ APosteriori

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The true discrete error scales quadratically**: if `Θᵉ = Θ⁰ + ε (Θ¹ − Θ⁰)` in every
channel almost surely, then `Dπ(Θᵉ, Θ⁰) = ε² Dπ(Θ¹, Θ⁰)`. -/
theorem Dpi_smul_sub (Θ0 Θ1 Θe : HVecCand D n m) {ε : ℝ}
    (hX : ∀ a k, Θe.X a k =ᵐ[μ] fun ω => Θ0.X a k ω + ε * (Θ1.X a k ω - Θ0.X a k ω))
    (hY : ∀ c k, Θe.Y c k =ᵐ[μ] fun ω => Θ0.Y c k ω + ε * (Θ1.Y c k ω - Θ0.Y c k ω))
    (hZ : ∀ c i, Θe.Z c i =ᵐ[μ] fun ω => Θ0.Z c i ω + ε • (Θ1.Z c i ω - Θ0.Z c i ω))
    (hM : ∀ c k, Θe.M c k =ᵐ[μ] fun ω => Θ0.M c k ω + ε * (Θ1.M c k ω - Θ0.M c k ω)) :
    Θe.Dpi Θ0 = ε ^ 2 * Θ1.Dpi Θ0 := by
  have hsq : ∀ {f g h : Ω → ℝ}, (f =ᵐ[μ] fun ω => h ω + ε * (g ω - h ω)) →
      ∫ ω, (f ω - h ω) ^ 2 ∂μ = ε ^ 2 * ∫ ω, (g ω - h ω) ^ 2 ∂μ := fun {f g h} e => by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [e] with ω hω
    rw [hω]
    ring
  have hXk : ∀ k, ∑ a, ∫ ω, (Θe.X a k ω - Θ0.X a k ω) ^ 2 ∂μ
      = ε ^ 2 * ∑ a, ∫ ω, (Θ1.X a k ω - Θ0.X a k ω) ^ 2 ∂μ := fun k => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => hsq (hX a k)
  have hYk : ∀ k, ∑ c, ∫ ω, (Θe.Y c k ω - Θ0.Y c k ω) ^ 2 ∂μ
      = ε ^ 2 * ∑ c, ∫ ω, (Θ1.Y c k ω - Θ0.Y c k ω) ^ 2 ∂μ := fun k => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => hsq (hY c k)
  have hZi : ∀ i, ∑ c, ∫ ω, ‖Θe.Z c i ω - Θ0.Z c i ω‖ ^ 2 ∂μ
      = ε ^ 2 * ∑ c, ∫ ω, ‖Θ1.Z c i ω - Θ0.Z c i ω‖ ^ 2 ∂μ := fun i => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hZ c i] with ω hω
    rw [hω, add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hMN : ∑ c, ∫ ω, (Θe.M c (Fin.last N) ω - Θ0.M c (Fin.last N) ω) ^ 2 ∂μ
      = ε ^ 2 * ∑ c, ∫ ω, (Θ1.M c (Fin.last N) ω - Θ0.M c (Fin.last N) ω) ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => hsq (hM c _)
  unfold Dpi
  simp only [hXk, hYk, hZi, hMN]
  have hZs : ∑ i, D.τ * (ε ^ 2 * ∑ c, ∫ ω, ‖Θ1.Z c i ω - Θ0.Z c i ω‖ ^ 2 ∂μ)
      = ε ^ 2 * ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ1.Z c i ω - Θ0.Z c i ω‖ ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← Finset.mul₀_sup' (sq_nonneg ε), ← Finset.mul₀_sup' (sq_nonneg ε), hZs]
  ring

variable {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ T : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {ℱ : Filtration ℝ mΩ}

/-- **The estimator scales quadratically on the linear benchmark** (§8.1.1): for an exact
discrete solution `Θπ` of the linear benchmark with initial datum `ξ₀` and candidates with
`Θᵉ = Θπ + ε (Θ¹ − Θπ)` in every channel almost surely, the estimator of Definition 3.9 is
`Eπ(Θᵉ) = ε² Eπ(Θ¹)`. -/
theorem Epi_bench_smul_sub [NeZero N] (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)
    {Θπ : HVecTuple D n m} (hπ : Θπ.IsScheme)
    (hfπ : Θπ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[μ] ξ₀ a) (Θ1 Θe : HVecCand D n m) {ε : ℝ}
    (hX : ∀ a k, Θe.X a k =ᵐ[μ] fun ω => (Θπ.fwd a).X k ω + ε * (Θ1.X a k ω - (Θπ.fwd a).X k ω))
    (hY : ∀ c k, Θe.Y c k =ᵐ[μ] fun ω => (Θπ.bwd c).Y k ω + ε * (Θ1.Y c k ω - (Θπ.bwd c).Y k ω))
    (hZ : ∀ c i, Θe.Z c i =ᵐ[μ] fun ω => (Θπ.bwd c).Z i ω + ε • (Θ1.Z c i ω - (Θπ.bwd c).Z i ω))
    (hM : ∀ c k, Θe.M c k =ᵐ[μ] fun ω => (Θπ.bwd c).M k ω + ε * (Θ1.M c k ω - (Θπ.bwd c).M k ω)) :
    Θe.Epi (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T ξ₀
      = ε ^ 2 * Θ1.Epi (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T ξ₀ := by
  have hJ := APosteriori.Spec.jointBorel_bench (ν := ν) (G := G) (abar := abar) (cbar := cbar)
    (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) T
  have hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i)
      (max (benchLip (d := d) ν G abar cbar β₁ β₂) (benchLipT G Gbar))
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) :=
    fun i _ => diagonalLipschitzHAt_bench (le_max_left _ _) _
  have hLT : TerminalLipschitz ℱ μ T
      (max (benchLip (d := d) ν G abar cbar β₁ β₂) (benchLipT G Gbar))
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g :=
    terminalLipschitz_bench (le_max_right _ _)
  rw [← Θe.Epi_apostOf_follower hT hJ hD hL hLT Θπ hξ,
    ← Θ1.Epi_apostOf_follower hT hJ hD hL hLT Θπ hξ]
  refine HVecTuple.Epi_apostOf_smul (fun a k => (hX a k).mono fun ω h => ?_)
    (fun c k => (hY c k).mono fun ω h => ?_) (fun c i => (hZ c i).mono fun ω h => ?_)
    (fun c k => (hM c k).mono fun ω h => ?_) (Θe.follows_follower hT hJ hD hL hLT)
    (Θ1.follows_follower hT hJ hD hL hLT) hfπ hπ
  · change Θe.X a k ω - _ = ε * (Θ1.X a k ω - _)
    rw [h]
    ring
  · change Θe.Y c k ω - _ = ε * (Θ1.Y c k ω - _)
    rw [h]
    ring
  · change Θe.Z c i ω - _ = ε • (Θ1.Z c i ω - _)
    rw [h, add_sub_cancel_left]
  · change Θe.M c k ω - _ = ε * (Θ1.M c k ω - _)
    rw [h]
    ring

end HVecCand

end Tuple

end APosteriori.CoupledFBSDEJ
