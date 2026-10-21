/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkCentred
import APosteriori.BenchmarkRank

/-!
# Range perturbations of the linear benchmark

§9.1.2 of the a-posteriori paper. For the linear benchmark of §8.1.1 with a coupling
`G ∈ ℝ^{m×n}`,

`b = ā G⁺G m_X(μ) − β₁ Gᵀ y`, `f = β₂ G x + c̄ G m_X(μ)`, `g = G x + Ḡ G 𝔟(ρ)`,

the projection `G⁺G` onto `(ker G)^⊥ = ran Gᵀ` fixes `ran Gᵀ`, and `G` is injective there. Let a
candidate `Θ` have the backward states of a vector tuple `Θπ`, its states being `X̂ₖ = Xₖ + δXₖ`
with `δXₖ ∈ ran Gᵀ` almost surely at every node. The mean `𝔼δXₖ` then lies in `ran Gᵀ` as well,
so along `Θ`, with its own laws, the three coefficients move by

`δbᵢ = ā 𝔼δXᵢ`, `δfᵢ = β₂ G δXᵢ + c̄ G 𝔼δXᵢ`, `δg = G δX_N + Ḡ G 𝔼δX_N`.

For the witnesses, the benchmark at `β₁ = β₂ = 1` and couplings `ā, c̄, Ḡ` meeting the
determinant condition of Remark D.2 has an exact discrete solution for every coupling of full
rank, on grids with arbitrarily many steps.

## Main statements

* `kerPerpProj_adjoint` — `G⁺G (Gᵀ y) = Gᵀ y`.
* `transpose_mulVec_eq_zero` — `G (Gᵀ y) = 0` forces `Gᵀ y = 0`.
* `HVecCand.eval_bench_range` — the drift, the driver and the terminal value along a range
  perturbation.
* `bench_instance_rank_coupled_gt` — an exact discrete solution of the benchmark with couplings,
  on a grid of more than `N₀` steps.
* `bench_instance_rank_coupled` — an exact discrete solution of the benchmark with couplings.
-/

open MeasureTheory ProbabilityTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
open scoped Matrix

namespace APosteriori
open MVFBSDEJ APosteriori

variable {n m : ℕ}

/-- **`G⁺G` fixes `ran Gᵀ`**: `G⁺G (Gᵀ y) = Gᵀ y`, since `Gᵀ y` is orthogonal to `ker G`. -/
theorem kerPerpProj_adjoint (G : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    kerPerpProj G (ContinuousLinearMap.adjoint (GX G) y)
      = ContinuousLinearMap.adjoint (GX G) y := by
  unfold kerPerpProj
  rw [Submodule.starProjection_eq_self_iff, Submodule.mem_orthogonal]
  intro u hu
  rw [ContinuousLinearMap.adjoint_inner_right]
  have : GX G u = 0 := hu
  rw [this, inner_zero_left]

/-- **`G` is injective on `ran Gᵀ`**: `G (Gᵀ y) = 0` forces `Gᵀ y = 0`, since
`|Gᵀ y|² = ⟨y, G Gᵀ y⟩`. -/
theorem transpose_mulVec_eq_zero {G : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ}
    (h : G *ᵥ (Gᵀ *ᵥ y) = 0) : Gᵀ *ᵥ y = 0 := by
  have h0 : (Gᵀ *ᵥ y) ⬝ᵥ (Gᵀ *ᵥ y) = 0 :=
    calc (Gᵀ *ᵥ y) ⬝ᵥ (Gᵀ *ᵥ y) = (y ᵥ* G) ⬝ᵥ (Gᵀ *ᵥ y) := by rw [Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (G *ᵥ (Gᵀ *ᵥ y)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = 0 := by rw [h, dotProduct_zero]
  exact dotProduct_self_eq_zero.mp h0

end APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace HVecCand
open MVFBSDEJ APosteriori

open APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ T : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

/-- **The coefficients along a range perturbation.** Let the bare candidate `Θ` have the backward
states of the vector tuple `Θπ` almost surely, and states with `X̂ₖ − Xₖ ∈ ran Gᵀ` almost surely
at every node. Then, almost surely, the drift, the driver and the terminal value of the linear
benchmark, read along `Θ` with its own laws, are those read along `Θπ` plus `ā 𝔼δXᵢ`,
`β₂ G δXᵢ + c̄ G 𝔼δXᵢ` and `G δX_N + Ḡ G 𝔼δX_N`, coordinatewise. -/
theorem eval_bench_range (Θπ : HVecTuple D n m) (Θ : HVecCand D n m)
    (hran : ∀ k, ∀ᵐ ω ∂μ, ∃ y : Fin m → ℝ,
      (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = Gᵀ *ᵥ y)
    (hY : ∀ c k, Θ.Y c k =ᵐ[μ] (Θπ.bwd c).Y k) :
    (∀ i a, Θ.toTuple.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a
        =ᵐ[μ] fun ω => Θπ.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω
          + abar * ∫ ω', (Θ.X a i.castSucc ω' - (Θπ.fwd a).X i.castSucc ω') ∂μ)
      ∧ (∀ i c, Θ.toTuple.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c
        =ᵐ[μ] fun ω => Θπ.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c ω
          + β₂ * (G *ᵥ fun a => Θ.X a i.castSucc ω - (Θπ.fwd a).X i.castSucc ω) c
          + cbar * (G *ᵥ fun a =>
              ∫ ω', (Θ.X a i.castSucc ω' - (Θπ.fwd a).X i.castSucc ω') ∂μ) c)
      ∧ ∀ c, Θ.toTuple.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c
        =ᵐ[μ] fun ω => Θπ.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c ω
          + (G *ᵥ fun a => Θ.X a (Fin.last N) ω - (Θπ.fwd a).X (Fin.last N) ω) c
          + Gbar * (G *ᵥ fun a =>
              ∫ ω', (Θ.X a (Fin.last N) ω' - (Θπ.fwd a).X (Fin.last N) ω') ∂μ) c := by
  set δ : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin n) := fun k ω =>
    toLp 2 fun a => Θ.X a k ω - (Θπ.fwd a).X k ω with hδ
  have hδL : ∀ a k, MemLp (fun ω => Θ.X a k ω - (Θπ.fwd a).X k ω) 2 μ := fun a k =>
    (Θ.memLp_X a k).sub ((Θπ.fwd a).memLp_X k)
  have hδI : ∀ k, Integrable (δ k) μ := fun k =>
    (memLp_piLp_iff.mpr fun a => hδL a k).integrable one_le_two
  have hδm : ∀ k, ∫ ω, δ k ω ∂μ
      = toLp 2 fun a => ∫ ω, (Θ.X a k ω - (Θπ.fwd a).X k ω) ∂μ := fun k => by
    refine PiLp.ext fun a => ?_
    have h := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (hδI k)
    simpa [δ] using h.symm
  have hproj : ∀ k, kerPerpProj G (∫ ω, δ k ω ∂μ) = ∫ ω, δ k ω ∂μ := fun k => by
    rw [← (kerPerpProj G).integral_comp_comm (hδI k)]
    refine integral_congr_ae ?_
    filter_upwards [hran k] with ω ⟨y, hy⟩
    have e : δ k ω = ContinuousLinearMap.adjoint (GX G) (toLp 2 y) := by
      rw [adjoint_GX, GX_toLp, ← hy]
    rw [e, kerPerpProj_adjoint]
  have hint : ∀ a k, ∫ ω, Θ.X a k ω ∂μ
      = ∫ ω, (Θπ.fwd a).X k ω ∂μ + ∫ ω, (Θ.X a k ω - (Θπ.fwd a).X k ω) ∂μ := fun a k => by
    rw [integral_sub ((Θ.memLp_X a k).integrable one_le_two)
      (((Θπ.fwd a).memLp_X k).integrable one_le_two)]
    ring
  have hxm : ∀ k, Θ.toTuple.xMean k = Θπ.xMean k + ∫ ω, δ k ω ∂μ := fun k => by
    rw [hδm]
    refine PiLp.ext fun a => ?_
    simp only [HVecTuple.xMean, PiLp.add_apply]
    exact hint a k
  refine ⟨fun i a => ?_, fun i c => ?_, fun c => ?_⟩
  · filter_upwards [ae_all_iff.mpr fun c => hY c i.castSucc] with ω hω
    rw [HVecTuple.evalB_benchCoeffs, HVecTuple.evalB_benchCoeffs,
      HVecTuple.fst_tupleMean_nodeState_eq_xMean, HVecTuple.fst_tupleMean_nodeState_eq_xMean,
      hxm, map_add, hproj, hδm]
    simp only [PiLp.add_apply]
    have e : ∀ c, (Θ.toTuple.bwd c).Y i.castSucc ω = (Θπ.bwd c).Y i.castSucc ω := hω
    simp only [e]
    ring
  · refine Eventually.of_forall fun ω => ?_
    beta_reduce
    rw [HVecTuple.evalF_benchCoeffs, HVecTuple.evalF_benchCoeffs,
      HVecTuple.fst_tupleMean_nodeState_eq_xMean, HVecTuple.fst_tupleMean_nodeState_eq_xMean,
      hxm, map_add, hδm]
    simp only [PiLp.add_apply, GX_apply, Matrix.mulVec, dotProduct]
    change β₂ * ∑ a, G c a * Θ.X a i.castSucc ω + _ = _
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  · refine Eventually.of_forall fun ω => ?_
    beta_reduce
    rw [HVecTuple.evalG_benchCoeffs, HVecTuple.evalG_benchCoeffs, HVecTuple.barycentre_xAt,
      HVecTuple.barycentre_xAt, hxm, map_add, hδm]
    simp only [PiLp.add_apply, GX_apply, Matrix.mulVec, dotProduct]
    change ∑ a, G c a * Θ.X a (Fin.last N) ω + _ = _
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

end HVecCand

end APosteriori.CoupledFBSDEJ

namespace APosteriori
open MVFBSDEJ APosteriori

open APosteriori.CoupledFBSDEJ LevyStochCalc.Driver

/-- **An exact solution of the linear benchmark with couplings, on a fine grid.** Over a
probability space carrying a Lévy driver with `d = 1` and `ν = δ₀` on `ℝ`, with `𝒢₀ = ⊥` and
`T = 1`, for a coupling `G ∈ ℝ^{m×n}` of full rank, `m, n ≥ 1`, couplings with `Ḡ ≥ 0` and
`ā² s_min(G)⁻² / 4 < (1 + c̄) · 1`, and every `N₀`, the linear benchmark of §8.1.1 at
`β₁ = β₂ = 1`, `σ₀ = 0`, `h₀ = 0` has an exact discrete solution with initial datum `0` on a grid
of some number `N > N₀` of steps. -/
theorem bench_instance_rank_coupled_gt (N₀ : ℕ) (hn : n ≠ 0) (hm : m ≠ 0)
    (G : Matrix (Fin m) (Fin n) ℝ) (hG : G.rank = min m n) {abar cbar Gbar : ℝ}
    (hGbar : 0 ≤ Gbar) (hdet : abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (1 + cbar) * 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (Θπ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) n m),
      N₀ < N ∧ Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) G abar cbar Gbar 1 1 0 0) 1
      ∧ ∀ a, (Θπ.fwd a).X 0 = fun _ => 0 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  obtain ⟨hJ, hc, hN⟩ := Spec.bench_nodeHyps (ν := Measure.dirac (0 : ℝ))
    (ℱ := MVFBSDEJ.WellPosedness.Enlarged.enlJoint ⊥ D bot_le) (P := P) (T := 1)
    (G := G) (abar := abar) (cbar := cbar) (Gbar := Gbar)
    (β₁ := 1) (β₂ := 1) (σ₀ := 0) (h₀ := 0) (d := 1) one_pos hG one_pos zero_le_one
    (fun _ => one_pos) hGbar hdet
  have hτ₀ := apostMesh_pos (L := max (benchLip (d := 1) (Measure.dirac (0 : ℝ)) G abar cbar 1 1)
    (benchLipT G Gbar)) hG hm hn zero_le_one hc
  obtain ⟨N, hN'⟩ := exists_nat_gt (max (N₀ : ℝ) (1 / apostMesh G
    (max (benchLip (d := 1) (Measure.dirac (0 : ℝ)) G abar cbar 1 1) (benchLipT G Gbar)) 1 1
    (min 1 (benchFloor G abar cbar 1 1)) (min 1 (benchFloor G abar cbar 1 1))))
  have hN₀ : N₀ < N := by exact_mod_cast (le_max_left _ _).trans_lt hN'
  have hNm := (le_max_right _ _).trans_lt hN'
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hτ₀).trans hNm
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs := ((one_div_lt hτ₀ hNpos).mp hNm).le
  obtain ⟨Θπ, hs, hf, h0, -, -⟩ := HVecTuple.wellPosed_two_sided_levyL2GridDriversEnl ⊥ D bot_le
    hind₀ hτ hG hm hn hc (hN N) hJ hτs (ξ₀ := fun _ _ => (0 : ℝ))
    (fun _ => memLp_const 0) (fun _ => stronglyMeasurable_const)
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θπ, hN₀, hs, hf, h0⟩

/-- **An exact solution of the linear benchmark with couplings.** Over a probability space
carrying a Lévy driver with `d = 1` and `ν = δ₀` on `ℝ`, with `𝒢₀ = ⊥` and `T = 1`, for a coupling
`G ∈ ℝ^{m×n}` of full rank, `m, n ≥ 1`, couplings with `Ḡ ≥ 0` and
`ā² s_min(G)⁻² / 4 < (1 + c̄) · 1`, and some number `N` of steps, the linear benchmark of §8.1.1
at `β₁ = β₂ = 1`, `σ₀ = 0`, `h₀ = 0` has an exact discrete solution with initial datum `0`. -/
theorem bench_instance_rank_coupled (hn : n ≠ 0) (hm : m ≠ 0) (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : G.rank = min m n) {abar cbar Gbar : ℝ} (hGbar : 0 ≤ Gbar)
    (hdet : abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (1 + cbar) * 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (Θπ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) n m),
      Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) G abar cbar Gbar 1 1 0 0) 1
      ∧ ∀ a, (Θπ.fwd a).X 0 = fun _ => 0 := by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θπ, -, hs, hf, h0⟩ :=
    bench_instance_rank_coupled_gt 0 hn hm G hG hGbar hdet
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θπ, hs, hf, h0⟩

end APosteriori
