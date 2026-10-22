/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Benchmark
import APosteriori.BenchmarkFeedbackLinear
import APosteriori.BenchmarkRiccati
import APosteriori.Preamble

/-!
# The integrands of the linear benchmark are deterministic feedbacks

For the linear benchmark of §6.1.1 of the a-posteriori paper with `β₁, β₂ ≥ 0`, let `P` solve
the matrix Riccati equation `P' = β₁ P Gᵀ P − β₂ G`, `P(T) = G`, on `t ≤ T`, let `S = P Gᵀ` and
let `A = (I + β₁ S)⁻¹ P` be the feedback gain. Every solution `(X, Y, Z, U)` of the benchmark in
the class `𝒮` has the deterministic integrands

`Z_s = A(s) σ₀`,   `U_s = A(s) h₀`   for almost every `(ω, s) ∈ Ω × [0, T]`,

the product `A(s) σ₀` taken column by column and `A(s) h₀` mark by mark. The solution is not
assumed unique, and the affine form `Y = P X + p` of the backward state is not used.

With `m_s` the state mean of the law of the tuple at time `s`, which is deterministic, the
process `V = Y − P X` solves, by the product rule for the deterministic weight `P`, the linear
backward equation with

* terminal value `G X_T + Ḡ G 𝔟 − P(T) X_T = Ḡ G 𝔟`, deterministic, since `P(T) = G`;
* drift `f + P' X + P b = −β₁ S V + c̄ G m + ā P G⁺G m`, by the Riccati equation;
* integrands `Z − P σ = (I + β₁ S) Z − P σ₀` and `U − P γ`, where `γ` represents
  `h = h₀ − β₁ Gᵀ U` at almost every time, almost surely.

A linear backward equation with a deterministic terminal value and a drift affine in the
solution with deterministic bounded coefficients has zero integrands
(`MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.energy_eq_zero_of_affine`). So
`(I + β₁ S) Z = P σ₀` and `(I + β₁ S) U = P h₀` almost everywhere, and `I + β₁ S` is invertible on
`[0, T]`.

## Main statements

* `bench_drift_apply` — the drift of `Y − P X` for the benchmark, in coordinates.
* `feedback_mulVec_eq`, `uLift_eq_GU_of_rep` — `z = P (σ − β₁ Gᵀ z)` gives `z = A σ`, in `ℝᵐ`
  and in `L²(ν; ℝᵐ)`.
* `continuous_GU_apply` — `A ↦ A h₀` is continuous into `L²(ν; ℝᵐ)`.
* `SolutionS.bench_feedback` — the feedback form of the integrands of a solution in `𝒮`.
-/

open MeasureTheory Filter Matrix ProbabilityTheory MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.Stability APosteriori.WellPosedness.Stability
    MVFBSDEJ.WellPosedness.BrownianPoisson
  MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc

/-! ### Linear algebra of the benchmark -/

section Algebra

variable {n m : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar β₁ β₂ : ℝ}

/-- **The drift of `Y − P X` for the benchmark**, in coordinates: for a matrix `P`, states
`x ∈ ℝⁿ`, `y ∈ ℝᵐ` and a state mean `m`, with `b = ā G⁺G m − β₁ Gᵀ y` and
`f = β₂ G x + c̄ G m`,

`f_k + ∑_i ((β₁ P Gᵀ P − β₂ G)_{ki} x_i + P_{ki} b_i)
  = ∑_j (−β₁ P Gᵀ)_{kj} (y − P x)_j + c̄ (G m)_k + ā (P G⁺G m)_k`. -/
theorem bench_drift_apply (P : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ)
    (μX : EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    (β₂ • GX G (WithLp.toLp 2 x) + cbar • GX G μX).ofLp k
      + ∑ i, ((β₁ • (P * Gᵀ * P) - β₂ • G) k i * x i
        + P k i * (abar • kerPerpProj G μX
          - β₁ • ContinuousLinearMap.adjoint (GX G) (WithLp.toLp 2 y)).ofLp i)
      = ∑ j, (-β₁ • (P * Gᵀ)) k j * (y j - ∑ i, P j i * x i)
        + (cbar * (GX G μX).ofLp k + abar * (P *ᵥ (kerPerpProj G μX).ofLp) k) := by
  have hvec : β₂ • (G *ᵥ x) + cbar • (GX G μX).ofLp + (β₁ • (P * Gᵀ * P) - β₂ • G) *ᵥ x
      + P *ᵥ (abar • (kerPerpProj G μX).ofLp - β₁ • (Gᵀ *ᵥ y))
      = (-β₁ • (P * Gᵀ)) *ᵥ (y - P *ᵥ x)
        + (cbar • (GX G μX).ofLp + abar • (P *ᵥ (kerPerpProj G μX).ofLp)) := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.smul_mul]
    module
  have hk := congrFun hvec k
  rw [adjoint_GX_toLp]
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, GX_toLp,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.sum_add_distrib] at hk ⊢
  linear_combination hk

/-- **The feedback equation in `ℝᵐ`**: if `I + β₁ P Gᵀ` is invertible and
`z = P (σ − β₁ Gᵀ z)`, then `z = (I + β₁ P Gᵀ)⁻¹ P σ`. -/
theorem feedback_mulVec_eq {P : Matrix (Fin m) (Fin n) ℝ} (hu : IsUnit (1 + β₁ • (P * Gᵀ)))
    {z : Fin m → ℝ} {σ : Fin n → ℝ} (h : z = P *ᵥ (σ - β₁ • (Gᵀ *ᵥ z))) :
    z = ((1 + β₁ • (P * Gᵀ))⁻¹ * P) *ᵥ σ := by
  set M := 1 + β₁ • (P * Gᵀ)
  have h' : z = P *ᵥ σ - β₁ • (P *ᵥ (Gᵀ *ᵥ z)) := by
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
    exact h
  have h1 : M *ᵥ z = P *ᵥ σ := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    exact eq_sub_iff_add_eq.1 h'
  calc z = (M⁻¹ * M) *ᵥ z := by
        rw [Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).1 hu), Matrix.one_mulVec]
    _ = M⁻¹ *ᵥ (M *ᵥ z) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = M⁻¹ *ᵥ (P *ᵥ σ) := by rw [h1]
    _ = (M⁻¹ * P) *ᵥ σ := Matrix.mulVec_mulVec _ _ _

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}

/-- The action `A ↦ A h₀` of a matrix mark by mark on a fixed `h₀ ∈ L²(ν; ℝⁿ)` is continuous
in the matrix. -/
theorem continuous_GU_apply (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) :
    Continuous fun A : Matrix (Fin m) (Fin n) ℝ => GU A ν h₀ := by
  let Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.toEuclideanLin.toLinearMap
  have hΦ : Continuous Φ := Φ.continuous_of_finiteDimensional
  have hL : LipschitzWith ‖h₀‖₊
      fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) => L.compLp h₀ := by
    refine LipschitzWith.of_dist_le_mul fun L L' => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have e : L.compLp h₀ - L'.compLp h₀ = (L - L').compLp h₀ := by
      rw [sub_eq_iff_eq_add, ← ContinuousLinearMap.add_compLp, sub_add_cancel]
    rw [e, coe_nnnorm, mul_comm]
    exact ContinuousLinearMap.norm_compLp_le _ _
  exact hL.continuous.comp hΦ

/-- **The feedback equation in `L²(ν; ℝᵐ)`**: let `I + β₁ P Gᵀ` be invertible, `u` square
integrable, and let `g` represent `h₀ − β₁ Gᵀ u` and satisfy `u = P g` `ν`-almost everywhere.
Then the class of `u` is `(I + β₁ P Gᵀ)⁻¹ P h₀`, mark by mark. -/
theorem uLift_eq_GU_of_rep {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
    {P : Matrix (Fin m) (Fin n) ℝ} (hu : IsUnit (1 + β₁ • (P * Gᵀ))) {u : Fin m → E → ℝ}
    {g : Fin n → E → ℝ} (hm : ∀ k, MemLp (u k) 2 ν)
    (hrep : (fun e => (WithLp.toLp 2 fun i => g i e : EuclideanSpace ℝ (Fin n)))
      =ᵐ[ν] (h₀ - β₁ • ContinuousLinearMap.adjoint (GU G ν) (uLift ν fun e k => u k e) :
        Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
    (hU : ∀ k, ∀ᵐ e ∂ν, u k e - ∑ i, P k i * g i e = 0) :
    uLift ν (fun e k => u k e) = GU ((1 + β₁ • (P * Gᵀ))⁻¹ * P) ν h₀ := by
  have hm' : ∀ k, MemLp (fun e => (fun e k => u k e) e k) 2 ν := hm
  refine Lp.ext ?_
  filter_upwards [coeFn_uLift hm', coeFn_GU ((1 + β₁ • (P * Gᵀ))⁻¹ * P) ν h₀,
    coeFn_adjoint_GU_uLift G hm', Lp.coeFn_sub h₀
      (β₁ • ContinuousLinearMap.adjoint (GU G ν) (uLift ν fun e k => u k e)),
    Lp.coeFn_smul β₁ (ContinuousLinearMap.adjoint (GU G ν) (uLift ν fun e k => u k e)),
    hrep, ae_all_iff.2 hU] with e e1 e2 e3 e4 e5 e6 e7
  rw [e1, e2]
  have hg : (fun i => g i e) = (h₀ e).ofLp - β₁ • (Gᵀ *ᵥ fun k => u k e) := by
    have h := congrArg WithLp.ofLp e6
    rw [e4, Pi.sub_apply, e5, Pi.smul_apply, e3] at h
    simpa using h
  have hz : (fun k => u k e) = P *ᵥ ((h₀ e).ofLp - β₁ • (Gᵀ *ᵥ fun k => u k e)) := by
    rw [← hg]
    funext k
    exact sub_eq_zero.1 (e7 k)
  change (WithLp.toLp 2 fun k => u k e : EuclideanSpace ℝ (Fin m)) = _
  rw [feedback_mulVec_eq hu hz, ← GX_toLp, WithLp.toLp_ofLp]

end Algebra

/-! ### The Riccati solution on the horizon -/

section Riccati

variable {n m : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ T : ℝ}

/-- The entries of `P` satisfy the Riccati equation `P' = β₁ P Gᵀ P − β₂ G` within `[0, T]`. -/
theorem hasDerivWithinAt_benchP_apply (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (k : Fin m) (i : Fin n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun t => benchP G β₁ β₂ T t k i)
      ((β₁ • (benchP G β₁ β₂ T t * Gᵀ * benchP G β₁ β₂ T t) - β₂ • G) k i) (Set.Icc 0 T) t := by
  have h : HasDerivAt (fun t => benchP G β₁ β₂ T t k i)
      ((β₁ • (benchP G β₁ β₂ T t * Gᵀ * benchP G β₁ β₂ T t) - β₂ • G) k i) t :=
    hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_benchP (G := G) hβ₁ hβ₂ ht.2) k) i
  exact h.hasDerivWithinAt

open scoped Matrix.Norms.Elementwise in
/-- The entries of the derivative `β₁ P Gᵀ P − β₂ G` of `P` are continuous on `[0, T]`. -/
theorem continuousOn_benchP_deriv_apply (hβ₁ : 0 ≤ β₁) (k : Fin m) (i : Fin n) :
    ContinuousOn (fun t => (β₁ • (benchP G β₁ β₂ T t * Gᵀ * benchP G β₁ β₂ T t) - β₂ • G) k i)
      (Set.Icc 0 T) := by
  intro t ht
  have h : ContDiffAt ℝ 0
      (fun t => β₁ • (benchP G β₁ β₂ T t * Gᵀ * benchP G β₁ β₂ T t) - β₂ • G) t :=
    ((contDiffAt_matrix_mul (contDiffAt_matrix_mul
      (contDiffAt_benchP (G := G) (β₂ := β₂) hβ₁ ht.2) contDiffAt_const)
      (contDiffAt_benchP (G := G) (β₂ := β₂) hβ₁ ht.2)).const_smul β₁).sub contDiffAt_const
  exact ((continuous_apply i).continuousAt.comp
    ((continuous_apply k).continuousAt.comp h.continuousAt)).continuousWithinAt

/-- The entries of `S = P Gᵀ` are bounded on `[0, T]`, with one bound for all entries. -/
theorem exists_abs_benchS_apply_le (hβ₁ : 0 ≤ β₁) :
    ∃ B, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k j, |benchS G β₁ β₂ T s k j| ≤ B := by
  open scoped Matrix.Norms.Elementwise in
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := benchS G β₁ β₂ T)
    (s := Set.Icc 0 T) fun t ht => (contDiffAt_matrix_mul
      (contDiffAt_benchP (G := G) (β₂ := β₂) (N := 0) hβ₁ ht.2)
      contDiffAt_const).continuousAt.continuousWithinAt
  open scoped Matrix.Norms.Elementwise in
  exact ⟨B, fun s hs k j => (Matrix.norm_entry_le_entrywise_sup_norm _).trans (hB s hs)⟩

/-- The feedback gain `(I + β₁ S)⁻¹ P`, read at the time clamped to `[0, T]`, is continuous. -/
theorem continuous_benchGain_clampTime (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hT : 0 ≤ T) :
    Continuous fun s => (1 + β₁ • benchS G β₁ β₂ T (clampTime T s))⁻¹
      * benchP G β₁ β₂ T (clampTime T s) := by
  have h : ContinuousOn (fun t => (1 + β₁ • benchS G β₁ β₂ T t)⁻¹ * benchP G β₁ β₂ T t)
      (Set.Iic T) := by
    open scoped Matrix.Norms.Elementwise in
    exact fun t ht => (contDiffAt_matrix_mul
      (contDiffAt_inv_one_add_benchS (N := 0) (G := G) hβ₁ hβ₂ ht)
      (contDiffAt_benchP (G := G) (β₂ := β₂) hβ₁ ht)).continuousAt.continuousWithinAt
  exact h.comp_continuous (continuous_clampTime T) fun s => (clampTime_mem hT s).2

end Riccati

/-! ### The integrands of a solution -/

section Solution

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T : ℝ}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **The integrands of the linear benchmark are deterministic feedbacks.** For `β₁, β₂ ≥ 0`,
`T > 0`, a filtration with a cross witness and a solution `(X, Y, Z, U)` of the benchmark in the
class `𝒮`, with `P` the solution of the Riccati equation, `S = P Gᵀ` and
`A = (I + β₁ S)⁻¹ P`,

`Z_s(ω) = A(s) σ₀` and `U_s(ω) = A(s) h₀`

for almost every `(ω, s) ∈ Ω × [0, T]`, as elements of `ℝ^{m×d}` and of `L²(ν; ℝᵐ)`. -/
theorem SolutionS.bench_feedback (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hsol : SolutionS D ℱ hℱW hℱN T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀ X Y Z U γ)
    (𝒲 : D.CrossWitness ℱ) (hT : 0 < T) :
    (∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
      zMat Z p.1 p.2 = GZ ((1 + β₁ • benchS G β₁ β₂ T p.2)⁻¹ * benchP G β₁ β₂ T p.2) σ₀)
    ∧ ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
      uFib ν U p.1 p.2 = GU ((1 + β₁ • benchS G β₁ β₂ T p.2)⁻¹ * benchP G β₁ β₂ T p.2) ν h₀ := by
  classical
  obtain ⟨X', Y', -, -, hs⟩ := hsol.toPaperWeakSolution.exists_solves hT
  -- `V = Y − P X` solves the linear backward equation
  have hV := fun k => (hs.linearBSDEJ k).sub_sum_mul (fun i => hs.linearFSDEJ i) hT.le
    (q := fun i t => benchP G β₁ β₂ T t k i)
    (fun i t ht => hasDerivWithinAt_benchP_apply hβ₁ hβ₂ k i ht)
    (fun i => continuousOn_benchP_deriv_apply hβ₁ k i)
  obtain ⟨B, hB⟩ := exists_abs_benchS_apply_le (G := G) (β₂ := β₂) (T := T) hβ₁
  -- its terminal value is deterministic and its drift is affine, so its integrands vanish
  have hE := LinearBSDEJ.energy_eq_zero_of_affine hV 𝒲 hT (c := fun k =>
      Gbar * GX G (barycentre (lawP2 P fun ω' => WithLp.toLp 2 fun i => X' i T ω')) k) ?_
    (L := fun s => -β₁ • benchS G β₁ β₂ T s) (B := |β₁| * B)
    (κ := fun s k => cbar * GX G (tupleMean (lawP2 P (tupleAt ν X' Y' Z U s))).1 k
      + abar * (benchP G β₁ β₂ T s *ᵥ (kerPerpProj G
        (tupleMean (lawP2 P (tupleAt ν X' Y' Z U s))).1).ofLp) k) ?_ ?_
  · obtain ⟨hZ, hU⟩ := hE
    have hmem : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
        p.2 ∈ Set.Icc (0 : ℝ) T :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).2
        (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Icc)
    constructor
    · -- the Brownian integrand: `(I + β₁ S) Z = P σ₀`, column by column
      have hZ0 := ae_all_iff.2 fun k => ae_all_iff.2 fun j =>
        ae_eq_zero_of_energy_eq_zero ((hV k).Z_meas j) (hZ k j)
      filter_upwards [hZ0, hmem] with p hp hp2
      obtain ⟨ω, s⟩ := p
      simp only at hp hp2 ⊢
      have hcol : ∀ j, (fun k => Z k s ω j) = ((1 + β₁ • (benchP G β₁ β₂ T s * Gᵀ))⁻¹
          * benchP G β₁ β₂ T s) *ᵥ fun i => σ₀.ofLp (i, j) := fun j =>
        feedback_mulVec_eq (P := benchP G β₁ β₂ T s) (isUnit_one_add_benchS hβ₁ hβ₂ hp2.2)
          (funext fun k => by
            have h := sub_eq_zero.1 (hp k j)
            rw [clampTime_of_mem hp2] at h
            rw [h]
            simp only [diffusionProc_of_mem hp2, benchCoeffs, tupleAt, WithLp.ofLp_sub,
              WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              adjoint_GZ_toLp_apply]
            rfl)
      refine PiLp.ext fun q => ?_
      obtain ⟨k, j⟩ := q
      have hG := GZ_toLp_apply ((1 + β₁ • benchS G β₁ β₂ T s)⁻¹ * benchP G β₁ β₂ T s)
        σ₀.ofLp k j
      rw [WithLp.toLp_ofLp] at hG
      rw [hG]
      exact congrFun (hcol j) k
    · -- the jump integrand: `(I + β₁ S) U = P h₀` at almost every time, almost surely
      have hU0 := fun k => ae_ae_eq_zero_of_markedEnergy_eq_zero (hV k).U_meas (hU k)
      have hUm := ae_all_iff.2 fun k => ae_ae_memLp_of_markedEnergy_ne_top (ν := ν)
        (measurable_U_of_tuple hsol.toPaperWeakTuple k) (hsol.U_sq k)
      have key : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ᵐ ω ∂P,
          uFib ν U ω s = GU ((1 + β₁ • benchS G β₁ β₂ T (clampTime T s))⁻¹
            * benchP G β₁ β₂ T (clampTime T s)) ν h₀ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hsol.jump_rep,
          ae_ae_swap_of_ae_prod (ae_all_iff.2 hU0), hUm] with s hs hrep hU0s hUms
        filter_upwards [hrep, hU0s, ae_all_iff.2 hUms] with ω hω hU0ω hUmω
        rw [clampTime_of_mem hs]
        refine uLift_eq_GU_of_rep (P := benchP G β₁ β₂ T s)
          (isUnit_one_add_benchS hβ₁ hβ₂ hs.2) hUmω hω fun k => ?_
        filter_upwards [hU0ω k] with e he
        simpa only [clampTime_of_mem hs, jumpProc_of_mem hs] using he
      have hS : MeasurableSet {q : Ω × ℝ | uFib ν U q.1 q.2
          = GU ((1 + β₁ • benchS G β₁ β₂ T (clampTime T q.2))⁻¹
            * benchP G β₁ β₂ T (clampTime T q.2)) ν h₀} :=
        StronglyMeasurable.measurableSet_eq_fun
          (stronglyMeasurable_uFib_of_tuple hsol.toPaperWeakTuple)
          (((continuous_GU_apply h₀).comp (continuous_benchGain_clampTime hβ₁ hβ₂
            hT.le)).stronglyMeasurable.comp_measurable measurable_snd)
      have hprod := (Measure.ae_prod_iff_ae_ae hS).2 ((Measure.ae_ae_comm
        (p := fun s ω => uFib ν U ω s = GU ((1 + β₁ • benchS G β₁ β₂ T (clampTime T s))⁻¹
          * benchP G β₁ β₂ T (clampTime T s)) ν h₀) (hS.preimage measurable_swap)).1 key)
      filter_upwards [hprod, hmem] with q hq hq2
      rwa [clampTime_of_mem hq2] at hq
  · -- the terminal value `G X_T + Ḡ G 𝔟 − P(T) X_T` is deterministic
    intro k
    refine Eventually.of_forall fun ω => ?_
    simp only [terminalVal, benchCoeffs, benchP_terminal, WithLp.ofLp_add, WithLp.ofLp_smul,
      GX_toLp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    ring
  · intro s hs k j
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hB s hs k j) (abs_nonneg _)
  · -- the drift is `−β₁ S V + κ` on the horizon
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    refine Eventually.of_forall fun ω k => ?_
    rw [driverProc_of_mem hs]
    simp only [Set.indicator_of_mem hs, driftProc_of_mem hs, clampTime_of_mem hs]
    exact bench_drift_apply (benchP G β₁ β₂ T s) (fun i => X' i s ω) (fun j => Y' j s ω) _ k

end Solution

end APosteriori
