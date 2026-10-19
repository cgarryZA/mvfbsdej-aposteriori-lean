/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecBare
import Dissertation.Aposteriori.Spec.Examples

/-!
# The effectivity of an integrand-only perturbation of the linear benchmark

Remark 8.1 of the a-posteriori paper, for every perturbation of the integrands. Let `Θπ` be an
exact discrete solution of the linear benchmark of §8.1.1 with `G = 1` (so `m = n`), and let a
candidate `Θ` have the states and the martingale of `Θπ`, its integrands
`(Ẑᵢ, Ûᵢ) = (Zᵢ, Uᵢ) + (δZᵢ, δUᵢ)` being any square-integrable node-adapted perturbation. The
coefficients reading the integrands are `σ = σ₀ − β₁ z` and `h = h₀ − β₁ u`, and the law enters
the benchmark only through the state mean, so along `Θ`, with its own laws, the drift, the driver
and the terminal value are those along `Θπ`, and the forward integrand is shifted by
`−β₁ (δZ, δU)`. The residual paths are

`Cˣᵢ = β₁ ∑_{j ≤ i} Iⱼ(δZⱼ, δUⱼ)`, `Cʸᵢ = −∑_{j ≤ i} Iⱼ(δZⱼ, δUⱼ)`, `rˣ₀ = rʸ_T = 0`,

and the isometry and the orthogonality of the increments give, with
`A = ∑ᵢ τ E(|δZᵢ|²_F + ‖δUᵢ‖²_{L²(ν)})`,

`Dπ = A`, `Eπ = (1 + β₁²) A`.

## Main statements

* `GX_one`, `GZ_one`, `GU_one` — the actions of the identity coupling matrix are identities.
* `HVecTuple.Dpi_Epi_bench_one` — the two identities for a vector tuple following the benchmark.
* `HVecCand.Dpi_Epi_bench_one` — the two identities for a bare candidate, with the estimator of
  Definition 3.9 and the true error of Definition 3.10.
* `HVecCand.shiftZ`, `HVecCand.Dpi_Epi_bench_one_shiftZ` — a constant shift of the integrands,
  `Dπ = N τ ∑_c ‖ζ_c‖²`; `HVecCand.norm_brownianShift_sq`, `HVecCand.norm_jumpShift_sq` — in the
  Brownian channel `‖(w, 0)‖² = |w|²`, in the jump channel the constant-in-mark shift `r 1_E` of
  a finite intensity has `‖(0, r 1_E)‖² = r² ν(E)`.
-/

open MeasureTheory Filter WithLp Dissertation.OneStep Dissertation.Law Dissertation.WellPosedness
  Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec Dissertation.Aposteriori
open scoped Matrix

namespace Dissertation.CoupledFBSDEJ

/-! ### The identity coupling -/

section Identity

variable {n d : ℕ} {E : Type*} [MeasurableSpace E] (ν : Measure E)

theorem GX_one : GX (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [← toLp_ofLp 2 x, GX_toLp, Matrix.one_mulVec]
  rfl

theorem GZ_one : GZ (d := d) (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun z => ?_
  change toLp 2 (((1 : Matrix (Fin n) (Fin n) ℝ).kronecker (1 : Matrix (Fin d) (Fin d) ℝ))
    *ᵥ ofLp z) = z
  rw [show (1 : Matrix (Fin n) (Fin n) ℝ).kronecker (1 : Matrix (Fin d) (Fin d) ℝ) = 1 from
    Matrix.one_kronecker_one, Matrix.one_mulVec, toLp_ofLp 2 z]

theorem GU_one : GU (1 : Matrix (Fin n) (Fin n) ℝ) ν = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun u => Lp.ext ?_
  filter_upwards [coeFn_GU (1 : Matrix (Fin n) (Fin n) ℝ) ν u] with e he
  rw [he, GX_one]
  rfl

theorem adjoint_GZ_one : ContinuousLinearMap.adjoint (GZ (d := d) (1 : Matrix (Fin n) (Fin n) ℝ))
    = ContinuousLinearMap.id ℝ _ := by
  rw [adjoint_GZ, Matrix.transpose_one, GZ_one]

theorem adjoint_GU_one : ContinuousLinearMap.adjoint (GU (1 : Matrix (Fin n) (Fin n) ℝ) ν)
    = ContinuousLinearMap.id ℝ _ := by
  rw [adjoint_GU, Matrix.transpose_one, GU_one]

end Identity

/-! ### The benchmark coefficients -/

section Bench

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

/-- The drift of the benchmark reads the tuple through `y` and the law through the state mean. -/
theorem bench_b_congr (t : ℝ) {θ θ' : TupleH ν n m d} {μ μ' : P2 (TupleH ν n m d)}
    (hy : θ.2.1 = θ'.2.1) (hμ : (tupleMean μ).1 = (tupleMean μ').1) :
    (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).b t θ μ
      = (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).b t θ' μ' := by
  simp only [benchCoeffs, hy, hμ]

/-- The driver of the benchmark reads the tuple through `x` and the law through the state mean. -/
theorem bench_f_congr (t : ℝ) {θ θ' : TupleH ν n m d} {μ μ' : P2 (TupleH ν n m d)}
    (hx : θ.1 = θ'.1) (hμ : (tupleMean μ).1 = (tupleMean μ').1) :
    (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).f t θ μ
      = (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).f t θ' μ' := by
  simp only [benchCoeffs, hx, hμ]

/-- The diffusion of the benchmark with `G = 1` is `σ₀ − β₁ z`. -/
theorem bench_one_σ_sub (t : ℝ) (θ θ' : TupleH ν n n d) (μ μ' : P2 (TupleH ν n n d)) :
    (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ μ
      - (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ' μ'
      = (-β₁) • (θ.2.2.1 - θ'.2.2.1) := by
  simp only [benchCoeffs, adjoint_GZ_one, ContinuousLinearMap.id_apply]
  module

/-- The jump coefficient of the benchmark with `G = 1` is `h₀ − β₁ u`. -/
theorem bench_one_h_sub (t : ℝ) (θ θ' : TupleH ν n n d) (μ μ' : P2 (TupleH ν n n d)) :
    (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ μ
      - (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ' μ'
      = (-β₁) • (θ.2.2.2 - θ'.2.2.2) := by
  simp only [benchCoeffs, adjoint_GU_one, ContinuousLinearMap.id_apply]
  module

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Assumption 2.3, interior, at every time, for the benchmark, with any `L ≥ benchLip`. -/
theorem diagonalLipschitzHAt_bench {L : ℝ} (hL : benchLip (d := d) ν G abar cbar β₁ β₂ ≤ L)
    (t : ℝ) : DiagonalLipschitzHAt ℱ P t L (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) :=
  fun Θ Θ' _ _ _ _ => Eventually.of_forall fun ω =>
    (lipschitzCoefficients_bench t (Θ ω) (Θ' ω) _ _).trans
      (mul_le_mul_of_nonneg_right hL (add_nonneg (by unfold tupleNorm; positivity)
        (w2H_nonneg _ _)))

end Bench

/-! ### A constant shift of the integrands -/

section Shift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N n m : ℕ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : HGridDrivers μ N H}

namespace HVecCand

/-- The candidate `Θ` with the integrand of every backward coordinate `c` shifted by the
deterministic `ζ_c`, the states and the martingales unchanged. -/
noncomputable def shiftZ [IsFiniteMeasure μ] (Θ : HVecCand D n m) (ζ : Fin m → H) :
    HVecCand D n m where
  X := Θ.X
  Y := Θ.Y
  Z c i ω := Θ.Z c i ω + ζ c
  M := Θ.M
  memLp_X := Θ.memLp_X
  adapted_X := Θ.adapted_X
  memLp_Y := Θ.memLp_Y
  adapted_Y := Θ.adapted_Y
  memLp_Z c i := (Θ.memLp_Z c i).add (memLp_const _)
  adapted_Z c i := (Θ.adapted_Z c i).add stronglyMeasurable_const
  memLp_M := Θ.memLp_M
  adapted_M := Θ.adapted_M
  M_zero := Θ.M_zero
  M_mart := Θ.M_mart
  M_orth := Θ.M_orth

/-- The perturbation energy of a constant shift: `∑ᵢ τ ∑_c E‖ζ_c‖² = N τ ∑_c ‖ζ_c‖²`. -/
theorem sum_integral_norm_shiftZ_sub [IsProbabilityMeasure μ] (Θ : HVecCand D n m)
    (ζ : Fin m → H) :
    ∑ i, D.τ * ∑ c, ∫ ω, ‖(Θ.shiftZ ζ).Z c i ω - Θ.Z c i ω‖ ^ 2 ∂μ
      = N * D.τ * ∑ c, ‖ζ c‖ ^ 2 := by
  simp only [shiftZ, add_sub_cancel_left, integral_const, probReal_univ, one_smul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end HVecCand

end Shift

/-! ### Vector tuples with common states -/

section Tuple

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}

namespace HVecTuple

variable {Θ Θ' : HVecTuple D n m}

theorem xAt_ae_eq (hX : ∀ a k, (Θ.fwd a).X k =ᵐ[μ] (Θ'.fwd a).X k) (k : Fin (N + 1)) :
    Θ.xAt k =ᵐ[μ] Θ'.xAt k := by
  filter_upwards [ae_all_iff.mpr fun a => hX a k] with ω hω
  exact congrArg (toLp 2) (funext hω)

theorem yAt_ae_eq (hY : ∀ c k, (Θ.bwd c).Y k =ᵐ[μ] (Θ'.bwd c).Y k) (k : Fin (N + 1)) :
    Θ.yAt k =ᵐ[μ] Θ'.yAt k := by
  filter_upwards [ae_all_iff.mpr fun c => hY c k] with ω hω
  exact congrArg (toLp 2) (funext hω)

/-- Two tuples with almost surely equal forward states have the same state mean at every node. -/
theorem fst_tupleMean_nodeState (hX : ∀ a k, (Θ.fwd a).X k =ᵐ[μ] (Θ'.fwd a).X k) (i : Fin N) :
    (tupleMean (lawP2 μ (Θ.nodeState i))).1 = (tupleMean (lawP2 μ (Θ'.nodeState i))).1 := by
  rw [tupleMean_lawP2 (Θ.memLp_nodeState i), tupleMean_lawP2 (Θ'.memLp_nodeState i),
    fst_integral ((Θ.memLp_nodeState i).integrable one_le_two),
    fst_integral ((Θ'.memLp_nodeState i).integrable one_le_two)]
  exact integral_congr_ae (xAt_ae_eq hX i.castSucc)

variable {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ T : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

theorem evalB_bench_ae (hX : ∀ a k, (Θ.fwd a).X k =ᵐ[μ] (Θ'.fwd a).X k)
    (hY : ∀ c k, (Θ.bwd c).Y k =ᵐ[μ] (Θ'.bwd c).Y k) (i : Fin N) (a : Fin n) :
    Θ.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a
      =ᵐ[μ] Θ'.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a := by
  filter_upwards [yAt_ae_eq hY i.castSucc] with ω hω
  unfold evalB
  rw [bench_b_congr _ (θ' := Θ'.nodeState i ω) (μ' := lawP2 μ (Θ'.nodeState i)) hω
    (fst_tupleMean_nodeState hX i)]

theorem evalF_bench_ae (hX : ∀ a k, (Θ.fwd a).X k =ᵐ[μ] (Θ'.fwd a).X k) (i : Fin N) (c : Fin m) :
    Θ.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c
      =ᵐ[μ] Θ'.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c := by
  filter_upwards [xAt_ae_eq hX i.castSucc] with ω hω
  unfold evalF
  rw [bench_f_congr _ (θ' := Θ'.nodeState i ω) (μ' := lawP2 μ (Θ'.nodeState i)) hω
    (fst_tupleMean_nodeState hX i)]

theorem evalG_ae (C : Coeffs ν n m d) (hX : ∀ a k, (Θ.fwd a).X k =ᵐ[μ] (Θ'.fwd a).X k)
    (c : Fin m) : Θ.evalG C c =ᵐ[μ] Θ'.evalG C c := by
  filter_upwards [xAt_ae_eq hX (Fin.last N)] with ω hω
  unfold evalG
  rw [hω, lawP2_congr (xAt_ae_eq hX (Fin.last N))]

/-- Along the benchmark with `G = 1` the forward integrand of the coordinate `a` moves by
`−β₁` times the move of the integrand of the backward coordinate `a`. -/
theorem evalS_bench_one_sub {Θ Θ' : HVecTuple D n n} (i : Fin N) (a : Fin n) (ω : Ω) :
    Θ.evalS (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω
      - Θ'.evalS (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω
      = (-β₁) • ((Θ.bwd a).Z i ω - (Θ'.bwd a).Z i ω) := by
  unfold evalS
  rw [integrandCoordEquiv_sub, bench_one_σ_sub, bench_one_h_sub]
  have e : (toLp 2 ((-β₁) • ((Θ.nodeState i ω).2.2.1 - (Θ'.nodeState i ω).2.2.1),
      (-β₁) • ((Θ.nodeState i ω).2.2.2 - (Θ'.nodeState i ω).2.2.2)) :
        WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
      = (-β₁) • (Θ.zuAt i ω - Θ'.zuAt i ω) := by
    rfl
  rw [e, map_smul, map_sub, PiLp.smul_apply, PiLp.sub_apply, integrandCoordEquiv_zuAt,
    integrandCoordEquiv_zuAt]

/-! ### The residual paths of an integrand-only perturbation -/

section Residuals

variable {abar cbar Gbar β₁ β₂ T : ℝ} {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν} {Θ Θπ : HVecTuple D n n}

theorem dX_fwdTuple_eq_zero (hX : ∀ a k, (Θ.fwd a).X k =ᵐ[μ] (Θπ.fwd a).X k) (a : Fin n)
    (k : Fin (N + 1)) : (Θ.fwdTuple a).dX (Θπ.fwdTuple a) k = 0 := by
  change (Θ.fwdTuple a).Xv k - (Θπ.fwdTuple a).Xv k = 0
  rw [sub_eq_zero]
  exact MemLp.toLp_congr _ _ (hX a k)

theorem dY_bwdTuple_eq_zero (hY : ∀ c k, (Θ.bwd c).Y k =ᵐ[μ] (Θπ.bwd c).Y k) (c : Fin n)
    (k : Fin (N + 1)) : (Θ.bwdTuple c).dY (Θπ.bwdTuple c) k = 0 := by
  change (Θ.bwdTuple c).Yv k - (Θπ.bwdTuple c).Yv k = 0
  rw [sub_eq_zero]
  exact MemLp.toLp_congr _ _ (hY c k)

theorem dM_bwdTuple_eq_zero (hM : ∀ c k, (Θ.bwd c).M k =ᵐ[μ] (Θπ.bwd c).M k) (c : Fin n)
    (k : Fin (N + 1)) : (Θ.bwdTuple c).dM (Θπ.bwdTuple c) k = 0 := by
  change (Θ.bwdTuple c).Mv k - (Θπ.bwdTuple c).Mv k = 0
  rw [sub_eq_zero]
  exact MemLp.toLp_congr _ _ (hM c k)

variable
  (hf : Θ.Follows (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T)
  (hfπ : Θπ.Follows (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T)
include hf hfπ

theorem db_fwdTuple_eq_zero (hX : ∀ a k, (Θ.fwd a).X k =ᵐ[μ] (Θπ.fwd a).X k)
    (hY : ∀ c k, (Θ.bwd c).Y k =ᵐ[μ] (Θπ.bwd c).Y k) (a : Fin n) (j : Fin N) :
    (Θ.fwdTuple a).db (Θπ.fwdTuple a) j = 0 := by
  change (Θ.fwdTuple a).bv j - (Θπ.fwdTuple a).bv j = 0
  rw [sub_eq_zero]
  refine MemLp.toLp_congr _ _ ?_
  change (Θ.fwd a).b j =ᵐ[μ] (Θπ.fwd a).b j
  rw [hf.b j a, hfπ.b j a]
  exact evalB_bench_ae hX hY j a

theorem df_bwdTuple_eq_zero (hX : ∀ a k, (Θ.fwd a).X k =ᵐ[μ] (Θπ.fwd a).X k) (c : Fin n)
    (j : Fin N) : (Θ.bwdTuple c).df (Θπ.bwdTuple c) j = 0 := by
  change (Θ.bwdTuple c).fv j - (Θπ.bwdTuple c).fv j = 0
  rw [sub_eq_zero]
  refine MemLp.toLp_congr _ _ ?_
  change (Θ.bwd c).f j =ᵐ[μ] (Θπ.bwd c).f j
  rw [hf.f j c, hfπ.f j c]
  exact evalF_bench_ae hX j c

/-- The forward-integrand increment of the coordinate `a` moves by `−β₁` times the integrand
increment of the backward coordinate `a`. -/
theorem dsIncr_fwdTuple_eq (a : Fin n) (j : Fin N) :
    (Θ.fwdTuple a).dsIncr (Θπ.fwdTuple a) j = (-β₁) • (Θ.bwdTuple a).dzIncr (Θπ.bwdTuple a) j := by
  rw [HGridTuple.dsIncr_eq, HGridTuple.dzIncr_eq, ← map_smul, ← toLpMeas_smul]
  refine congrArg _ (toLpMeas_congr _ _ _ _ _ (Eventually.of_forall fun ω => ?_))
  change (Θ.fwd a).s j ω - (Θπ.fwd a).s j ω = (-β₁) • ((Θ.bwd a).Z j ω - (Θπ.bwd a).Z j ω)
  rw [hf.s j a, hfπ.s j a]
  exact evalS_bench_one_sub j a ω

theorem CX_fwdTuple_eq (hπ : Θπ.IsScheme) (hX : ∀ a k, (Θ.fwd a).X k =ᵐ[μ] (Θπ.fwd a).X k)
    (hY : ∀ c k, (Θ.bwd c).Y k =ᵐ[μ] (Θπ.bwd c).Y k) (a : Fin n) (i : Fin N) :
    (Θ.fwdTuple a).CX i = β₁ • cum ((Θ.bwdTuple a).dzIncr (Θπ.bwdTuple a)) i.succ := by
  have e : (fun j => D.τ • (Θ.fwdTuple a).db (Θπ.fwdTuple a) j
      + (Θ.fwdTuple a).dsIncr (Θπ.fwdTuple a) j)
      = fun j => (-β₁) • (Θ.bwdTuple a).dzIncr (Θπ.bwdTuple a) j :=
    funext fun j => by
      rw [db_fwdTuple_eq_zero hf hfπ hX hY, dsIncr_fwdTuple_eq hf hfπ, smul_zero, zero_add]
  rw [HGridTuple.CX_eq _ _ (hπ.fwdTuple a) i, dX_fwdTuple_eq_zero hX, dX_fwdTuple_eq_zero hX, e,
    cum_smul, sub_self, zero_sub, neg_smul, neg_neg]

theorem CY_bwdTuple_eq (hπ : Θπ.IsScheme) (hX : ∀ a k, (Θ.fwd a).X k =ᵐ[μ] (Θπ.fwd a).X k)
    (hY : ∀ c k, (Θ.bwd c).Y k =ᵐ[μ] (Θπ.bwd c).Y k)
    (hM : ∀ c k, (Θ.bwd c).M k =ᵐ[μ] (Θπ.bwd c).M k) (c : Fin n) (i : Fin N) :
    (Θ.bwdTuple c).CY i = (-1 : ℝ) • cum ((Θ.bwdTuple c).dzIncr (Θπ.bwdTuple c)) i.succ := by
  have e : (fun j => D.τ • (Θ.bwdTuple c).df (Θπ.bwdTuple c) j
      - (Θ.bwdTuple c).dzIncr (Θπ.bwdTuple c) j)
      = fun j => (-1 : ℝ) • (Θ.bwdTuple c).dzIncr (Θπ.bwdTuple c) j :=
    funext fun j => by rw [df_bwdTuple_eq_zero hf hfπ hX, smul_zero, zero_sub, neg_one_smul]
  rw [HGridTuple.CY_eq _ _ (hπ.bwdTuple c) i, dY_bwdTuple_eq_zero hY, dY_bwdTuple_eq_zero hY,
    dM_bwdTuple_eq_zero hM, e, cum_smul, sub_self, zero_add, sub_zero]

end Residuals

/-! ### The two identities -/

section Identities

variable {abar cbar Gbar β₁ β₂ T : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {Θ Θπ : HVecTuple D n n}

/-- The energy of the cumulative integrand increments of the backward coordinate `c`:
`‖∑_{j < k} Iⱼ δZ_{c,j}‖² = ∑_{j < k} τ E‖δZ_{c,j}‖²`. -/
theorem norm_cum_dzIncr_sq (c : Fin n) (k : Fin (N + 1)) :
    ‖cum ((Θ.bwdTuple c).dzIncr (Θπ.bwdTuple c)) k‖ ^ 2
      = cum (fun j => D.τ * (Θ.bwdTuple c).eδZ (Θπ.bwdTuple c) j) k := by
  rw [((Θ.bwdTuple c).isNodeMartingaleDifference_dzIncr (Θπ.bwdTuple c)).norm_cum_sq D.mono]
  simp only [HGridTuple.norm_dzIncr_sq]

/-- The maximum over the steps of `c ∑_{j ≤ i} Fⱼ`, for `F ≥ 0` and `c ≥ 0`, is `c ∑ⱼ Fⱼ`. -/
theorem sup'_mul_cum_succ [NeZero N] {F : Fin N → ℝ} (hF : ∀ j, 0 ≤ F j) {c : ℝ}
    (hc : 0 ≤ c) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N => c * cum F i.succ) = c * ∑ j, F j := by
  refine le_antisymm
    (Finset.sup'_le _ _ fun i _ => mul_le_mul_of_nonneg_left (cum_le_sum hF _) hc) ?_
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  refine Finset.le_sup'_of_le _ (Finset.mem_univ (Fin.last N')) ?_
  rw [Fin.succ_last, cum_last]

/-- **Remark 8.1 for a vector tuple.** Let `Θπ` solve the scheme of the linear benchmark with
`G = 1`, and let `Θ`, following the benchmark along its own states and laws, have the forward and
backward states and the martingale of `Θπ` almost surely. Then
`Dπ = A` and `Eπ = (1 + β₁²) A` with `A = ∑ᵢ τ ∑_c E‖δZ_{c,i}‖²`. -/
theorem Dpi_Epi_bench_one [NeZero N] (hπ : Θπ.IsScheme)
    (hfπ : Θπ.Follows (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    (hf : Θ.Follows (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    (hX : ∀ a k, (Θ.fwd a).X k =ᵐ[μ] (Θπ.fwd a).X k)
    (hY : ∀ c k, (Θ.bwd c).Y k =ᵐ[μ] (Θπ.bwd c).Y k)
    (hM : ∀ c k, (Θ.bwd c).M k =ᵐ[μ] (Θπ.bwd c).M k) :
    (Θ.apostOf Θπ).Dpi = ∑ i, D.τ * Θ.eZU Θπ i
      ∧ (Θ.apostOf Θπ).Epi = (1 + β₁ ^ 2) * ∑ i, D.τ * Θ.eZU Θπ i := by
  have hF : ∀ j, 0 ≤ D.τ * Θ.eZU Θπ j := fun j => mul_nonneg D.τ_nonneg (Θ.eZU_nonneg Θπ j)
  have hS : ∀ k : Fin (N + 1), ∑ c, cum (fun j => D.τ * (Θ.bwdTuple c).eδZ (Θπ.bwdTuple c) j) k
      = cum (fun j => D.τ * Θ.eZU Θπ j) k := fun k => by
    simp only [cum, eZU, Finset.mul_sum]
    exact Finset.sum_comm
  refine ⟨?_, ?_⟩
  · have hXe : Θ.eX Θπ = fun _ => 0 := funext fun k => by
      simp [eX, dX_fwdTuple_eq_zero hX]
    have hYe : Θ.eY Θπ = fun _ => 0 := funext fun k => by
      simp [eY, dY_bwdTuple_eq_zero hY]
    have hMe : Θ.eMN Θπ = 0 := by simp [eMN, dM_bwdTuple_eq_zero hM]
    change Finset.univ.sup' Finset.univ_nonempty (Θ.eX Θπ)
        + Finset.univ.sup' Finset.univ_nonempty (Θ.eY Θπ)
        + (∑ i, D.τ * (Θ.eZ Θπ i + Θ.eU Θπ i)) + Θ.eMN Θπ = _
    simp only [hXe, hYe, hMe, Finset.sup'_const, eZ_add_eU, zero_add, add_zero]
  · have hr0 : ∀ a, (Θ.fwdTuple a).rX0 (Θπ.fwdTuple a) = 0 := fun a =>
      dX_fwdTuple_eq_zero hX a 0
    have hrT : ∀ c, (Θ.bwdTuple c).rYT = 0 := fun c => by
      change (Θ.bwdTuple c).Yv (Fin.last N) - (Θ.bwdTuple c).gv = 0
      rw [sub_eq_zero]
      refine MemLp.toLp_congr _ _ ?_
      change (Θ.bwd c).Y (Fin.last N) =ᵐ[μ] (Θ.bwd c).g
      rw [hf.g c]
      filter_upwards [hY c (Fin.last N), (hπ.bwd c).terminal, evalG_ae _ hX c] with ω h1 h2 h3
      rw [h3, ← hfπ.g c]
      exact h1.trans h2
    have hCX : ∀ i, ∑ a, ‖(Θ.fwdTuple a).CX i‖ ^ 2
        = β₁ ^ 2 * cum (fun j => D.τ * Θ.eZU Θπ j) i.succ := fun i => by
      simp only [CX_fwdTuple_eq hf hfπ hπ hX hY, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        norm_cum_dzIncr_sq, ← Finset.mul_sum, hS]
    have hCY : ∀ i, ∑ c, ‖(Θ.bwdTuple c).CY i‖ ^ 2
        = 1 * cum (fun j => D.τ * Θ.eZU Θπ j) i.succ := fun i => by
      simp only [CY_bwdTuple_eq hf hfπ hπ hX hY hM, norm_smul, norm_neg, norm_one, one_mul,
        norm_cum_dzIncr_sq, hS]
    change ∑ a, ‖(Θ.fwdTuple a).rX0 (Θπ.fwdTuple a)‖ ^ 2 + ∑ c, ‖(Θ.bwdTuple c).rYT‖ ^ 2
        + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ‖(Θ.fwdTuple a).CX i‖ ^ 2)
        + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ‖(Θ.bwdTuple c).CY i‖ ^ 2) = _
    simp only [hr0, hrT, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add, hCX, hCY]
    rw [sup'_mul_cum_succ hF (sq_nonneg β₁), sup'_mul_cum_succ hF zero_le_one]
    ring

end Identities

end HVecTuple

namespace HVecCand

variable {abar cbar Gbar β₁ β₂ T : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {ℱ : Filtration ℝ mΩ}

/-- **Remark 8.1 for every integrand-only perturbation.** On drivers whose node σ-algebras lie
in the filtration `ℱ` at the nodes of the grid `t_i = i T / N`, `T ≥ 0`, let `Θπ` solve the scheme
of the linear benchmark of §8.1.1 with `G = 1`, follow its coefficients and start from `ξ₀`, and
let the bare candidate `Θ` have the forward and backward states and the martingale of `Θπ` almost
surely, its integrands being arbitrary. Then the true error of Definition 3.10 and the estimator
of Definition 3.9, with the coefficients read along the candidate and its own laws, are

`Dπ = A`, `Eπ = (1 + β₁²) A`, `A = ∑ᵢ τ ∑_c E‖δZ_{c,i}‖²`,

`‖δZ_{c,i}‖² = |δZ_{c·,i}|² + ‖δU_{c,i}‖²_{L²(ν)}` at a Lévy driver. -/
theorem Dpi_Epi_bench_one [NeZero N] (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)
    {Θπ : HVecTuple D n n} (hπ : Θπ.IsScheme)
    (hfπ : Θπ.Follows (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[μ] ξ₀ a) (Θ : HVecCand D n n)
    (hX : ∀ a k, Θ.X a k =ᵐ[μ] (Θπ.fwd a).X k) (hY : ∀ c k, Θ.Y c k =ᵐ[μ] (Θπ.bwd c).Y k)
    (hM : ∀ c k, Θ.M c k =ᵐ[μ] (Θπ.bwd c).M k) :
    Θ.Dpi Θπ.cand = ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂μ
      ∧ Θ.Epi (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T ξ₀
        = (1 + β₁ ^ 2) * ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂μ := by
  have hJ := Aposteriori.Spec.jointBorel_bench (ν := ν) (G := (1 : Matrix (Fin n) (Fin n) ℝ))
    (abar := abar) (cbar := cbar) (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) T
  have hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i)
      (max (benchLip (d := d) ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar β₁ β₂)
        (benchLipT (1 : Matrix (Fin n) (Fin n) ℝ) Gbar))
      (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) :=
    fun i _ => diagonalLipschitzHAt_bench (le_max_left _ _) _
  have hLT : TerminalLipschitz ℱ μ T
      (max (benchLip (d := d) ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar β₁ β₂)
        (benchLipT (1 : Matrix (Fin n) (Fin n) ℝ) Gbar))
      (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀).g :=
    terminalLipschitz_bench (le_max_right _ _)
  obtain ⟨hDpi, hEpi⟩ := HVecTuple.Dpi_Epi_bench_one (Θ := Θ.follower hT hJ hD hL hLT) hπ hfπ
    (Θ.follows_follower hT hJ hD hL hLT) hX hY hM
  refine ⟨?_, ?_⟩
  · rw [← Θ.cand_follower hT hJ hD hL hLT, ← HVecTuple.Dpi_apostOf, hDpi]
    rfl
  · rw [← Θ.Epi_apostOf_follower hT hJ hD hL hLT Θπ hξ, hEpi]
    rfl

/-- **Remark 8.1 for a constant shift of the integrands**: shifting the integrands of an exact
solution of the linear benchmark with `G = 1` by deterministic `ζ_c` gives
`Dπ = N τ ∑_c ‖ζ_c‖²` and `Eπ = (1 + β₁²) Dπ`. -/
theorem Dpi_Epi_bench_one_shiftZ [NeZero N] (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)
    {Θπ : HVecTuple D n n} (hπ : Θπ.IsScheme)
    (hfπ : Θπ.Follows (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[μ] ξ₀ a)
    (ζ : Fin n → WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)) :
    (Θπ.cand.shiftZ ζ).Dpi Θπ.cand = N * D.τ * ∑ c, ‖ζ c‖ ^ 2
      ∧ (Θπ.cand.shiftZ ζ).Epi
          (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T ξ₀
        = (1 + β₁ ^ 2) * (N * D.τ * ∑ c, ‖ζ c‖ ^ 2) := by
  have e : ∑ i, D.τ * ∑ c, ∫ ω, ‖(Θπ.cand.shiftZ ζ).Z c i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂μ
      = N * D.τ * ∑ c, ‖ζ c‖ ^ 2 :=
    Θπ.cand.sum_integral_norm_shiftZ_sub ζ
  obtain ⟨h1, h2⟩ := Dpi_Epi_bench_one hT hD hπ hfπ hξ (Θπ.cand.shiftZ ζ)
    (fun _ _ => EventuallyEq.rfl) (fun _ _ => EventuallyEq.rfl) (fun _ _ => EventuallyEq.rfl)
  exact ⟨h1.trans e, h2.trans (by rw [e])⟩

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- A shift in the Brownian channel: `‖(w, 0)‖² = |w|²`. -/
theorem norm_brownianShift_sq (w : EuclideanSpace ℝ (Fin d)) :
    ‖(toLp 2 (w, 0) : WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- A constant-in-mark shift in the jump channel of a finite intensity:
`‖(0, r 1_E)‖² = r² ν(E)`. -/
theorem norm_jumpShift_sq [IsFiniteMeasure ν] (r : ℝ) :
    ‖(toLp 2 (0, indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν Set.univ) r) :
        WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))‖ ^ 2
      = r ^ 2 * (ν Set.univ).toReal := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [toLp_fst, toLp_snd, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, mul_pow, Real.norm_eq_abs,
    sq_abs, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg,
    measureReal_def]

end HVecCand

end Tuple

end Dissertation.CoupledFBSDEJ
