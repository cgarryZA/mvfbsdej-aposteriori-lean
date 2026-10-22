/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.MModeAffine
import APosteriori.IntegrandEffectivity

/-!
# The centred linear benchmark has no offset

§6.1.1 of the a-posteriori paper: an exact discrete solution of the linear benchmark is
`Yᵢ = Pᵢ Xᵢ + pᵢ`, with `pᵢ ≡ 0` for the centred benchmark.

The increments of the scheme and of the orthogonal martingale have mean zero, so the means
`x̄ₖ = 𝔼Xₖ`, `ȳₖ = 𝔼Yₖ` of an exact solution of the benchmark solve

`x̄_{i+1} = x̄ᵢ + τ (ā G⁺G x̄ᵢ − β₁ Gᵀ ȳᵢ)`, `ȳ_{i+1} = ȳᵢ − τ (β₂ + c̄) G x̄ᵢ`,
`ȳ_N = (1 + Ḡ) G x̄_N`.

The benchmark is affine in the state and in its mean, so shifting the states of an exact solution
by its own means, `(X + x̄, Y + ȳ)` with the integrands and the martingale unchanged, gives a
tuple that solves the scheme and follows the benchmark along its own laws (whose state mean is
`2 x̄`), started from `X₀ + 𝔼X₀`. For a centred initial datum that is `X₀`, so when exact
solutions are determined by their initial datum the shift is the solution itself: `x̄ = ȳ = 0`.
Taking expectations in `Yₖ = Pₖ Xₖ + pₖ` then gives `pₖ = 0`.

## Main statements

* `HVecTuple.shift` — a tuple with its states and coefficient values shifted by deterministic
  sequences; `HForwardData.IsScheme.shift`, `HBackwardData.IsScheme.shift` — when it solves the
  scheme.
* `integral_incrFun_eq_zero`, `HBackwardData.integral_dM_eq_zero` — the increments have mean zero.
* `HVecTuple.integral_X_succ_of_benchCoeffs`, `HVecTuple.integral_Y_succ_of_benchCoeffs`,
  `HVecTuple.integral_Y_last_of_benchCoeffs` — the mean system of an exact solution.
* `HVecTuple.isScheme_shiftMean`, `HVecTuple.follows_shiftMean` — the shift by the means is an
  exact solution.
* `HVecTuple.Y_ae_eq_riccatiMat_of_centred` — for a centred initial datum, among exact solutions
  determined by their initial datum, `Yₖ = Pₖ Xₖ` at every node.
-/

open MeasureTheory Filter Matrix WithLp APosteriori.OneStep MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
            APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### Shifts -/

section Shift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {N n m : ℕ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : HGridDrivers μ N H}

/-- The forward half `F` with its state shifted by the deterministic sequence `x` and its drift by
the deterministic sequence `db`, the integrand unchanged. -/
noncomputable def HForwardData.shift (F : HForwardData D) (x : Fin (N + 1) → ℝ) (db : Fin N → ℝ) :
    HForwardData D where
  X k ω := F.X k ω + x k
  b i ω := F.b i ω + db i
  s := F.s
  memLp_X k := (F.memLp_X k).add (memLp_const _)
  adapted_X k := (F.adapted_X k).add stronglyMeasurable_const
  memLp_b i := (F.memLp_b i).add (memLp_const _)
  adapted_b i := (F.adapted_b i).add stronglyMeasurable_const
  memLp_s := F.memLp_s
  adapted_s := F.adapted_s

/-- The backward half `B` with its state shifted by the deterministic sequence `y`, its driver by
`df` and its terminal value by `dg`, the integrand and the martingale unchanged. -/
noncomputable def HBackwardData.shift (B : HBackwardData D) (y : Fin (N + 1) → ℝ) (df : Fin N → ℝ)
    (dg : ℝ) : HBackwardData D where
  Y k ω := B.Y k ω + y k
  Z := B.Z
  M := B.M
  f i ω := B.f i ω + df i
  g ω := B.g ω + dg
  memLp_Y k := (B.memLp_Y k).add (memLp_const _)
  adapted_Y k := (B.adapted_Y k).add stronglyMeasurable_const
  memLp_Z := B.memLp_Z
  adapted_Z := B.adapted_Z
  memLp_M := B.memLp_M
  adapted_M := B.adapted_M
  memLp_f i := (B.memLp_f i).add (memLp_const _)
  adapted_f i := (B.adapted_f i).add stronglyMeasurable_const
  memLp_g := B.memLp_g.add (memLp_const _)
  adapted_g := B.adapted_g.add stronglyMeasurable_const
  M_zero := B.M_zero
  M_mart := B.M_mart
  M_orth := B.M_orth

/-- A shift of a forward half solving the forward relation solves it when the shifts satisfy
`x_{i+1} = xᵢ + τ dbᵢ`. -/
theorem HForwardData.IsScheme.shift {F : HForwardData D} (hF : F.IsScheme)
    {x : Fin (N + 1) → ℝ} {db : Fin N → ℝ} (h : ∀ i : Fin N, x i.succ = x i.castSucc + D.τ * db i) :
    (F.shift x db).IsScheme := fun i => by
  filter_upwards [hF i] with ω hω
  change F.X i.succ ω + x i.succ = F.X i.castSucc ω + x i.castSucc + D.τ * (F.b i ω + db i)
    + (D.step i).incrFun (F.sv i) ω
  rw [hω, h i]
  ring

/-- A shift of a backward half solving the backward relation solves it when the shifts satisfy
`y_{i+1} = yᵢ − τ dfᵢ` and `y_N = dg`. -/
theorem HBackwardData.IsScheme.shift {B : HBackwardData D} (hB : B.IsScheme)
    {y : Fin (N + 1) → ℝ} {df : Fin N → ℝ} {dg : ℝ}
    (h : ∀ i : Fin N, y i.succ = y i.castSucc - D.τ * df i) (hN : y (Fin.last N) = dg) :
    (B.shift y df dg).IsScheme where
  backward i := by
    filter_upwards [hB.backward i] with ω hω
    change B.Y i.succ ω + y i.succ = B.Y i.castSucc ω + y i.castSucc - D.τ * (B.f i ω + df i)
      + (D.step i).incrFun (B.Zv i) ω + (B.M i.succ ω - B.M i.castSucc ω)
    rw [hω, h i]
    ring
  terminal := by
    filter_upwards [hB.terminal] with ω hω
    change B.Y (Fin.last N) ω + y (Fin.last N) = B.g ω + dg
    rw [hω, hN]

/-- The vector tuple with every forward and backward coordinate shifted. -/
noncomputable def HVecTuple.shift (Θ : HVecTuple D n m) (x : Fin n → Fin (N + 1) → ℝ)
    (db : Fin n → Fin N → ℝ) (y : Fin m → Fin (N + 1) → ℝ) (df : Fin m → Fin N → ℝ)
    (dg : Fin m → ℝ) : HVecTuple D n m where
  fwd a := (Θ.fwd a).shift (x a) (db a)
  bwd c := (Θ.bwd c).shift (y c) (df c) (dg c)

end Shift

/-! ### Means -/

section Means

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : HGridDrivers μ N H}

/-- **The increments have mean zero**: `𝔼 Iᵢ U = 0`. -/
theorem integral_incrFun_eq_zero (i : Fin N) (U : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ) :
    ∫ ω, (D.step i).incrFun U ω ∂μ = 0 := by
  have h := (D.step i).inner_toLp_I_eq_zero U (memLp_const (1 : ℝ)) stronglyMeasurable_const
  rw [L2.inner_def] at h
  rw [← integral_congr_ae ((D.step i).coeFn_I_ae_eq_incrFun U), ← h]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_const (1 : ℝ) (μ := μ)).coeFn_toLp] with ω hω
  rw [hω]
  simp

/-- **The martingale increments have mean zero**. -/
theorem HBackwardData.integral_dM_eq_zero (B : HBackwardData D) (i : Fin N) :
    ∫ ω, (B.M i.succ ω - B.M i.castSucc ω) ∂μ = 0 := by
  rw [← integral_condExp (D.le_ambient i.castSucc)]
  refine (integral_congr_ae (B.M_mart i)).trans ?_
  simp

/-- The mean of a forward half solving the forward relation: `𝔼X_{i+1} = 𝔼Xᵢ + τ 𝔼bᵢ`. -/
theorem HForwardData.integral_X_succ {F : HForwardData D} (hF : F.IsScheme) (i : Fin N) :
    ∫ ω, F.X i.succ ω ∂μ = ∫ ω, F.X i.castSucc ω ∂μ + D.τ * ∫ ω, F.b i ω ∂μ := by
  have hX : Integrable (F.X i.castSucc) μ := (F.memLp_X _).integrable one_le_two
  have hb : Integrable (fun ω => D.τ * F.b i ω) μ :=
    ((F.memLp_b i).integrable one_le_two).const_mul _
  have h1 : Integrable (fun ω => F.X i.castSucc ω + D.τ * F.b i ω) μ := hX.add hb
  have h2 : Integrable ((D.step i).incrFun (F.sv i)) μ :=
    ((D.step i).memLp_incrFun _).integrable one_le_two
  rw [integral_congr_ae (hF i), integral_add h1 h2, integral_incrFun_eq_zero, add_zero,
    integral_add hX hb, integral_const_mul]

/-- The mean of a backward half solving the backward relation: `𝔼Y_{i+1} = 𝔼Yᵢ − τ 𝔼fᵢ`. -/
theorem HBackwardData.integral_Y_succ {B : HBackwardData D} (hB : B.IsScheme) (i : Fin N) :
    ∫ ω, B.Y i.succ ω ∂μ = ∫ ω, B.Y i.castSucc ω ∂μ - D.τ * ∫ ω, B.f i ω ∂μ := by
  have hY : Integrable (B.Y i.castSucc) μ := (B.memLp_Y _).integrable one_le_two
  have hf : Integrable (fun ω => D.τ * B.f i ω) μ :=
    ((B.memLp_f i).integrable one_le_two).const_mul _
  have h1 : Integrable (fun ω => B.Y i.castSucc ω - D.τ * B.f i ω) μ := hY.sub hf
  have h2 : Integrable ((D.step i).incrFun (B.Zv i)) μ :=
    ((D.step i).memLp_incrFun _).integrable one_le_two
  have h3 : Integrable (fun ω => B.M i.succ ω - B.M i.castSucc ω) μ :=
    ((B.memLp_M _).integrable one_le_two).sub ((B.memLp_M _).integrable one_le_two)
  have h12 : Integrable
      (fun ω => B.Y i.castSucc ω - D.τ * B.f i ω + (D.step i).incrFun (B.Zv i) ω) μ := h1.add h2
  rw [integral_congr_ae (hB.backward i), integral_add h12 h3, B.integral_dM_eq_zero i, add_zero,
    integral_add h1 h2, integral_incrFun_eq_zero, add_zero, integral_sub hY hf,
    integral_const_mul]

end Means

/-! ### The benchmark -/

section Bench

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n m : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν} {T : ℝ}

namespace HVecTuple
open MVFBSDEJ APosteriori

variable (Θ : HVecTuple D n m)

/-- The forward mean `x̄ₖ = 𝔼Xₖ ∈ ℝⁿ`. -/
noncomputable def xMean (k : Fin (N + 1)) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun a => ∫ ω, (Θ.fwd a).X k ω ∂μ

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The mean of the forward state is the forward mean. -/
theorem integral_xAt (k : Fin (N + 1)) : ∫ ω, Θ.xAt k ω ∂μ = Θ.xMean k := by
  refine PiLp.ext fun a => ?_
  have h := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm
    ((Θ.memLp_xAt k).integrable one_le_two)
  simpa [xMean] using h.symm

/-- The state mean of the law of the node state is the forward mean. -/
theorem fst_tupleMean_nodeState_eq_xMean (i : Fin N) :
    (tupleMean (lawP2 μ (Θ.nodeState i))).1 = Θ.xMean i.castSucc := by
  rw [tupleMean_lawP2 (Θ.memLp_nodeState i),
    fst_integral ((Θ.memLp_nodeState i).integrable one_le_two)]
  exact Θ.integral_xAt i.castSucc

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The barycentre of the law of the forward state is the forward mean. -/
theorem barycentre_xAt (k : Fin (N + 1)) : barycentre (lawP2 μ (Θ.xAt k)) = Θ.xMean k := by
  rw [barycentre_lawP2 (Θ.memLp_xAt k)]
  exact Θ.integral_xAt k

variable {Θ}

/-- **The forward mean equation of the benchmark**:
`x̄_{i+1} = x̄ᵢ + τ (ā (G⁺G x̄ᵢ) − β₁ Gᵀ ȳᵢ)`, coordinatewise. -/
theorem integral_X_succ_of_benchCoeffs (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T) (i : Fin N) (a : Fin n) :
    ∫ ω, (Θ.fwd a).X i.succ ω ∂μ = ∫ ω, (Θ.fwd a).X i.castSucc ω ∂μ
      + D.τ * (abar * kerPerpProj G (Θ.xMean i.castSucc) a
        - β₁ * ∑ c, G c a * ∫ ω, (Θ.bwd c).Y i.castSucc ω ∂μ) := by
  rw [HForwardData.integral_X_succ (hs.fwd a) i, hf.b i a]
  congr 2
  simp_rw [evalB_benchCoeffs, fst_tupleMean_nodeState_eq_xMean]
  have hY : ∀ c, Integrable ((Θ.bwd c).Y i.castSucc) μ := fun c =>
    ((Θ.bwd c).memLp_Y _).integrable one_le_two
  have hsum : Integrable (fun ω => ∑ c, G c a * (Θ.bwd c).Y i.castSucc ω) μ :=
    integrable_finsetSum _ fun c _ => (hY c).const_mul _
  rw [integral_sub (integrable_const _) (hsum.const_mul β₁), integral_const, integral_const_mul,
    integral_finsetSum _ fun c _ => (hY c).const_mul _]
  simp [integral_const_mul]

/-- **The backward mean equation of the benchmark**:
`ȳ_{i+1} = ȳᵢ − τ (β₂ + c̄) G x̄ᵢ`, coordinatewise. -/
theorem integral_Y_succ_of_benchCoeffs (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T) (i : Fin N) (c : Fin m) :
    ∫ ω, (Θ.bwd c).Y i.succ ω ∂μ = ∫ ω, (Θ.bwd c).Y i.castSucc ω ∂μ
      - D.τ * ((β₂ + cbar) * ∑ a, G c a * ∫ ω, (Θ.fwd a).X i.castSucc ω ∂μ) := by
  rw [HBackwardData.integral_Y_succ ((hs.bwd c)) i, hf.f i c]
  congr 2
  simp_rw [evalF_benchCoeffs, fst_tupleMean_nodeState_eq_xMean, GX_apply]
  have hX : ∀ a, Integrable ((Θ.fwd a).X i.castSucc) μ := fun a =>
    ((Θ.fwd a).memLp_X _).integrable one_le_two
  have hsum : Integrable (fun ω => ∑ a, G c a * (Θ.fwd a).X i.castSucc ω) μ :=
    integrable_finsetSum _ fun a _ => (hX a).const_mul _
  rw [integral_add (hsum.const_mul β₂) (integrable_const _), integral_const_mul,
    integral_finsetSum _ fun a _ => (hX a).const_mul _]
  simp only [integral_const_mul, integral_const, xMean, PiLp.toLp_apply, probReal_univ, one_smul]
  ring

/-- **The terminal mean equation of the benchmark**: `ȳ_N = (1 + Ḡ) G x̄_N`, coordinatewise. -/
theorem integral_Y_last_of_benchCoeffs (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T) (c : Fin m) :
    ∫ ω, (Θ.bwd c).Y (Fin.last N) ω ∂μ
      = (1 + Gbar) * ∑ a, G c a * ∫ ω, (Θ.fwd a).X (Fin.last N) ω ∂μ := by
  rw [integral_congr_ae (hs.bwd c).terminal, hf.g c]
  simp_rw [evalG_benchCoeffs, barycentre_xAt, GX_apply]
  have hX : ∀ a, Integrable ((Θ.fwd a).X (Fin.last N)) μ := fun a =>
    ((Θ.fwd a).memLp_X _).integrable one_le_two
  have hsum : Integrable (fun ω => ∑ a, G c a * (Θ.fwd a).X (Fin.last N) ω) μ :=
    integrable_finsetSum _ fun a _ => (hX a).const_mul _
  rw [integral_add hsum (integrable_const _), integral_finsetSum _ fun a _ => (hX a).const_mul _]
  simp only [integral_const_mul, integral_const, xMean, PiLp.toLp_apply, probReal_univ, one_smul]
  ring

variable (G abar cbar Gbar β₁ β₂) in
/-- **The shift of a tuple by its own means**: the states `(X + x̄, Y + ȳ)`, the drift shifted by
`ā G⁺G x̄ − β₁ Gᵀ ȳ`, the driver by `(β₂ + c̄) G x̄` and the terminal value by `(1 + Ḡ) G x̄_N`, the
integrands and the martingales unchanged. -/
noncomputable def shiftMean (Θ : HVecTuple D n m) : HVecTuple D n m :=
  Θ.shift (fun a k => ∫ ω, (Θ.fwd a).X k ω ∂μ)
    (fun a i => abar * kerPerpProj G (Θ.xMean i.castSucc) a
      - β₁ * ∑ c, G c a * ∫ ω, (Θ.bwd c).Y i.castSucc ω ∂μ)
    (fun c k => ∫ ω, (Θ.bwd c).Y k ω ∂μ)
    (fun c i => (β₂ + cbar) * ∑ a, G c a * ∫ ω, (Θ.fwd a).X i.castSucc ω ∂μ)
    (fun c => (1 + Gbar) * ∑ a, G c a * ∫ ω, (Θ.fwd a).X (Fin.last N) ω ∂μ)

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The forward mean of the shift by the means is twice the forward mean. -/
theorem xMean_shiftMean (k : Fin (N + 1)) :
    (Θ.shiftMean G abar cbar Gbar β₁ β₂).xMean k = Θ.xMean k + Θ.xMean k := by
  refine PiLp.ext fun a => ?_
  change ∫ ω, ((Θ.fwd a).X k ω + ∫ ω, (Θ.fwd a).X k ω ∂μ) ∂μ = _
  rw [integral_add (((Θ.fwd a).memLp_X k).integrable one_le_two) (integrable_const _),
    integral_const]
  simp [xMean]

/-- **The shift by the means solves the scheme**. -/
theorem isScheme_shiftMean (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T) :
    (Θ.shiftMean G abar cbar Gbar β₁ β₂).IsScheme where
  fwd a := (hs.fwd a).shift fun i => integral_X_succ_of_benchCoeffs hs hf i a
  bwd c := (hs.bwd c).shift (fun i => integral_Y_succ_of_benchCoeffs hs hf i c)
    (integral_Y_last_of_benchCoeffs hs hf c)

/-- **The shift by the means follows the benchmark**, along its own laws. -/
theorem follows_shiftMean (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T) :
    (Θ.shiftMean G abar cbar Gbar β₁ β₂).Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T
    where
  b i a := by
    funext ω
    rw [evalB_benchCoeffs, fst_tupleMean_nodeState_eq_xMean, xMean_shiftMean]
    change (Θ.fwd a).b i ω + _ = _
    rw [hf.b i a, evalB_benchCoeffs, fst_tupleMean_nodeState_eq_xMean, map_add, PiLp.add_apply]
    change _ = abar * _ - β₁ * ∑ c, G c a * ((Θ.bwd c).Y i.castSucc ω
      + ∫ ω, (Θ.bwd c).Y i.castSucc ω ∂μ)
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  s i a := by
    rw [show ((Θ.shiftMean G abar cbar Gbar β₁ β₂).fwd a).s i = (Θ.fwd a).s i from rfl, hf.s i a]
    rfl
  f i c := by
    funext ω
    rw [evalF_benchCoeffs, fst_tupleMean_nodeState_eq_xMean, xMean_shiftMean]
    change (Θ.bwd c).f i ω + _ = _
    rw [hf.f i c, evalF_benchCoeffs, fst_tupleMean_nodeState_eq_xMean, map_add, PiLp.add_apply]
    change _ = β₂ * ∑ a, G c a * ((Θ.fwd a).X i.castSucc ω
      + ∫ ω, (Θ.fwd a).X i.castSucc ω ∂μ) + _
    simp only [GX_apply, xMean, mul_add, Finset.sum_add_distrib]
    ring
  g c := by
    funext ω
    rw [evalG_benchCoeffs, barycentre_xAt, xMean_shiftMean]
    change (Θ.bwd c).g ω + _ = _
    rw [hf.g c, evalG_benchCoeffs, barycentre_xAt, map_add, PiLp.add_apply]
    change _ = ∑ a, G c a * ((Θ.fwd a).X (Fin.last N) ω
      + ∫ ω, (Θ.fwd a).X (Fin.last N) ω ∂μ) + _
    simp only [GX_apply, xMean, mul_add, Finset.sum_add_distrib]
    ring

/-- **The means of an exact solution of the benchmark vanish** when its initial datum is centred
and exact solutions with an almost surely equal initial datum are almost surely equal. -/
theorem integral_eq_zero_of_centred (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    (h0 : ∀ a, ∫ ω, (Θ.fwd a).X 0 ω ∂μ = 0)
    (huniq : ∀ Θ' : HVecTuple D n m, Θ'.IsScheme →
      Θ'.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T →
      (∀ a, (Θ'.fwd a).X 0 =ᵐ[μ] (Θ.fwd a).X 0) →
      (∀ a k, (Θ'.fwd a).X k =ᵐ[μ] (Θ.fwd a).X k) ∧ ∀ c k, (Θ'.bwd c).Y k =ᵐ[μ] (Θ.bwd c).Y k) :
    (∀ a k, ∫ ω, (Θ.fwd a).X k ω ∂μ = 0) ∧ ∀ c k, ∫ ω, (Θ.bwd c).Y k ω ∂μ = 0 := by
  obtain ⟨hX, hY⟩ := huniq _ (Θ.isScheme_shiftMean hs hf) (Θ.follows_shiftMean hf) fun a =>
    Filter.Eventually.of_forall fun ω => by
      change (Θ.fwd a).X 0 ω + ∫ ω, (Θ.fwd a).X 0 ω ∂μ = _
      rw [h0 a, add_zero]
  refine ⟨fun a k => ?_, fun c k => ?_⟩
  · obtain ⟨ω, hω⟩ := (hX a k).exists
    change (Θ.fwd a).X k ω + ∫ ω, (Θ.fwd a).X k ω ∂μ = (Θ.fwd a).X k ω at hω
    linarith
  · obtain ⟨ω, hω⟩ := (hY c k).exists
    change (Θ.bwd c).Y k ω + ∫ ω, (Θ.bwd c).Y k ω ∂μ = (Θ.bwd c).Y k ω at hω
    linarith

/-- **The centred benchmark has no offset**: for `β₁, β₂ ≥ 0`, an exact solution of the linear
benchmark with a centred initial datum, among exact solutions unique given the initial datum,
has `Yₖ = Pₖ Xₖ` almost surely at every node, `Pₖ` the matrix Riccati recursion. -/
theorem Y_ae_eq_riccatiMat_of_centred (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    (h0 : ∀ a, ∫ ω, (Θ.fwd a).X 0 ω ∂μ = 0)
    (huniq : ∀ Θ' : HVecTuple D n m, Θ'.IsScheme →
      Θ'.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T →
      (∀ a, (Θ'.fwd a).X 0 =ᵐ[μ] (Θ.fwd a).X 0) →
      (∀ a k, (Θ'.fwd a).X k =ᵐ[μ] (Θ.fwd a).X k) ∧ ∀ c k, (Θ'.bwd c).Y k =ᵐ[μ] (Θ.bwd c).Y k)
    (k : Fin (N + 1)) (c : Fin m) :
    (Θ.bwd c).Y k =ᵐ[μ] fun ω => ∑ a, riccatiMat G β₁ β₂ D.τ N k c a * (Θ.fwd a).X k ω := by
  obtain ⟨hx, hy⟩ := integral_eq_zero_of_centred hs hf h0 huniq
  obtain ⟨p, hp⟩ := exists_Y_ae_eq_riccatiMat_of_benchCoeffs hβ₁ hβ₂ hs hf k
  have hX : ∀ a, Integrable ((Θ.fwd a).X k) μ := fun a =>
    ((Θ.fwd a).memLp_X k).integrable one_le_two
  have hpc : p c = 0 := by
    have h := integral_congr_ae (hp c)
    rw [hy c k, integral_add (integrable_finsetSum _ fun a _ => (hX a).const_mul _)
      (integrable_const _), integral_finsetSum _ fun a _ => (hX a).const_mul _] at h
    simp only [integral_const_mul, hx, mul_zero, Finset.sum_const_zero, zero_add, integral_const,
      probReal_univ, one_smul] at h
    exact h.symm
  filter_upwards [hp c] with ω hω
  rw [hω, hpc, add_zero]

end HVecTuple

end Bench

end APosteriori.CoupledFBSDEJ
