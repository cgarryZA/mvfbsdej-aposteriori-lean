/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.TrainingLossAnyLaw
import Dissertation.Aposteriori.TupleCoords
import Dissertation.Aposteriori.Grid
import Dissertation.Law.Empirical
import Dissertation.WellPosedness.System.Coefficients

/-!
# The training-loss bound at the same-batch empirical laws

§8.2.1 of the a-posteriori paper. A training batch of `B ≥ 1` particles on the uniform grid of
`N ≥ 1` steps of size `τ = T / N` carries, for each particle `b`, forward states `X^{(b)}`,
backward states `Y^{(b)}`, integrands `(Z^{(b)}_{c·,i}, U^{(b)}_{c,i}) ∈ ℝᵈ ⊕₂ L²(ν)` and the
realised increments `w ↦ I^{(b)}_i w` of its driver over each step (for `w = (z, u)`,
`z · ΔW^{(b)}_i + ∫_E u dΔÑ^{(b)}_i`), and no orthogonal martingale. The McKean–Vlasov terms are
read at the same-batch empirical laws: the tuple law `μ̂ᵢ = (1/B) ∑_b δ_{Θ^{(b)}_i}` at each
interior node and the terminal law `ρ̂_N = (1/B) ∑_b δ_{X^{(b)}_N}`. With `C = (b, σ, h, f, g)`,
the per-step defect of a particle on the backward coordinate `c` and its terminal mismatch are

`ρ_{i,c} = Y_{c,i+1} − Y_{c,i} + f(tᵢ, Θᵢ, μ̂ᵢ)_c τ − Iᵢ (Z_{c·,i}, U_{c,i})`,
`e_c = Y_{c,N} − g(X_N, ρ̂_N)_c`,

the training loss averages `E|e|² + ∑ᵢ τ⁻¹ E|ρᵢ|²` over the particles, and the training
estimator `Eπ^train` is the estimator of Definition 3.9 with the coefficients read at `μ̂ᵢ`, `ρ̂_N`,
averaged over the particles. For a forward-simulated batch,
`X^{(b)}_{i+1} = X^{(b)}_i + b(tᵢ, Θ^{(b)}_i, μ̂ᵢ) τ + I^{(b)}_i (σ, h)(tᵢ, Θ^{(b)}_i, μ̂ᵢ)` from
`X^{(b)}_0 = ξ^{(b)}_0`, the initial residuals and the forward residual paths vanish, the backward
residual path is the cumulative defect `Cʸᵢ = ∑_{j ≤ i} ρⱼ`, and Cauchy–Schwarz gives

`E|Cʸᵢ|² ≤ N ∑ⱼ E|ρⱼ|² = T ∑ⱼ τ⁻¹ E|ρⱼ|²`, `Eπ^train ≤ max(1, T) 𝓛`.

The expectations `E` are `[0, ∞]`-valued integrals against any measure `μ` on the sample space;
at the Dirac mass of one realised batch they are the batch values, and the bound is then an
inequality of real numbers.

## Main definitions

* `TrainBatch` — a training batch.
* `TrainBatch.lawHat`, `TrainBatch.lawHatT` — the same-batch empirical tuple and terminal laws.
* `TrainBatch.defect`, `TrainBatch.mismatch` — the per-step defects and the terminal mismatches.
* `TrainBatch.resX`, `TrainBatch.resY` — the cumulative residual paths at the empirical laws.
* `TrainBatch.loss`, `TrainBatch.estimator` — the training loss `𝓛` and the estimator
  `Eπ^train`.
* `TrainBatch.IsForwardSimulated` — the forward simulation from the initial data.

## Main statements

* `TrainBatch.resX_eq_zero`, `TrainBatch.resY_eq_sum_defect` — the residual paths of a
  forward-simulated batch.
* `TrainBatch.backward_bound` — (8.1).
* `TrainBatch.estimator_le_loss` — `Eπ^train ≤ max(1, T) 𝓛`.
* `TrainBatch.estimator_toReal_le` — the bound in the reals, for a finite loss.
* `TrainBatch.loss_dirac_ne_top`, `TrainBatch.estimator_toReal_le_dirac` — at one realised batch
  the loss is finite and the bound holds in the reals.
-/

open MeasureTheory WithLp Dissertation.Law Dissertation.WellPosedness.System
open scoped ENNReal

namespace Dissertation.Aposteriori

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {B N n m d : ℕ}

variable (Ω ν B N n m d) in
/-- **A training batch** of `B` particles on `N` steps with `n` forward and `m` backward
coordinates: forward and backward states, the integrand `(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν)` of each
backward coordinate at each step, and the realised increment `w ↦ Iᵢ w` of the driver of each
particle over each step, all functions of the sample point. -/
structure TrainBatch where
  /-- The forward states `X^{(b)}_{a,k}`. -/
  X : Fin B → Fin n → Fin (N + 1) → Ω → ℝ
  /-- The backward states `Y^{(b)}_{c,k}`. -/
  Y : Fin B → Fin m → Fin (N + 1) → Ω → ℝ
  /-- The integrands `(Z^{(b)}_{c·,i}, U^{(b)}_{c,i})`. -/
  Z : Fin B → Fin m → Fin N → Ω → WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)
  /-- The realised increments `w ↦ I^{(b)}_i w`. -/
  incr : Fin B → Fin N → Ω → WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν) → ℝ

namespace TrainBatch

variable (𝔅 : TrainBatch Ω ν B N n m d)

/-- The forward state `X^{(b)}_k ∈ ℝⁿ` of the particle `b` at the node `k`. -/
def xAt (b : Fin B) (k : Fin (N + 1)) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun a => 𝔅.X b a k ω

/-- The node state `Θ^{(b)}_i = (Xᵢ, Yᵢ, Zᵢ, Uᵢ) ∈ H` of the particle `b` at the node `i`. -/
noncomputable def nodeState (b : Fin B) (i : Fin N) (ω : Ω) : TupleH ν n m d :=
  (𝔅.xAt b i.castSucc ω, toLp 2 fun c => 𝔅.Y b c i.castSucc ω,
    ((integrandCoordEquiv ν (Fin m) (Fin d)).symm (toLp 2 fun c => 𝔅.Z b c i ω)).fst,
    ((integrandCoordEquiv ν (Fin m) (Fin d)).symm (toLp 2 fun c => 𝔅.Z b c i ω)).snd)

variable [NeZero B]

/-- **The same-batch empirical tuple law** `μ̂ᵢ = (1/B) ∑_b δ_{Θ^{(b)}_i}` at the node `i`. -/
noncomputable def lawHat (i : Fin N) (ω : Ω) : P2 (TupleH ν n m d) :=
  P2.empirical fun b => 𝔅.nodeState b i ω

/-- **The same-batch empirical terminal law** `ρ̂_N = (1/B) ∑_b δ_{X^{(b)}_N}`. -/
noncomputable def lawHatT (ω : Ω) : P2 (EuclideanSpace ℝ (Fin n)) :=
  P2.empirical fun b => 𝔅.xAt b (Fin.last N) ω

variable (C : Coeffs ν n m d) (T : ℝ)

/-- The drift `b(tᵢ, Θ^{(b)}_i, μ̂ᵢ)_a` at the same-batch law. -/
noncomputable def drift (b : Fin B) (i : Fin N) (a : Fin n) (ω : Ω) : ℝ :=
  C.b (gridPt T N i) (𝔅.nodeState b i ω) (𝔅.lawHat i ω) a

/-- The forward integrand `(σ_{a·}, h_a)(tᵢ, Θ^{(b)}_i, μ̂ᵢ) ∈ ℝᵈ ⊕₂ L²(ν)` at the same-batch
law. -/
noncomputable def fwdIntegrand (b : Fin B) (i : Fin N) (a : Fin n) (ω : Ω) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν) :=
  integrandCoordEquiv ν (Fin n) (Fin d)
    (toLp 2 (C.σ (gridPt T N i) (𝔅.nodeState b i ω) (𝔅.lawHat i ω),
      C.h (gridPt T N i) (𝔅.nodeState b i ω) (𝔅.lawHat i ω))) a

/-- The driver `f(tᵢ, Θ^{(b)}_i, μ̂ᵢ)_c` at the same-batch law. -/
noncomputable def driver (b : Fin B) (i : Fin N) (c : Fin m) (ω : Ω) : ℝ :=
  C.f (gridPt T N i) (𝔅.nodeState b i ω) (𝔅.lawHat i ω) c

/-- The terminal value `g(X^{(b)}_N, ρ̂_N)_c` at the same-batch terminal law. -/
noncomputable def terminal (b : Fin B) (c : Fin m) (ω : Ω) : ℝ :=
  C.g (𝔅.xAt b (Fin.last N) ω) (𝔅.lawHatT ω) c

/-- **The per-step backward defect** of the particle `b` on the backward coordinate `c` at the
node `i`: `ρ = Y_{c,i+1} − Y_{c,i} + f(tᵢ, Θᵢ, μ̂ᵢ)_c τ − Iᵢ (Z_{c·,i}, U_{c,i})`. -/
noncomputable def defect (b : Fin B) (i : Fin N) (c : Fin m) (ω : Ω) : ℝ :=
  𝔅.Y b c i.succ ω - 𝔅.Y b c i.castSucc ω + T / N * 𝔅.driver C T b i c ω
    - 𝔅.incr b i ω (𝔅.Z b c i ω)

/-- **The terminal mismatch** `e = Y_{c,N} − g(X_N, ρ̂_N)_c` of the particle `b`. -/
noncomputable def mismatch (b : Fin B) (c : Fin m) (ω : Ω) : ℝ :=
  𝔅.Y b c (Fin.last N) ω - 𝔅.terminal C b c ω

/-- **The cumulative forward residual path** of the particle `b` at the same-batch laws:
`Cˣᵢ = X_{i+1} − X₀ − ∑_{j ≤ i} (b(tⱼ, Θⱼ, μ̂ⱼ) τ + Iⱼ (σ, h)(tⱼ, Θⱼ, μ̂ⱼ))`. -/
noncomputable def resX (b : Fin B) (i : Fin N) (a : Fin n) (ω : Ω) : ℝ :=
  𝔅.X b a i.succ ω - 𝔅.X b a 0 ω
    - ∑ j ∈ Finset.Iic i, (T / N * 𝔅.drift C T b j a ω + 𝔅.incr b j ω (𝔅.fwdIntegrand C T b j a ω))

/-- **The cumulative backward residual path** of the particle `b` at the same-batch laws, with
no orthogonal martingale: `Cʸᵢ = Y_{i+1} − Y₀ + ∑_{j ≤ i} (f(tⱼ, Θⱼ, μ̂ⱼ) τ − Iⱼ (Zⱼ, Uⱼ))`. -/
noncomputable def resY (b : Fin B) (i : Fin N) (c : Fin m) (ω : Ω) : ℝ :=
  𝔅.Y b c i.succ ω - 𝔅.Y b c 0 ω
    + ∑ j ∈ Finset.Iic i, (T / N * 𝔅.driver C T b j c ω - 𝔅.incr b j ω (𝔅.Z b c j ω))

variable (μ : Measure Ω) (ξ₀ : Fin B → Fin n → Ω → ℝ)

/-- **The training loss** `𝓛 = (1/B) ∑_b (E|e^{(b)}|² + ∑ᵢ τ⁻¹ E|ρ^{(b)}_i|²)`, the expectations
`[0, ∞]`-valued integrals against `μ`. -/
noncomputable def loss : ℝ≥0∞ :=
  (B : ℝ≥0∞)⁻¹ * ∑ b, ((∑ c, ∫⁻ ω, ENNReal.ofReal (𝔅.mismatch C b c ω ^ 2) ∂μ)
    + (ENNReal.ofReal (T / N))⁻¹
      * ∑ i, ∑ c, ∫⁻ ω, ENNReal.ofReal (𝔅.defect C T b i c ω ^ 2) ∂μ)

/-- **The training estimator** `Eπ^train`: the estimator of Definition 3.9 with the interior
coefficients read at `μ̂ᵢ` and the terminal datum at `ρ̂_N`, averaged over the particles,
`(1/B) ∑_b (E|X^{(b)}_0 − ξ^{(b)}_0|² + E|e^{(b)}|²) + maxᵢ (1/B) ∑_b E|Cˣᵢ|²
  + maxᵢ (1/B) ∑_b E|Cʸᵢ|²`. -/
noncomputable def estimator : ℝ≥0∞ :=
  (B : ℝ≥0∞)⁻¹ * ∑ b, ((∑ a, ∫⁻ ω, ENNReal.ofReal ((𝔅.X b a 0 ω - ξ₀ b a ω) ^ 2) ∂μ)
      + ∑ c, ∫⁻ ω, ENNReal.ofReal (𝔅.mismatch C b c ω ^ 2) ∂μ)
    + Finset.univ.sup (fun i : Fin N =>
        (B : ℝ≥0∞)⁻¹ * ∑ b, ∑ a, ∫⁻ ω, ENNReal.ofReal (𝔅.resX C T b i a ω ^ 2) ∂μ)
    + Finset.univ.sup (fun i : Fin N =>
        (B : ℝ≥0∞)⁻¹ * ∑ b, ∑ c, ∫⁻ ω, ENNReal.ofReal (𝔅.resY C T b i c ω ^ 2) ∂μ)

/-- **The batch is forward simulated** from the initial data `ξ₀`:
`X^{(b)}_0 = ξ^{(b)}_0` and
`X^{(b)}_{i+1} = X^{(b)}_i + b(tᵢ, Θᵢ, μ̂ᵢ) τ + Iᵢ (σ, h)(tᵢ, Θᵢ, μ̂ᵢ)`. -/
structure IsForwardSimulated : Prop where
  initial : ∀ b a ω, 𝔅.X b a 0 ω = ξ₀ b a ω
  step : ∀ b a (i : Fin N) ω, 𝔅.X b a i.succ ω = 𝔅.X b a i.castSucc ω
    + T / N * 𝔅.drift C T b i a ω + 𝔅.incr b i ω (𝔅.fwdIntegrand C T b i a ω)

/-- `∑_{j ≤ i} (F_{j+1} − F_j) = F_{i+1} − F_0` on the nodes. -/
theorem sum_Iic_succ_sub (F : Fin (N + 1) → ℝ) (i : Fin N) :
    ∑ j ∈ Finset.Iic i, (F j.succ - F j.castSucc) = F i.succ - F 0 := by
  set G : ℕ → ℝ := fun k => if h : k < N + 1 then F ⟨k, h⟩ else 0 with hG
  have h1 : ∑ j ∈ Finset.Iic i, (F j.succ - F j.castSucc)
      = ∑ k ∈ (Finset.Iic i).map Fin.valEmbedding, (G (k + 1) - G k) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hG, Fin.valEmbedding_apply, Nat.add_lt_add_iff_right, j.isLt, dite_true,
      Nat.lt_succ_of_lt j.isLt]
    rfl
  have h2 : (Finset.Iic i).map Fin.valEmbedding = Finset.range ((i : ℕ) + 1) := by
    rw [Fin.map_valEmbedding_Iic]
    ext k
    simp
  rw [h1, h2, Finset.sum_range_sub]
  simp only [hG, Nat.add_lt_add_iff_right, i.isLt, dite_true, Nat.zero_lt_succ]
  rfl

variable {𝔅 C T μ ξ₀}

omit [MeasurableSpace Ω] in
/-- **The forward residual paths of a forward-simulated batch vanish.** -/
theorem resX_eq_zero (h : 𝔅.IsForwardSimulated C T ξ₀) (b : Fin B) (i : Fin N) (a : Fin n)
    (ω : Ω) : 𝔅.resX C T b i a ω = 0 := by
  have e := sum_Iic_succ_sub (fun k => 𝔅.X b a k ω) i
  have hs : ∀ j : Fin N, 𝔅.X b a j.succ ω - 𝔅.X b a j.castSucc ω
      = T / N * 𝔅.drift C T b j a ω + 𝔅.incr b j ω (𝔅.fwdIntegrand C T b j a ω) := fun j => by
    rw [h.step b a j ω]
    ring
  simp only [hs] at e
  rw [resX, e]
  ring

omit [MeasurableSpace Ω] in
/-- **The backward residual path is the cumulative defect**: `Cʸᵢ = ∑_{j ≤ i} ρⱼ`. -/
theorem resY_eq_sum_defect (b : Fin B) (i : Fin N) (c : Fin m) (ω : Ω) :
    𝔅.resY C T b i c ω = ∑ j ∈ Finset.Iic i, 𝔅.defect C T b j c ω := by
  have e := sum_Iic_succ_sub (fun k => 𝔅.Y b c k ω) i
  simp only [defect, resY]
  rw [← e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

omit [MeasurableSpace Ω] in
/-- The initial residuals of a forward-simulated batch vanish. -/
theorem initial_eq (h : 𝔅.IsForwardSimulated C T ξ₀) (b : Fin B) (a : Fin n) (ω : Ω) :
    𝔅.X b a 0 ω - ξ₀ b a ω = 0 := by
  rw [h.initial b a ω, sub_self]

/-- **(8.1) at the same-batch laws**: for a batch with measurable defects, at every node `i`,
`(1/B) ∑_b E|Cʸᵢ|² ≤ N (1/B) ∑_b ∑ⱼ E|ρⱼ|²`, and for `T > 0`,
`N (1/B) ∑_b ∑ⱼ E|ρⱼ|² = T ∑ⱼ τ⁻¹ (1/B) ∑_b E|ρⱼ|²` with `τ = T / N`. -/
theorem backward_bound (hρ : ∀ b j c, AEMeasurable (𝔅.defect C T b j c) μ) (i : Fin N) :
    (B : ℝ≥0∞)⁻¹ * ∑ b, ∑ c, ∫⁻ ω, ENNReal.ofReal (𝔅.resY C T b i c ω ^ 2) ∂μ
      ≤ ENNReal.ofReal N
        * ((B : ℝ≥0∞)⁻¹ * ∑ b, ∑ j, ∑ c, ∫⁻ ω, ENNReal.ofReal (𝔅.defect C T b j c ω ^ 2) ∂μ) := by
  simp only [resY_eq_sum_defect]
  rw [mul_left_comm, Finset.mul_sum (s := Finset.univ) (f := fun b =>
    ∑ j, ∑ c, ∫⁻ ω, ENNReal.ofReal (𝔅.defect C T b j c ω ^ 2) ∂μ)]
  gcongr with b
  exact sum_lintegral_sq_sum_Iic_le μ (fun j c => 𝔅.defect C T b j c) (hρ b) i

/-- `N S = T (τ⁻¹ S)` for `τ = T / N`, `T > 0`, `N ≥ 1`. -/
theorem natCast_mul_eq (hT : 0 < T) [NeZero N] (S : ℝ≥0∞) :
    ENNReal.ofReal N * S = ENNReal.ofReal T * ((ENNReal.ofReal (T / N))⁻¹ * S) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (div_pos hT hN),
    ← ENNReal.ofReal_mul hT.le, inv_div, mul_div_cancel₀ _ hT.ne']

/-- **The training-loss bound at the same-batch empirical laws** (§8.2.1): for a forward-simulated
batch with measurable defects on the grid `τ = T / N`, `T > 0`, `Eπ^train ≤ max(1, T) 𝓛`. -/
theorem estimator_le_loss [NeZero N] (hT : 0 < T) (h : 𝔅.IsForwardSimulated C T ξ₀)
    (hρ : ∀ b j c, AEMeasurable (𝔅.defect C T b j c) μ) :
    𝔅.estimator C T μ ξ₀ ≤ ENNReal.ofReal (max 1 T) * 𝔅.loss C T μ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hτ : 0 < T / N := div_pos hT hN
  have hNT : (N : ℝ) * (T / N) ≤ T := (mul_div_cancel₀ T hN.ne').le
  set A : Fin B → ℝ≥0∞ := fun b => ∑ c, ∫⁻ ω, ENNReal.ofReal (𝔅.mismatch C b c ω ^ 2) ∂μ
  set S : Fin B → Fin N → ℝ≥0∞ := fun b i =>
    ∑ c, ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ Finset.Iic i, 𝔅.defect C T b j c ω) ^ 2) ∂μ
  set R : Fin B → ℝ≥0∞ := fun b =>
    ∑ j, ∑ c, ∫⁻ ω, ENNReal.ofReal (𝔅.defect C T b j c ω ^ 2) ∂μ
  have hper : ∀ b, A b + Finset.univ.sup (S b)
      ≤ ENNReal.ofReal (max 1 T) * (A b + (ENNReal.ofReal (T / N))⁻¹ * R b) := fun b =>
    trainBound_anyLaw μ hτ hNT (fun c => 𝔅.mismatch C b c) (fun j c => 𝔅.defect C T b j c) (hρ b)
  have hX : ∀ i : Fin N,
      (B : ℝ≥0∞)⁻¹ * ∑ b, ∑ a, ∫⁻ ω, ENNReal.ofReal (𝔅.resX C T b i a ω ^ 2) ∂μ = 0 := by
    intro i
    simp [resX_eq_zero h]
  have h0 : ∀ b, ∑ a, ∫⁻ ω, ENNReal.ofReal ((𝔅.X b a 0 ω - ξ₀ b a ω) ^ 2) ∂μ = 0 := by
    intro b
    simp [initial_eq h]
  have hY : Finset.univ.sup (fun i : Fin N =>
      (B : ℝ≥0∞)⁻¹ * ∑ b, ∑ c, ∫⁻ ω, ENNReal.ofReal (𝔅.resY C T b i c ω ^ 2) ∂μ)
        ≤ (B : ℝ≥0∞)⁻¹ * ∑ b, Finset.univ.sup (S b) := by
    refine Finset.sup_le fun i _ => ?_
    simp only [resY_eq_sum_defect]
    gcongr with b
    exact Finset.le_sup (f := S b) (Finset.mem_univ i)
  calc 𝔅.estimator C T μ ξ₀
      ≤ (B : ℝ≥0∞)⁻¹ * ∑ b, A b + 0 + (B : ℝ≥0∞)⁻¹ * ∑ b, Finset.univ.sup (S b) := by
        unfold estimator
        simp only [h0, zero_add, hX]
        gcongr
        exact le_of_eq (by simp)
    _ = (B : ℝ≥0∞)⁻¹ * ∑ b, (A b + Finset.univ.sup (S b)) := by
        rw [add_zero, ← mul_add, ← Finset.sum_add_distrib]
    _ ≤ (B : ℝ≥0∞)⁻¹ * ∑ b, ENNReal.ofReal (max 1 T)
          * (A b + (ENNReal.ofReal (T / N))⁻¹ * R b) := by
        gcongr with b
        exact hper b
    _ = ENNReal.ofReal (max 1 T) * 𝔅.loss C T μ := by
        rw [loss, ← Finset.mul_sum, mul_left_comm]

/-- **The training-loss bound in the reals**: under the hypotheses of `estimator_le_loss`, if the
loss is finite then so is the estimator, and `Eπ^train ≤ max(1, T) 𝓛` as real numbers. -/
theorem estimator_toReal_le [NeZero N] (hT : 0 < T) (h : 𝔅.IsForwardSimulated C T ξ₀)
    (hρ : ∀ b j c, AEMeasurable (𝔅.defect C T b j c) μ) (hL : 𝔅.loss C T μ ≠ ⊤) :
    𝔅.estimator C T μ ξ₀ ≠ ⊤
      ∧ (𝔅.estimator C T μ ξ₀).toReal ≤ max 1 T * (𝔅.loss C T μ).toReal := by
  have hle := estimator_le_loss hT h hρ
  have hne : ENNReal.ofReal (max 1 T) * 𝔅.loss C T μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL
  refine ⟨ne_top_of_le_ne_top hne hle, ?_⟩
  have := ENNReal.toReal_mono hne hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_trans zero_le_one (le_max_left _ _))]
    at this

/-- Every real function is almost everywhere measurable for a Dirac mass. -/
theorem aemeasurable_dirac [MeasurableSingletonClass Ω] (ω₀ : Ω) (f : Ω → ℝ) :
    AEMeasurable f (Measure.dirac ω₀) :=
  ⟨fun _ => f ω₀, measurable_const, by
    rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure]⟩

/-- **At one realised batch the loss is finite**, for `T > 0`: every expectation is the batch
value. -/
theorem loss_dirac_ne_top [MeasurableSingletonClass Ω] [NeZero N] (hT : 0 < T) (ω₀ : Ω) :
    𝔅.loss C T (Measure.dirac ω₀) ≠ ⊤ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hτ : ENNReal.ofReal (T / N) ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hT hN)).ne'
  simp only [loss, lintegral_dirac]
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast NeZero.ne B))
    (ENNReal.sum_ne_top.mpr fun b _ => ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
  · exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hτ)
      (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)

/-- **The training-loss bound at one realised batch**, in the reals: for a forward-simulated
batch, `T > 0`, the estimator and the loss at the batch values are finite and
`Eπ^train ≤ max(1, T) 𝓛`. -/
theorem estimator_toReal_le_dirac [MeasurableSingletonClass Ω] [NeZero N] (hT : 0 < T)
    (h : 𝔅.IsForwardSimulated C T ξ₀) (ω₀ : Ω) :
    (𝔅.estimator C T (Measure.dirac ω₀) ξ₀).toReal
      ≤ max 1 T * (𝔅.loss C T (Measure.dirac ω₀)).toReal :=
  (estimator_toReal_le hT h (fun _ _ _ => aemeasurable_dirac ω₀ _)
    (loss_dirac_ne_top hT ω₀)).2

end TrainBatch

end Dissertation.Aposteriori
