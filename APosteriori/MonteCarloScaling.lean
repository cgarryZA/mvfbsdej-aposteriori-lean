/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.MonteCarloScore
import APosteriori.EstimatorScaling
import APosteriori.TrainingBatch

/-!
# The quadratic scaling of the Monte Carlo estimates on shared paths

Let the values `Θ^π` of an exact discrete solution of the linear benchmark of §6.1.1 on `P` sample
paths solve the scheme with the realised increments of the paths and the coefficients read at the
Dirac laws of the exact means `m^π`, and let the candidates `Θ¹` and `Θᵉ` satisfy
`Θᵉ = Θ^π + ε (Θ¹ − Θ^π)` on every path in every channel. Under the control-variate law convention
the mean read along `Θᵉ` is `m^π + ε (m̂¹ − m^π)`, with `m̂¹` the control-variate mean of `Θ¹`, and
the benchmark coefficients are affine in the state and in the mean, so every coefficient read along
`Θᵉ` is the one read along `Θ^π` plus `ε` times the difference along `Θ¹`. The realised increments
are linear and the sampled residuals of `Θ^π` at `m^π` vanish on every path, so every sampled
residual of `Θᵉ` is `ε` times the one of `Θ¹`, and so is every difference of `Θᵉ` against `Θ^π`:

`D̂π(Θᵉ) = ε² D̂π(Θ¹)`, `Êπ(Θᵉ) = ε² Êπ(Θ¹)`.

## Main definitions

* `PathCand.LineComb` — `Θᵉ = Θ^π + ε (Θ¹ − Θ^π)` on every path in every channel.
* `PathCand.AffineAtDirac` — coefficients affine in the state and in the mean at Dirac laws.

## Main statements

* `PathCand.SolvesAt.resX_eq_zero`, `PathCand.SolvesAt.resY_eq_zero` — the residual paths of a
  solution vanish.
* `PathCand.trueError_lineComb` — `D̂π(Θᵉ) = ε² D̂π(Θ¹)`.
* `PathCand.affineAtDirac_bench` — the linear benchmark is affine at Dirac laws.
* `PathCand.cvEstimate_lineComb` — `Êπ(Θᵉ) = ε² Êπ(Θ¹)`.
-/

open MeasureTheory WithLp MVFBSDEJ.Law MVFBSDEJ.WellPosedness.System
  APosteriori.CoupledFBSDEJ

namespace APosteriori
open MVFBSDEJ APosteriori

namespace PathCand
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {P N n m d : ℕ}

/-- `Θᵉ = Θ^π + ε (Θ¹ − Θ^π)` on every path in every channel: the forward and backward states,
the integrands and the orthogonal martingales. -/
structure LineComb (Θπ Θ₁ Θε : PathCand ν P N n m d) (ε : ℝ) : Prop where
  X : ∀ p a k, Θε.X p a k = Θπ.X p a k + ε * (Θ₁.X p a k - Θπ.X p a k)
  Y : ∀ p c k, Θε.Y p c k = Θπ.Y p c k + ε * (Θ₁.Y p c k - Θπ.Y p c k)
  Z : ∀ p c i, Θε.Z p c i = Θπ.Z p c i + ε • (Θ₁.Z p c i - Θπ.Z p c i)
  M : ∀ p c k, Θε.M p c k = Θπ.M p c k + ε * (Θ₁.M p c k - Θπ.M p c k)

/-! ### The states of `Θᵉ` -/

section States

variable {Θπ Θ₁ Θε : PathCand ν P N n m d} {ε : ℝ} (h : LineComb Θπ Θ₁ Θε ε)
include h

theorem LineComb.xAt_sub (p : Fin P) (k : Fin (N + 1)) :
    Θε.xAt p k - Θπ.xAt p k = ε • (Θ₁.xAt p k - Θπ.xAt p k) := by
  ext a
  simp only [xAt, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h.X]
  ring

theorem LineComb.nodeState_sub (p : Fin P) (i : Fin N) :
    Θε.nodeState p i - Θπ.nodeState p i = ε • (Θ₁.nodeState p i - Θπ.nodeState p i) := by
  set e := (integrandCoordEquiv ν (Fin m) (Fin d)).symm
  have hz : (toLp 2 fun c => Θε.Z p c i : PiLp 2 fun _ : Fin m =>
        WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)) - toLp 2 (fun c => Θπ.Z p c i)
      = ε • (toLp 2 (fun c => Θ₁.Z p c i) - toLp 2 fun c => Θπ.Z p c i) := by
    ext c
    simp only [PiLp.sub_apply, PiLp.smul_apply, h.Z, add_sub_cancel_left]
  have hzu : e (toLp 2 fun c => Θε.Z p c i) - e (toLp 2 fun c => Θπ.Z p c i)
      = ε • (e (toLp 2 fun c => Θ₁.Z p c i) - e (toLp 2 fun c => Θπ.Z p c i)) := by
    rw [← map_sub, hz, map_smul, map_sub]
  have hy : (toLp 2 fun c => Θε.Y p c i.castSucc : EuclideanSpace ℝ (Fin m))
        - toLp 2 (fun c => Θπ.Y p c i.castSucc)
      = ε • (toLp 2 (fun c => Θ₁.Y p c i.castSucc) - toLp 2 fun c => Θπ.Y p c i.castSucc) := by
    ext c
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h.Y]
    ring
  refine Prod.ext (h.xAt_sub p i.castSucc) (Prod.ext hy (Prod.ext ?_ ?_))
  · change (e _).fst - (e _).fst = ε • ((e _).fst - (e _).fst)
    rw [← WithLp.sub_fst, hzu, WithLp.smul_fst, WithLp.sub_fst]
  · change (e _).snd - (e _).snd = ε • ((e _).snd - (e _).snd)
    rw [← WithLp.sub_snd, hzu, WithLp.smul_snd, WithLp.sub_snd]

theorem LineComb.cvMean_sub (mπ : Fin N → TupleH ν n m d) (i : Fin N) :
    Θε.cvMean Θπ mπ i - mπ i = ε • (Θ₁.cvMean Θπ mπ i - mπ i) := by
  simp only [cvMean, add_sub_cancel_left, h.nodeState_sub, ← Finset.smul_sum]
  rw [smul_comm]

theorem LineComb.cvMeanT_sub (mπT : EuclideanSpace ℝ (Fin n)) :
    Θε.cvMeanT Θπ mπT - mπT = ε • (Θ₁.cvMeanT Θπ mπT - mπT) := by
  simp only [cvMeanT, add_sub_cancel_left, h.xAt_sub, ← Finset.smul_sum]
  rw [smul_comm]

end States

theorem cvMean_self (Θπ : PathCand ν P N n m d) (mπ : Fin N → TupleH ν n m d) (i : Fin N) :
    Θπ.cvMean Θπ mπ i = mπ i := by
  simp [cvMean]

theorem cvMeanT_self (Θπ : PathCand ν P N n m d) (mπT : EuclideanSpace ℝ (Fin n)) :
    Θπ.cvMeanT Θπ mπT = mπT := by
  simp [cvMeanT]

/-! ### Coefficients affine at Dirac laws -/

/-- **The coefficients are affine in the state and in the mean at Dirac laws**: along
`θᵉ = θ^π + ε (θ¹ − θ^π)` and `mᵉ = m^π + ε (m¹ − m^π)`, every coefficient read at
`(θᵉ, δ_{mᵉ})` is the one read at `(θ^π, δ_{m^π})` plus `ε` times the difference at
`(θ¹, δ_{m¹})`, and likewise for the terminal datum. -/
structure AffineAtDirac (C : Coeffs ν n m d) : Prop where
  b : ∀ (t ε : ℝ) (θπ θ₁ θε mπ m₁ mε : TupleH ν n m d), θε - θπ = ε • (θ₁ - θπ) →
    mε - mπ = ε • (m₁ - mπ) → C.b t θε (P2.dirac mε) - C.b t θπ (P2.dirac mπ)
      = ε • (C.b t θ₁ (P2.dirac m₁) - C.b t θπ (P2.dirac mπ))
  σ : ∀ (t ε : ℝ) (θπ θ₁ θε mπ m₁ mε : TupleH ν n m d), θε - θπ = ε • (θ₁ - θπ) →
    mε - mπ = ε • (m₁ - mπ) → C.σ t θε (P2.dirac mε) - C.σ t θπ (P2.dirac mπ)
      = ε • (C.σ t θ₁ (P2.dirac m₁) - C.σ t θπ (P2.dirac mπ))
  h : ∀ (t ε : ℝ) (θπ θ₁ θε mπ m₁ mε : TupleH ν n m d), θε - θπ = ε • (θ₁ - θπ) →
    mε - mπ = ε • (m₁ - mπ) → C.h t θε (P2.dirac mε) - C.h t θπ (P2.dirac mπ)
      = ε • (C.h t θ₁ (P2.dirac m₁) - C.h t θπ (P2.dirac mπ))
  f : ∀ (t ε : ℝ) (θπ θ₁ θε mπ m₁ mε : TupleH ν n m d), θε - θπ = ε • (θ₁ - θπ) →
    mε - mπ = ε • (m₁ - mπ) → C.f t θε (P2.dirac mε) - C.f t θπ (P2.dirac mπ)
      = ε • (C.f t θ₁ (P2.dirac m₁) - C.f t θπ (P2.dirac mπ))
  g : ∀ (ε : ℝ) (xπ x₁ xε yπ y₁ yε : EuclideanSpace ℝ (Fin n)), xε - xπ = ε • (x₁ - xπ) →
    yε - yπ = ε • (y₁ - yπ) → C.g xε (P2.dirac yε) - C.g xπ (P2.dirac yπ)
      = ε • (C.g x₁ (P2.dirac y₁) - C.g xπ (P2.dirac yπ))

/-- **The linear benchmark of §6.1.1 is affine at Dirac laws.** -/
theorem affineAtDirac_bench [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) :
    AffineAtDirac (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) where
  b t ε θπ θ₁ θε mπ m₁ mε hθ hm := by
    have h1 : mε.1 - mπ.1 = ε • (m₁.1 - mπ.1) := by simpa using congrArg Prod.fst hm
    have h2 : θε.2.1 - θπ.2.1 = ε • (θ₁.2.1 - θπ.2.1) := by
      simpa using congrArg (fun x : TupleH ν n m d => x.2.1) hθ
    rw [bench_b_sub, bench_b_sub]
    simp only [tupleMean_dirac]
    rw [h1, h2, map_smul, map_smul, smul_sub, smul_comm abar ε, smul_comm β₁ ε]
  σ t ε θπ θ₁ θε mπ m₁ mε hθ _ := by
    have h2 : θε.2.2.1 - θπ.2.2.1 = ε • (θ₁.2.2.1 - θπ.2.2.1) := by
      simpa using congrArg (fun x : TupleH ν n m d => x.2.2.1) hθ
    rw [bench_σ_sub, bench_σ_sub, h2, map_smul, smul_comm (-β₁) ε]
  h t ε θπ θ₁ θε mπ m₁ mε hθ _ := by
    have h2 : θε.2.2.2 - θπ.2.2.2 = ε • (θ₁.2.2.2 - θπ.2.2.2) := by
      simpa using congrArg (fun x : TupleH ν n m d => x.2.2.2) hθ
    rw [bench_h_sub, bench_h_sub, h2, map_smul, smul_comm (-β₁) ε]
  f t ε θπ θ₁ θε mπ m₁ mε hθ hm := by
    have h1 : mε.1 - mπ.1 = ε • (m₁.1 - mπ.1) := by simpa using congrArg Prod.fst hm
    have h2 : θε.1 - θπ.1 = ε • (θ₁.1 - θπ.1) := by simpa using congrArg Prod.fst hθ
    rw [bench_f_sub, bench_f_sub]
    simp only [tupleMean_dirac]
    rw [h1, h2, map_smul, map_smul, smul_add, smul_comm β₂ ε, smul_comm cbar ε]
  g ε xπ x₁ xε yπ y₁ yε hx hy := by
    have hb : ∀ y : EuclideanSpace ℝ (Fin n), barycentre (P2.dirac y) = y := fun y => by
      simp [barycentre, P2.dirac]
    rw [bench_g_sub, bench_g_sub, hb, hb, hb, hx, hy, map_smul, map_smul, smul_comm Gbar ε,
      smul_add]

/-! ### The residuals of a solution -/

section Solves

variable {Θ : PathCand ν P N n m d} {C : Coeffs ν n m d} {T : ℝ}
  {incr : Fin P → Fin N → WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν) →ₗ[ℝ] ℝ}
  {ξ₀ : Fin P → Fin n → ℝ} {ϱ : Fin N → P2 (TupleH ν n m d)} {ρ : P2 (EuclideanSpace ℝ (Fin n))}

/-- The cumulative forward residual paths of a solution vanish. -/
theorem SolvesAt.resX_eq_zero (h : Θ.SolvesAt C T incr ξ₀ ϱ ρ) (p : Fin P) (i : Fin N)
    (a : Fin n) : Θ.resX C T incr ϱ p i a = 0 := by
  have e := TrainBatch.sum_Iic_succ_sub (fun k => Θ.X p a k) i
  have hs : ∀ j : Fin N, Θ.X p a j.succ - Θ.X p a j.castSucc
      = T / N * C.b (gridPt T N j) (Θ.nodeState p j) (ϱ j) a
        + incr p j (Θ.fwdIntegrand C T ϱ p j a) := fun j => by
    rw [h.forward p a j]
    ring
  simp only [hs] at e
  rw [resX, e]
  ring

/-- The cumulative backward residual paths of a solution vanish. -/
theorem SolvesAt.resY_eq_zero (h : Θ.SolvesAt C T incr ξ₀ ϱ ρ) (p : Fin P) (i : Fin N)
    (c : Fin m) : Θ.resY C T incr ϱ p i c = 0 := by
  have eY := TrainBatch.sum_Iic_succ_sub (fun k => Θ.Y p c k) i
  have eM := TrainBatch.sum_Iic_succ_sub (fun k => Θ.M p c k) i
  have hs : ∀ j : Fin N, T / N * C.f (gridPt T N j) (Θ.nodeState p j) (ϱ j) c
      - incr p j (Θ.Z p c j)
      = -(Θ.Y p c j.succ - Θ.Y p c j.castSucc) + (Θ.M p c j.succ - Θ.M p c j.castSucc) :=
    fun j => by
      rw [h.backward p c j]
      ring
  rw [resY, Finset.sum_congr rfl fun j _ => hs j, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    eY, eM, h.martingale_zero p c]
  ring

end Solves

/-! ### The scaling of the estimates -/

section Scaling

variable {Θπ Θ₁ Θε : PathCand ν P N n m d} {ε : ℝ}

/-- A path average of squares `r²` with `r² = ε² r'²` is `ε²` times that of `r'²`. -/
theorem avg_sq_eq_of_sq {ι : Type*} [Fintype ι] {r r' : Fin P → ι → ℝ}
    (h : ∀ p a, r p a ^ 2 = ε ^ 2 * r' p a ^ 2) :
    (P : ℝ)⁻¹ * ∑ p, ∑ a, r p a ^ 2 = ε ^ 2 * ((P : ℝ)⁻¹ * ∑ p, ∑ a, r' p a ^ 2) := by
  simp only [h, ← Finset.mul_sum]
  ring

/-- A path average of squares of `ε r'` is `ε²` times that of `r'`. -/
theorem avg_sq_eq {ι : Type*} [Fintype ι] {r r' : Fin P → ι → ℝ}
    (h : ∀ p a, r p a = ε * r' p a) :
    (P : ℝ)⁻¹ * ∑ p, ∑ a, r p a ^ 2 = ε ^ 2 * ((P : ℝ)⁻¹ * ∑ p, ∑ a, r' p a ^ 2) :=
  avg_sq_eq_of_sq fun p a => by rw [h, mul_pow]

/-- **The Monte Carlo estimate of the true error scales quadratically**: for
`Θᵉ = Θ^π + ε (Θ¹ − Θ^π)` on every path in every channel, `D̂π(Θᵉ, Θ^π) = ε² D̂π(Θ¹, Θ^π)`. -/
theorem trueError_lineComb (h : LineComb Θπ Θ₁ Θε ε) (τ : ℝ) :
    Θε.trueError Θπ τ = ε ^ 2 * Θ₁.trueError Θπ τ := by
  have hX : ∀ k, (P : ℝ)⁻¹ * ∑ p, ∑ a, (Θε.X p a k - Θπ.X p a k) ^ 2
      = ε ^ 2 * ((P : ℝ)⁻¹ * ∑ p, ∑ a, (Θ₁.X p a k - Θπ.X p a k) ^ 2) := fun k =>
    avg_sq_eq fun p a => by rw [h.X]; ring
  have hY : ∀ k, (P : ℝ)⁻¹ * ∑ p, ∑ c, (Θε.Y p c k - Θπ.Y p c k) ^ 2
      = ε ^ 2 * ((P : ℝ)⁻¹ * ∑ p, ∑ c, (Θ₁.Y p c k - Θπ.Y p c k) ^ 2) := fun k =>
    avg_sq_eq fun p c => by rw [h.Y]; ring
  have hZ : ∀ i, (P : ℝ)⁻¹ * ∑ p, ∑ c, ‖Θε.Z p c i - Θπ.Z p c i‖ ^ 2
      = ε ^ 2 * ((P : ℝ)⁻¹ * ∑ p, ∑ c, ‖Θ₁.Z p c i - Θπ.Z p c i‖ ^ 2) := fun i =>
    avg_sq_eq_of_sq fun p c => by
      rw [h.Z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hM : (P : ℝ)⁻¹ * ∑ p, ∑ c, (Θε.M p c (Fin.last N) - Θπ.M p c (Fin.last N)) ^ 2
      = ε ^ 2 * ((P : ℝ)⁻¹ * ∑ p, ∑ c, (Θ₁.M p c (Fin.last N) - Θπ.M p c (Fin.last N)) ^ 2) :=
    avg_sq_eq fun p c => by rw [h.M]; ring
  unfold trueError
  simp only [hX, hY, hZ, hM]
  rw [← Finset.mul₀_sup' (sq_nonneg ε), ← Finset.mul₀_sup' (sq_nonneg ε)]
  have hs : ∑ i : Fin N, τ * (ε ^ 2 * ((P : ℝ)⁻¹ * ∑ p, ∑ c, ‖Θ₁.Z p c i - Θπ.Z p c i‖ ^ 2))
      = ε ^ 2 * ∑ i : Fin N, τ * ((P : ℝ)⁻¹ * ∑ p, ∑ c, ‖Θ₁.Z p c i - Θπ.Z p c i‖ ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs]
  ring

/-- `∑_{j ∈ s} uᵉⱼ − ∑_{j ∈ s} uπⱼ = ε (∑_{j ∈ s} u¹ⱼ − ∑_{j ∈ s} uπⱼ)` for termwise affine
terms. -/
theorem sum_sub_eq_mul {ι : Type*} (s : Finset ι) {uε u₁ uπ : ι → ℝ}
    (hu : ∀ j, uε j - uπ j = ε * (u₁ j - uπ j)) :
    ∑ j ∈ s, uε j - ∑ j ∈ s, uπ j = ε * (∑ j ∈ s, u₁ j - ∑ j ∈ s, uπ j) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hu j

variable {C : Coeffs ν n m d} {T : ℝ}
  {incr : Fin P → Fin N → WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν) →ₗ[ℝ] ℝ}
  {ξ₀ : Fin P → Fin n → ℝ} {mπ : Fin N → TupleH ν n m d} {mπT : EuclideanSpace ℝ (Fin n)}
  (hC : AffineAtDirac C)
  (hπ : Θπ.SolvesAt C T incr ξ₀ (fun i => P2.dirac (mπ i)) (P2.dirac mπT))
  (h : LineComb Θπ Θ₁ Θε ε)
include hC hπ h

/-- The cumulative forward residual paths of `Θᵉ` under the control-variate law convention are
`ε` times those of `Θ¹`. -/
theorem resX_cv_lineComb (p : Fin P) (i : Fin N) (a : Fin n) :
    Θε.resX C T incr (fun j => P2.dirac (Θε.cvMean Θπ mπ j)) p i a
      = ε * Θ₁.resX C T incr (fun j => P2.dirac (Θ₁.cvMean Θπ mπ j)) p i a := by
  have h0 := hπ.resX_eq_zero p i a
  have hb : ∀ j : Fin N, C.b (gridPt T N j) (Θε.nodeState p j) (P2.dirac (Θε.cvMean Θπ mπ j)) a
      - C.b (gridPt T N j) (Θπ.nodeState p j) (P2.dirac (mπ j)) a
      = ε * (C.b (gridPt T N j) (Θ₁.nodeState p j) (P2.dirac (Θ₁.cvMean Θπ mπ j)) a
        - C.b (gridPt T N j) (Θπ.nodeState p j) (P2.dirac (mπ j)) a) := fun j => by
    rw [← PiLp.sub_apply, hC.b _ ε _ _ _ _ _ _ (h.nodeState_sub p j) (h.cvMean_sub mπ j),
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hs : ∀ j : Fin N, Θε.fwdIntegrand C T (fun j => P2.dirac (Θε.cvMean Θπ mπ j)) p j a
      - Θπ.fwdIntegrand C T (fun j => P2.dirac (mπ j)) p j a
      = ε • (Θ₁.fwdIntegrand C T (fun j => P2.dirac (Θ₁.cvMean Θπ mπ j)) p j a
        - Θπ.fwdIntegrand C T (fun j => P2.dirac (mπ j)) p j a) := fun j => by
    unfold fwdIntegrand
    rw [HVecTuple.integrandCoord_sub, HVecTuple.integrandCoord_sub,
      hC.σ _ ε _ _ _ _ _ _ (h.nodeState_sub p j) (h.cvMean_sub mπ j),
      hC.h _ ε _ _ _ _ _ _ (h.nodeState_sub p j) (h.cvMean_sub mπ j),
      ← Prod.smul_mk, WithLp.toLp_smul, map_smul, PiLp.smul_apply]
  have hu : ∀ j : Fin N,
      (T / N * C.b (gridPt T N j) (Θε.nodeState p j) (P2.dirac (Θε.cvMean Θπ mπ j)) a
        + incr p j (Θε.fwdIntegrand C T (fun j => P2.dirac (Θε.cvMean Θπ mπ j)) p j a))
      - (T / N * C.b (gridPt T N j) (Θπ.nodeState p j) (P2.dirac (mπ j)) a
        + incr p j (Θπ.fwdIntegrand C T (fun j => P2.dirac (mπ j)) p j a))
      = ε * ((T / N * C.b (gridPt T N j) (Θ₁.nodeState p j) (P2.dirac (Θ₁.cvMean Θπ mπ j)) a
        + incr p j (Θ₁.fwdIntegrand C T (fun j => P2.dirac (Θ₁.cvMean Θπ mπ j)) p j a))
      - (T / N * C.b (gridPt T N j) (Θπ.nodeState p j) (P2.dirac (mπ j)) a
        + incr p j (Θπ.fwdIntegrand C T (fun j => P2.dirac (mπ j)) p j a))) := fun j => by
    have hi : incr p j (Θε.fwdIntegrand C T (fun j => P2.dirac (Θε.cvMean Θπ mπ j)) p j a)
        - incr p j (Θπ.fwdIntegrand C T (fun j => P2.dirac (mπ j)) p j a)
        = ε * (incr p j (Θ₁.fwdIntegrand C T (fun j => P2.dirac (Θ₁.cvMean Θπ mπ j)) p j a)
          - incr p j (Θπ.fwdIntegrand C T (fun j => P2.dirac (mπ j)) p j a)) := by
      rw [← map_sub, hs j, map_smul, map_sub, smul_eq_mul]
    linear_combination T / N * hb j + hi
  have hsum := sum_sub_eq_mul (Finset.Iic i) hu
  unfold resX at h0 ⊢
  linear_combination h0 * (1 - ε) + h.X p a i.succ - h.X p a 0 - hsum

/-- The cumulative backward residual paths of `Θᵉ` under the control-variate law convention are
`ε` times those of `Θ¹`. -/
theorem resY_cv_lineComb (p : Fin P) (i : Fin N) (c : Fin m) :
    Θε.resY C T incr (fun j => P2.dirac (Θε.cvMean Θπ mπ j)) p i c
      = ε * Θ₁.resY C T incr (fun j => P2.dirac (Θ₁.cvMean Θπ mπ j)) p i c := by
  have h0 := hπ.resY_eq_zero p i c
  have hf : ∀ j : Fin N, C.f (gridPt T N j) (Θε.nodeState p j) (P2.dirac (Θε.cvMean Θπ mπ j)) c
      - C.f (gridPt T N j) (Θπ.nodeState p j) (P2.dirac (mπ j)) c
      = ε * (C.f (gridPt T N j) (Θ₁.nodeState p j) (P2.dirac (Θ₁.cvMean Θπ mπ j)) c
        - C.f (gridPt T N j) (Θπ.nodeState p j) (P2.dirac (mπ j)) c) := fun j => by
    rw [← PiLp.sub_apply, hC.f _ ε _ _ _ _ _ _ (h.nodeState_sub p j) (h.cvMean_sub mπ j),
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hu : ∀ j : Fin N,
      (T / N * C.f (gridPt T N j) (Θε.nodeState p j) (P2.dirac (Θε.cvMean Θπ mπ j)) c
        - incr p j (Θε.Z p c j))
      - (T / N * C.f (gridPt T N j) (Θπ.nodeState p j) (P2.dirac (mπ j)) c
        - incr p j (Θπ.Z p c j))
      = ε * ((T / N * C.f (gridPt T N j) (Θ₁.nodeState p j) (P2.dirac (Θ₁.cvMean Θπ mπ j)) c
        - incr p j (Θ₁.Z p c j))
      - (T / N * C.f (gridPt T N j) (Θπ.nodeState p j) (P2.dirac (mπ j)) c
        - incr p j (Θπ.Z p c j))) := fun j => by
    have hi : incr p j (Θε.Z p c j) - incr p j (Θπ.Z p c j)
        = ε * (incr p j (Θ₁.Z p c j) - incr p j (Θπ.Z p c j)) := by
      rw [← map_sub, ← map_sub, h.Z, add_sub_cancel_left, map_smul, smul_eq_mul]
    linear_combination T / N * hf j - hi
  have hsum := sum_sub_eq_mul (Finset.Iic i) hu
  unfold resY at h0 ⊢
  linear_combination h0 * (1 - ε) + h.Y p c i.succ - h.Y p c 0 + hsum - h.M p c i.succ

/-- **The Monte Carlo estimate of the estimator scales quadratically** under the control-variate
law convention, for coefficients affine at Dirac laws: for `Θᵉ = Θ^π + ε (Θ¹ − Θ^π)` on every
path in every channel, `Êπ(Θᵉ) = ε² Êπ(Θ¹)`. -/
theorem cvEstimate_lineComb [NeZero N] :
    Θε.cvEstimate C T incr Θπ ξ₀ mπ mπT = ε ^ 2 * Θ₁.cvEstimate C T incr Θπ ξ₀ mπ mπT := by
  have h0 : (P : ℝ)⁻¹ * ∑ p, ∑ a, (Θε.X p a 0 - ξ₀ p a) ^ 2
      = ε ^ 2 * ((P : ℝ)⁻¹ * ∑ p, ∑ a, (Θ₁.X p a 0 - ξ₀ p a) ^ 2) :=
    avg_sq_eq fun p a => by rw [h.X, hπ.initial]; ring
  have hT : (P : ℝ)⁻¹ * ∑ p, ∑ c, (Θε.Y p c (Fin.last N)
        - C.g (Θε.xAt p (Fin.last N)) (P2.dirac (Θε.cvMeanT Θπ mπT)) c) ^ 2
      = ε ^ 2 * ((P : ℝ)⁻¹ * ∑ p, ∑ c, (Θ₁.Y p c (Fin.last N)
        - C.g (Θ₁.xAt p (Fin.last N)) (P2.dirac (Θ₁.cvMeanT Θπ mπT)) c) ^ 2) :=
    avg_sq_eq fun p c => by
      have hg := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v c)
        (hC.g ε _ _ _ _ _ _ (h.xAt_sub p (Fin.last N)) (h.cvMeanT_sub mπT))
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hg
      have ht := hπ.terminal p c
      linear_combination h.Y p c (Fin.last N) - hg + (1 - ε) * ht
  have hX : (fun i => (P : ℝ)⁻¹ * ∑ p, ∑ a,
        Θε.resX C T incr (fun j => P2.dirac (Θε.cvMean Θπ mπ j)) p i a ^ 2)
      = fun i => ε ^ 2 * ((P : ℝ)⁻¹ * ∑ p, ∑ a,
        Θ₁.resX C T incr (fun j => P2.dirac (Θ₁.cvMean Θπ mπ j)) p i a ^ 2) :=
    funext fun i => avg_sq_eq fun p a => resX_cv_lineComb hC hπ h p i a
  have hY : (fun i => (P : ℝ)⁻¹ * ∑ p, ∑ c,
        Θε.resY C T incr (fun j => P2.dirac (Θε.cvMean Θπ mπ j)) p i c ^ 2)
      = fun i => ε ^ 2 * ((P : ℝ)⁻¹ * ∑ p, ∑ c,
        Θ₁.resY C T incr (fun j => P2.dirac (Θ₁.cvMean Θπ mπ j)) p i c ^ 2) :=
    funext fun i => avg_sq_eq fun p c => resY_cv_lineComb hC hπ h p i c
  unfold cvEstimate estimate
  rw [h0, hT, hX, hY, ← Finset.mul₀_sup' (sq_nonneg ε), ← Finset.mul₀_sup' (sq_nonneg ε)]
  ring

end Scaling

end PathCand

end APosteriori
