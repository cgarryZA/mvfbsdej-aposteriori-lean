/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkCentred
import APosteriori.KernelEffectivity

/-!
# The centred linear benchmark has no offset on every grid

§6.1.1 of the a-posteriori paper. The means `x̄ₖ = 𝔼Xₖ`, `ȳₖ = 𝔼Yₖ` of an exact discrete solution
of the linear benchmark solve the two-point system

`x̄_{i+1} = x̄ᵢ + τ (ā G⁺G x̄ᵢ − β₁ Gᵀ ȳᵢ)`, `ȳ_{i+1} = ȳᵢ − τ (β₂ + c̄) G x̄ᵢ`,
`ȳ_N = (1 + Ḡ) G x̄_N`.

For a centred initial datum, `x̄₀ = 0`, and nonnegative coefficients this system has only the zero
solution, on every grid. Along an eigenvector `u` of `G Gᵀ` with eigenvalue `λ`, the coordinates
`ξₖ = ⟨u, G x̄ₖ⟩` and `ηₖ = ⟨u, ȳₖ⟩` solve the scalar system

`ξ_{i+1} = (1 + τ ā) ξᵢ − τ β₁ λ ηᵢ`, `η_{i+1} = ηᵢ − τ (β₂ + c̄) ξᵢ`, `η_N = (1 + Ḡ) ξ_N`,
`ξ₀ = 0`,

since `G G⁺G = G`. Backward induction gives `ηₖ = qₖ ξₖ` with `q_N = 1 + Ḡ ≥ 0` and
`qᵢ = (q_{i+1} (1 + τ ā) + τ (β₂ + c̄)) / (1 + τ β₁ λ q_{i+1}) ≥ 0`, so forward induction from
`ξ₀ = 0` gives `ξ ≡ 0` and `η ≡ 0`. Hence `ȳ ≡ 0` and `G x̄ ≡ 0`, so `G⁺G x̄ ≡ 0` and the forward
equation gives `x̄ ≡ 0`. Taking expectations in `Yₖ = Pₖ Xₖ + pₖ` then gives `pₖ = 0`.

## Main statements

* `meanMode_eq_zero` — the scalar two-point system has only the zero solution.
* `benchMean_eq_zero` — the mean system of the benchmark has only the zero solution.
* `HVecTuple.Y_ae_eq_riccatiMat_of_centred_of_nonneg` — for a centred initial datum and
  nonnegative coefficients, every exact solution has `Yₖ = Pₖ Xₖ` at every node, on every grid.
-/

open MeasureTheory Filter Matrix WithLp MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### The scalar two-point system -/

/-- **The scalar two-point system has only the zero solution**: for `a, b, k, g ≥ 0`, if
`ξ₀ = 0`, `ξ_{i+1} = a ξᵢ − b ηᵢ`, `η_{i+1} = ηᵢ − k ξᵢ` and `η_N = g ξ_N`, then `ξ = η = 0`. -/
theorem meanMode_eq_zero {N : ℕ} {a b k g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hg : 0 ≤ g) {ξ η : Fin (N + 1) → ℝ} (h0 : ξ 0 = 0)
    (hξ : ∀ i : Fin N, ξ i.succ = a * ξ i.castSucc - b * η i.castSucc)
    (hη : ∀ i : Fin N, η i.succ = η i.castSucc - k * ξ i.castSucc)
    (hN : η (Fin.last N) = g * ξ (Fin.last N)) (i : Fin (N + 1)) : ξ i = 0 ∧ η i = 0 := by
  have hq : ∀ j : Fin (N + 1), ∃ q, 0 ≤ q ∧ η j = q * ξ j := by
    intro j
    induction j using Fin.reverseInduction with
    | last => exact ⟨g, hg, hN⟩
    | cast j ih =>
      obtain ⟨q, hq0, hqj⟩ := ih
      have hpos : 0 < 1 + q * b := by positivity
      refine ⟨(q * a + k) / (1 + q * b), by positivity, ?_⟩
      rw [hη j, hξ j] at hqj
      rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
      linear_combination hqj
  have hx : ∀ j : Fin (N + 1), ξ j = 0 := by
    intro j
    induction j using Fin.induction with
    | zero => exact h0
    | succ j ih =>
      obtain ⟨q, -, hqj⟩ := hq j.castSucc
      rw [hξ j, hqj, ih]
      ring
  obtain ⟨q, -, hqi⟩ := hq i
  exact ⟨hx i, by rw [hqi, hx i, mul_zero]⟩

/-! ### The mean system of the benchmark -/

section MeanSystem

/-- `∑ₐ uₐ (r gₐ − s zₐ) = r ∑ₐ uₐ gₐ − s ∑ₐ uₐ zₐ`. -/
theorem sum_mul_sub {ι : Type*} [Fintype ι] (u g z : ι → ℝ) (r s : ℝ) :
    ∑ a, u a * (r * g a - s * z a) = r * ∑ a, u a * g a - s * ∑ a, u a * z a := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `∑ₐ uₐ (Xₐ + τ (ā Pₐ − β Sₐ)) = ∑ₐ uₐ Xₐ + τ ā ∑ₐ uₐ Pₐ − τ β ∑ₐ uₐ Sₐ`. -/
theorem sum_mul_step {ι : Type*} [Fintype ι] (u X P S : ι → ℝ) (τ abar β : ℝ) :
    ∑ a, u a * (X a + τ * (abar * P a - β * S a))
      = ∑ a, u a * X a + τ * abar * ∑ a, u a * P a - τ * β * ∑ a, u a * S a := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

variable {N n m : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {τ abar cbar Gbar β₁ β₂ : ℝ}

/-- **The mean system of the linear benchmark has only the zero solution**: for `τ, ā, β₁ ≥ 0`,
`β₂ + c̄ ≥ 0` and `1 + Ḡ ≥ 0`, if `x̄₀ = 0`,
`x̄_{i+1} = x̄ᵢ + τ (ā G⁺G x̄ᵢ − β₁ Gᵀ ȳᵢ)`, `ȳ_{i+1} = ȳᵢ − τ (β₂ + c̄) G x̄ᵢ` and
`ȳ_N = (1 + Ḡ) G x̄_N`, coordinatewise, then `x̄ = 0` and `ȳ = 0`. -/
theorem benchMean_eq_zero (hτ : 0 ≤ τ) (habar : 0 ≤ abar) (hβ₁ : 0 ≤ β₁)
    (hκ : 0 ≤ β₂ + cbar) (hGbar : 0 ≤ 1 + Gbar) {x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    {y : Fin (N + 1) → Fin m → ℝ} (h0 : ∀ a, x 0 a = 0)
    (hx : ∀ (i : Fin N) (a : Fin n), x i.succ a = x i.castSucc a
      + τ * (abar * kerPerpProj G (x i.castSucc) a - β₁ * ∑ c, G c a * y i.castSucc c))
    (hy : ∀ (i : Fin N) (c : Fin m), y i.succ c = y i.castSucc c
      - τ * ((β₂ + cbar) * ∑ a, G c a * x i.castSucc a))
    (hN : ∀ c, y (Fin.last N) c = (1 + Gbar) * ∑ a, G c a * x (Fin.last N) a) :
    (∀ k a, x k a = 0) ∧ ∀ k c, y k c = 0 := by
  obtain ⟨E⟩ := exists_eigenData G
  -- the coordinates along the eigenvectors
  set gx : Fin (N + 1) → Fin m → ℝ := fun k c => ∑ a, G c a * x k a with hgx
  set ξ : Fin m → Fin (N + 1) → ℝ := fun j k => ∑ c, E.U c j * gx k c with hξ
  set η : Fin m → Fin (N + 1) → ℝ := fun j k => ∑ c, E.U c j * y k c with hη
  have hGP : ∀ (k : Fin (N + 1)) (c : Fin m),
      ∑ a, G c a * kerPerpProj G (x k) a = gx k c := fun k c => by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v c) (GX_kerPerpProj G (x k))
    simpa only [GX_apply] using h
  have hgx_succ : ∀ (i : Fin N) (c : Fin m), gx i.succ c = (1 + τ * abar) * gx i.castSucc c
      - τ * β₁ * ∑ c', (∑ a, G c a * G c' a) * y i.castSucc c' := fun i c => by
    have h2 : ∑ a, G c a * ∑ c', G c' a * y i.castSucc c'
        = ∑ c', (∑ a, G c a * G c' a) * y i.castSucc c' := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun a _ => by ring
    calc gx i.succ c = ∑ a, G c a * (x i.castSucc a + τ * (abar * kerPerpProj G (x i.castSucc) a
          - β₁ * ∑ c', G c' a * y i.castSucc c')) :=
          Finset.sum_congr rfl fun a _ => by rw [hx i a]
      _ = ∑ a, G c a * x i.castSucc a + τ * abar * ∑ a, G c a * kerPerpProj G (x i.castSucc) a
          - τ * β₁ * ∑ a, G c a * ∑ c', G c' a * y i.castSucc c' := sum_mul_step _ _ _ _ _ _ _
      _ = _ := by rw [h2, hGP]; ring
  -- the scalar systems along the eigenvectors
  have hmode : ∀ j : Fin m, ∀ k, ξ j k = 0 ∧ η j k = 0 := by
    intro j
    refine meanMode_eq_zero (a := 1 + τ * abar) (b := τ * β₁ * E.lam j) (k := τ * (β₂ + cbar))
      (g := 1 + Gbar) (by positivity) (mul_nonneg (mul_nonneg hτ hβ₁) (E.lam_nonneg j))
      (mul_nonneg hτ hκ) hGbar ?_ (fun i => ?_) (fun i => ?_) ?_
    · simp [hξ, hgx, h0]
    · have h3 : ∑ c, E.U c j * ∑ c', (∑ a, G c a * G c' a) * y i.castSucc c'
          = E.lam j * ∑ c', E.U c' j * y i.castSucc c' := by
        simp_rw [E.sum_GGt_mul]
        exact E.sum_Ut_U (fun k => E.lam k * ∑ c', E.U c' k * y i.castSucc c') j
      calc ξ j i.succ = ∑ c, E.U c j * ((1 + τ * abar) * gx i.castSucc c
            - τ * β₁ * ∑ c', (∑ a, G c a * G c' a) * y i.castSucc c') :=
            Finset.sum_congr rfl fun c _ => by rw [hgx_succ i c]
        _ = (1 + τ * abar) * ∑ c, E.U c j * gx i.castSucc c
            - τ * β₁ * ∑ c, E.U c j * ∑ c', (∑ a, G c a * G c' a) * y i.castSucc c' :=
            sum_mul_sub _ _ _ _ _
        _ = _ := by rw [h3]; ring
    · calc η j i.succ = ∑ c, E.U c j * (1 * y i.castSucc c - τ * (β₂ + cbar) * gx i.castSucc c) :=
            Finset.sum_congr rfl fun c _ => by rw [hy i c]; ring
        _ = _ := by rw [sum_mul_sub]; ring
    · calc η j (Fin.last N) = ∑ c, E.U c j * ((1 + Gbar) * gx (Fin.last N) c - 0 * y 0 c) :=
            Finset.sum_congr rfl fun c _ => by rw [hN c]; ring
        _ = _ := by rw [sum_mul_sub]; ring
  -- back to the original coordinates
  have hy0 : ∀ k c, y k c = 0 := fun k c => by
    rw [← E.sum_U_Ut (y k) c]
    exact Finset.sum_eq_zero fun j _ => by
      have := (hmode j k).2
      simp only [hη] at this
      rw [this, mul_zero]
  have hgx0 : ∀ k c, gx k c = 0 := fun k c => by
    rw [← E.sum_U_Ut (gx k) c]
    exact Finset.sum_eq_zero fun j _ => by
      have := (hmode j k).1
      simp only [hξ] at this
      rw [this, mul_zero]
  have hP0 : ∀ k, kerPerpProj G (x k) = 0 := fun k => by
    have hGx : GX G (x k) = GX G 0 := by
      refine PiLp.ext fun c => ?_
      rw [map_zero, GX_apply]
      exact hgx0 k c
    rw [kerPerpProj_eq_of_GX_eq hGx, map_zero]
  have hx0 : ∀ k a, x k a = 0 := by
    intro k
    induction k using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      intro a
      rw [hx i a, ih a, hP0]
      simp [hy0]
  exact ⟨hx0, hy0⟩

end MeanSystem

/-! ### The exact solutions of the benchmark -/

section Bench

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n m : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν} {T : ℝ}

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Θ : HVecTuple D n m}

/-- **The means of an exact solution of the benchmark vanish on every grid** for a centred
initial datum and `ā, β₁ ≥ 0`, `β₂ + c̄ ≥ 0`, `1 + Ḡ ≥ 0`. -/
theorem integral_eq_zero_of_centred_of_nonneg (habar : 0 ≤ abar) (hβ₁ : 0 ≤ β₁)
    (hκ : 0 ≤ β₂ + cbar) (hGbar : 0 ≤ 1 + Gbar) (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    (h0 : ∀ a, ∫ ω, (Θ.fwd a).X 0 ω ∂μ = 0) :
    (∀ a k, ∫ ω, (Θ.fwd a).X k ω ∂μ = 0) ∧ ∀ c k, ∫ ω, (Θ.bwd c).Y k ω ∂μ = 0 := by
  obtain ⟨hx, hy⟩ := benchMean_eq_zero (N := N) (G := G) (τ := D.τ) (abar := abar)
    (cbar := cbar) (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) D.τ_pos.le habar hβ₁ hκ hGbar
    (x := Θ.xMean) (y := fun k c => ∫ ω, (Θ.bwd c).Y k ω ∂μ) (fun a => by simpa [xMean] using h0 a)
    (fun i a => by simpa [xMean] using integral_X_succ_of_benchCoeffs hs hf i a)
    (fun i c => by simpa [xMean] using integral_Y_succ_of_benchCoeffs hs hf i c)
    (fun c => by simpa [xMean] using integral_Y_last_of_benchCoeffs hs hf c)
  exact ⟨fun a k => by simpa [xMean] using hx k a, fun c k => hy k c⟩

/-- **The centred benchmark has no offset on every grid**: for `ā, c̄, Ḡ, β₁, β₂ ≥ 0`, every
exact solution of the linear benchmark with a centred initial datum has `Yₖ = Pₖ Xₖ` almost
surely at every node, `Pₖ` the matrix Riccati recursion. -/
theorem Y_ae_eq_riccatiMat_of_centred_of_nonneg (habar : 0 ≤ abar) (hcbar : 0 ≤ cbar)
    (hGbar : 0 ≤ Gbar) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    (h0 : ∀ a, ∫ ω, (Θ.fwd a).X 0 ω ∂μ = 0) (k : Fin (N + 1)) (c : Fin m) :
    (Θ.bwd c).Y k =ᵐ[μ] fun ω => ∑ a, riccatiMat G β₁ β₂ D.τ N k c a * (Θ.fwd a).X k ω := by
  obtain ⟨hx, hy⟩ := integral_eq_zero_of_centred_of_nonneg habar hβ₁ (by linarith)
    (by linarith) hs hf h0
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
