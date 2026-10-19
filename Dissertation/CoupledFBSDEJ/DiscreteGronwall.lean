/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# Discrete Grönwall inequalities and the a-posteriori record

The discrete Grönwall inequalities for real sequences (forward, backward and exponential) and the
forward and backward estimates they give; and the record `Apost` of the squared `L²` quantities of
the a-posteriori estimate, with the true discrete error `Dπ` and the cumulative estimator `Eπ`.
Statement and equation numbers refer to the a-posteriori paper at `ef0fbc02`.

## Main definitions

* `Apost` — the squared `L²` quantities of the estimate.
* `Apost.Dpi`, `Apost.Epi` — the true discrete error (1.2) and the cumulative estimator (1.3).

## Main statements

* `gronwall_disc`, `gronwall_disc_bwd`, `gronwall_disc_exp` — the discrete Grönwall
  inequalities.
* `aux_forward_estimate`, `forward_estimate_uniform`, `backward_estimate_uniform` — the forward
  and backward estimates.
-/

noncomputable section
open scoped BigOperators

namespace Dissertation.CoupledFBSDEJ

/-! ## Discrete Grönwall

The real-sequence discrete Grönwall inequalities and the forward auxiliary estimate. -/

/-- Discrete Grönwall: `a_{i+1} ≤ (1+c) a_i + b_i` with `b ≥ 0`, `c ≥ 0` gives
`a_k ≤ (1+c)^k (a_0 + ∑_{i<k} b_i)`. -/
theorem gronwall_disc (a b : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hb : ∀ i, 0 ≤ b i)
    (hstep : ∀ i, a (i + 1) ≤ (1 + c) * a i + b i) :
    ∀ k, a k ≤ (1 + c) ^ k * (a 0 + ∑ i ∈ Finset.range k, b i) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1c : (1 : ℝ) ≤ 1 + c := by linarith
    have hpow1 : (1 : ℝ) ≤ (1 + c) ^ (k + 1) := one_le_pow₀ h1c
    calc a (k + 1)
        ≤ (1 + c) * a k + b k := hstep k
      _ ≤ (1 + c) * ((1 + c) ^ k * (a 0 + ∑ i ∈ Finset.range k, b i)) + b k := by
            have := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 + c); linarith
      _ = (1 + c) ^ (k + 1) * (a 0 + ∑ i ∈ Finset.range k, b i) + b k := by
            rw [pow_succ]; ring
      _ ≤ (1 + c) ^ (k + 1) * (a 0 + ∑ i ∈ Finset.range k, b i)
            + (1 + c) ^ (k + 1) * b k := by
            have hbk : b k ≤ (1 + c) ^ (k + 1) * b k := by nlinarith [hb k, hpow1]
            linarith
      _ = (1 + c) ^ (k + 1) * (a 0 + ∑ i ∈ Finset.range (k + 1), b i) := by
            rw [Finset.sum_range_succ]; ring

/-- **Backward discrete Grönwall**: `a_i ≤ (1+c) a_{i+1} + b_i` with `a, b ≥ 0`, `c ≥ 0` gives,
for `k ≤ M`, `a_k ≤ (1+c)^{M-k} (a_M + ∑_{i<M-k} b_{M-1-i})`. -/
theorem gronwall_disc_bwd (a b : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (M : ℕ)
    (hstep : ∀ i, a i ≤ (1 + c) * a (i + 1) + b i) :
    ∀ k, k ≤ M →
      a k ≤ (1 + c) ^ (M - k) * (a M + ∑ i ∈ Finset.range (M - k), b (M - 1 - i)) := by
  have hstep' : ∀ j, a (M - (j + 1)) ≤ (1 + c) * a (M - j) + b (M - 1 - j) := by
    intro j
    by_cases hjM : j + 1 ≤ M
    · have h1 : M - j = (M - (j + 1)) + 1 := by omega
      have h2 : M - 1 - j = M - (j + 1) := by omega
      rw [h1, h2]; exact hstep (M - (j + 1))
    · have h1 : M - (j + 1) = 0 := by omega
      have h2 : M - j = 0 := by omega
      rw [h1, h2]; nlinarith [ha 0, hb (M - 1 - j), mul_nonneg hc (ha 0)]
  have hg := gronwall_disc (fun j => a (M - j)) (fun j => b (M - 1 - j)) c hc
    (fun j => hb _) hstep'
  intro k hk
  have h := hg (M - k)
  rw [show M - (M - k) = k from by omega, Nat.sub_zero] at h
  exact h

/-- Discrete Grönwall in exponential form: `a_k ≤ exp(c k) (a_0 + ∑_{i<k} b_i)`. -/
theorem gronwall_disc_exp (a b : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (ha0 : 0 ≤ a 0)
    (hb : ∀ i, 0 ≤ b i) (hstep : ∀ i, a (i + 1) ≤ (1 + c) * a i + b i) :
    ∀ k, a k ≤ Real.exp (c * k) * (a 0 + ∑ i ∈ Finset.range k, b i) := by
  intro k
  have hAnn : 0 ≤ a 0 + ∑ i ∈ Finset.range k, b i := by
    have : (0 : ℝ) ≤ ∑ i ∈ Finset.range k, b i := Finset.sum_nonneg (fun i _ => hb i)
    linarith
  have hpow_le : (1 + c) ^ k ≤ Real.exp (c * k) := by
    have hexpc : (1 : ℝ) + c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
    calc (1 + c) ^ k ≤ (Real.exp c) ^ k := by
            have hb : (0 : ℝ) ≤ 1 + c := by linarith
            gcongr
      _ = Real.exp (c * k) := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc a k ≤ (1 + c) ^ k * (a 0 + ∑ i ∈ Finset.range k, b i) :=
          gronwall_disc a b c hc hb hstep k
    _ ≤ Real.exp (c * k) * (a 0 + ∑ i ∈ Finset.range k, b i) :=
          mul_le_mul_of_nonneg_right hpow_le hAnn

/-- **The forward estimate**: a sequence with `eX_{i+1} ≤ (1 + Cτ) eX_i + Cτ rhs_i`, `rhs ≥ 0`,
satisfies `eX_k ≤ (1 + Cτ)^k (eX_0 + ∑_{i<k} Cτ rhs_i)`. -/
theorem aux_forward_estimate (eX rhs : ℕ → ℝ) (C τ : ℝ) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hrhs : ∀ i, 0 ≤ rhs i)
    (hrec : ∀ i, eX (i + 1) ≤ (1 + C * τ) * eX i + C * τ * rhs i) :
    ∀ k, eX k ≤ (1 + C * τ) ^ k * (eX 0 + ∑ i ∈ Finset.range k, C * τ * rhs i) :=
  gronwall_disc eX (fun i => C * τ * rhs i) (C * τ) (mul_nonneg hC hτ)
    (fun i => mul_nonneg (mul_nonneg hC hτ) (hrhs i)) hrec

/-- **The forward estimate, uniformly in `k ≤ N`**: under the recursion of
`aux_forward_estimate`, `eX_k ≤ (1 + Cτ)^N (eX_0 + ∑_{i<N} Cτ rhs_i)` for every `k ≤ N`. -/
theorem forward_estimate_uniform (eX rhs : ℕ → ℝ) (C τ : ℝ) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hrhs : ∀ i, 0 ≤ rhs i) (hX0 : 0 ≤ eX 0)
    (hrec : ∀ i, eX (i + 1) ≤ (1 + C * τ) * eX i + C * τ * rhs i) (N : ℕ) :
    ∀ k, k ≤ N → eX k ≤ (1 + C * τ) ^ N * (eX 0 + ∑ i ∈ Finset.range N, C * τ * rhs i) := by
  intro k hk
  have h := aux_forward_estimate eX rhs C τ hC hτ hrhs hrec k
  have hbase : (1 : ℝ) ≤ 1 + C * τ := by nlinarith [mul_nonneg hC hτ]
  have hsum_le : (∑ i ∈ Finset.range k, C * τ * rhs i) ≤ ∑ i ∈ Finset.range N, C * τ * rhs i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun i _ _ => mul_nonneg (mul_nonneg hC hτ) (hrhs i))
  have hck : 0 ≤ eX 0 + ∑ i ∈ Finset.range k, C * τ * rhs i := by
    have : (0 : ℝ) ≤ ∑ i ∈ Finset.range k, C * τ * rhs i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg hC hτ) (hrhs i)
    linarith
  calc eX k ≤ (1 + C * τ) ^ k * (eX 0 + ∑ i ∈ Finset.range k, C * τ * rhs i) := h
    _ ≤ (1 + C * τ) ^ N * (eX 0 + ∑ i ∈ Finset.range N, C * τ * rhs i) := by gcongr

/-- **The backward estimate, uniformly in `k ≤ M`**: from `a_i ≤ (1 + c) a_{i+1} + b_i` with
`a, b ≥ 0` and `c ≥ 0`, `a_k ≤ (1 + c)^M (a_M + ∑_{i<M} b_i)` for every `k ≤ M`. -/
theorem backward_estimate_uniform (a b : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (M : ℕ)
    (hstep : ∀ i, a i ≤ (1 + c) * a (i + 1) + b i) :
    ∀ k, k ≤ M → a k ≤ (1 + c) ^ M * (a M + ∑ i ∈ Finset.range M, b i) := by
  intro k hk
  have h := gronwall_disc_bwd a b c hc ha hb M hstep k hk
  have hbase : (1 : ℝ) ≤ 1 + c := by linarith
  have hsum_le : (∑ i ∈ Finset.range (M - k), b (M - 1 - i))
      ≤ ∑ i ∈ Finset.range M, b (M - 1 - i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => hb _)
  have hrefl : (∑ i ∈ Finset.range M, b (M - 1 - i)) = ∑ i ∈ Finset.range M, b i :=
    Finset.sum_range_reflect b M
  have hak : 0 ≤ a M + ∑ i ∈ Finset.range (M - k), b (M - 1 - i) := by
    have : 0 ≤ ∑ i ∈ Finset.range (M - k), b (M - 1 - i) := Finset.sum_nonneg fun i _ => hb _
    linarith [ha M]
  calc a k ≤ (1 + c) ^ (M - k) * (a M + ∑ i ∈ Finset.range (M - k), b (M - 1 - i)) := h
    _ ≤ (1 + c) ^ M * (a M + ∑ i ∈ Finset.range M, b (M - 1 - i)) := by
        gcongr
        omega
    _ = (1 + c) ^ M * (a M + ∑ i ∈ Finset.range M, b i) := by rw [hrefl]

/-! ## The a-posteriori record

`Apost` records the squared `L²` quantities of the estimate: the energies of the error
`δ = Θ̂ − Θπ` of a candidate, the boundary residuals and the cumulative residual paths, from which
the true discrete error `Dπ` of Definition 3.10 and the cumulative estimator `Eπ` of
Definition 3.9 are formed. -/

/-- The squared `L²` quantities of the a-posteriori estimate on a grid of `N` steps, as
independent real numbers: neither the relation between the residual increments and the cumulative
residual paths nor the boundary identities are imposed. -/
structure Apost (N : ℕ) where
  /-- Uniform step `τ`. -/
  τ : ℝ
  /-- `E|δX_k|²` (forward error vs the exact discrete solution). -/
  eδX : Fin (N + 1) → ℝ
  /-- `E|δY_k|²`. -/
  eδY : Fin (N + 1) → ℝ
  /-- `E|δZ_i|²_F`. -/
  eδZ : Fin N → ℝ
  /-- `E‖δU_i‖²_{L²(ν)}`. -/
  eδU : Fin N → ℝ
  /-- `E|δM_N|²`. -/
  eδMN : ℝ
  /-- `E|r^X_0|²` (initial residual). -/
  erX0 : ℝ
  /-- `E|r^Y_T|²` (terminal residual). -/
  erYT : ℝ
  /-- `E|C^X_i|²` (the forward cumulative residual path (3.6)). -/
  eCX : Fin N → ℝ
  /-- `E|C^Y_i|²` (the backward cumulative residual path (3.7)). -/
  eCY : Fin N → ℝ
  /-- `E|ρ^X_i|²` (the local forward residual increment). -/
  eρX : Fin N → ℝ
  /-- `E|ρ^Y_i|²` (the local backward residual increment). -/
  eρY : Fin N → ℝ

namespace Apost
variable {N : ℕ} [NeZero N] (A : Apost N)

/-- **The true discrete error `Dπ`**, (1.2) and Definition 3.10. -/
noncomputable def Dpi : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty A.eδX + Finset.univ.sup' Finset.univ_nonempty A.eδY
    + (∑ i : Fin N, A.τ * (A.eδZ i + A.eδU i)) + A.eδMN

/-- **The cumulative estimator `Eπ`**, (1.3) and Definition 3.9. -/
noncomputable def Epi : ℝ :=
  A.erX0 + A.erYT + Finset.univ.sup' Finset.univ_nonempty A.eCX
    + Finset.univ.sup' Finset.univ_nonempty A.eCY

end Apost

end Dissertation.CoupledFBSDEJ
