/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib

/-!
# Discrete Grönwall inequalities and the a-posteriori record

The real-sequence discrete Grönwall inequalities (forward, backward and exponential) and the
forward and backward estimates they give; and the record `Apost` of squared-`L²` a-posteriori
quantities, with the discrete error `Dπ` and the cumulative estimator `Eπ`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory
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

/-- **Backward** discrete Grönwall (Prop 1 engine): `a_i ≤ (1+c) a_{i+1} + b_i`
gives, for `k ≤ M`, `a_k ≤ (1+c)^{M-k} (a_M + ∑_{i<M-k} b_{M-1-i})`. Proved by
reflecting the index onto `gronwall_disc`. -/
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

/-- The `exp` form (the paper's `e^{CT}` shape):
`a_k ≤ exp(c·k) (a_0 + ∑_{i<k} b_i)`. -/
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

/-- **Proposition 2 (forward estimate), abstract form.** Any nonnegative energy
sequence `eX` whose per-step forward recursion holds obeys the Grönwall bound.
The genuine forward error `E|δX_k|²` instantiates `eX`, `rhs i` the `(Y,Z,U)`
energy, and `C·τ` the Lipschitz/Young constant. -/
theorem aux_forward_estimate (eX rhs : ℕ → ℝ) (C τ : ℝ) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hrhs : ∀ i, 0 ≤ rhs i)
    (hrec : ∀ i, eX (i + 1) ≤ (1 + C * τ) * eX i + C * τ * rhs i) :
    ∀ k, eX k ≤ (1 + C * τ) ^ k * (eX 0 + ∑ i ∈ Finset.range k, C * τ * rhs i) :=
  gronwall_disc eX (fun i => C * τ * rhs i) (C * τ) (mul_nonneg hC hτ)
    (fun i => mul_nonneg (mul_nonneg hC hτ) (hrhs i)) hrec

/-- **Forward estimate, uniform-in-`k` form (eq 30).** The
`max_i`-shape the paper uses: the `k`-indexed Grönwall bound is monotone in `k`, so
every `k ≤ N` is controlled by the single `N`-uniform right-hand side
`(1+Cτ)^N (E|δX₀|² + ∑τ·rhsᵢ)`. (The `(1+Cτ)^N ≤ e^{CT}` step is `gronwall_disc_exp`.)
The per-step recursion `hrec` is the forward difference equation + Lipschitz + the
Brownian/jump isometries. -/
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

/-- **Backward estimate, uniform-in-`k` form (eq 31).** The backward
analogue: from the backward per-step recursion (the backward difference equation +
Lipschitz + isometries + `M`-orthogonality, with `E|δM_N|² = ∑E|ΔδMᵢ|²`), the
reflected Grönwall bound (`gronwall_disc_bwd`) is monotone, so every `k ≤ M` is
controlled by `(1+c)^M (a_M + ∑bᵢ)` (the reversed partial sum collapses to the full
sum via `Finset.sum_range_reflect`). -/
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

/-! ## Definition 1 — the cumulative a-posteriori estimator (Theorem 1)

`Apost` bundles the squared-`L²` quantities of §3: the error `δ = Θ̂ - Θπ`
energies, the boundary residuals, and the cumulative residual paths. `Dπ` (eq 9)
is the true discrete error; `Eπ` (eq 8) the computable estimator. -/

/-- Abstract a-posteriori data (squared-`L²` quantities), paper Def 1 / §3. All fields are
independent reals/sequences with NO enforced invariants: the increment↔cumulative relation
(`eC = ∑ eρ`) and the boundary identities (`eδX 0 = erX0`, `eδY_N = erYT`) are not structural —
they are supplied as hypotheses where used.
`eδMN` is the *terminal* martingale energy `E|δM_N|²`. -/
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
  /-- `E|C^X_i|²` (forward cumulative residual path, eq (10)). -/
  eCX : Fin N → ℝ
  /-- `E|C^Y_i|²` (backward cumulative residual path, eq (11)). -/
  eCY : Fin N → ℝ
  /-- `E|ρ^X_i|²` (local forward residual increment, App C). -/
  eρX : Fin N → ℝ
  /-- `E|ρ^Y_i|²` (local backward residual increment, App C). -/
  eρY : Fin N → ℝ

namespace Apost
variable {N : ℕ} [NeZero N] (A : Apost N)

/-- **True discrete error `Dπ`** (paper eq (13)). -/
noncomputable def Dpi : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty A.eδX + Finset.univ.sup' Finset.univ_nonempty A.eδY
    + (∑ i : Fin N, A.τ * (A.eδZ i + A.eδU i)) + A.eδMN

/-- **Cumulative a-posteriori estimator `Eπ`** (paper eq (12)). -/
noncomputable def Epi : ℝ :=
  A.erX0 + A.erYT + Finset.univ.sup' Finset.univ_nonempty A.eCX
    + Finset.univ.sup' Finset.univ_nonempty A.eCY

end Apost

end Dissertation.CoupledFBSDEJ
