/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridEfficiency
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# The energy of sums along a discrete filtration

For square-integrable increments `m_i`, `ℱ_{i+1}`-measurable with `E[m_i | ℱ_i] = 0` and
`E m_i² ≤ q`, the energy of `G_0 + ∑_{i < k} m_i` is at most `E G_0² + k q`; and for arbitrary
increments `d_i` with `E d_i² ≤ δ`,

`E |∑_{i < k} (d_i + m_i)|² ≤ 2 N² δ + 2 N q`.

## Main statements

* `integral_mul_eq_integral_mul_condExp` — testing against a variable of the past.
* `martingale_energy` — the energy of a sum of martingale increments.
* `integral_cum_add_sq_le` — the energy of a sum with a drift.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace APosteriori.SlopeChain

open APosteriori.CoupledFBSDEJ

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- `E[A F] = E[A E[F | m]]` for `A` measurable with respect to `m`. -/
theorem integral_mul_eq_integral_mul_condExp {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {A F : Ω → ℝ}
    (hA : MemLp A 2 P) (hAm : StronglyMeasurable[m] A) (hF : MemLp F 2 P) :
    ∫ ω, A ω * F ω ∂P = ∫ ω, A ω * (P[F | m]) ω ∂P := by
  have h := condExp_mul_of_stronglyMeasurable_left hAm (hA.integrable_mul hF)
    (hF.integrable one_le_two)
  exact (integral_condExp hm (f := A * F)).symm.trans (integral_congr_ae h)

variable {N : ℕ} {ℱ : Fin (N + 1) → MeasurableSpace Ω}

/-- **The energy of a sum of martingale increments.** -/
theorem martingale_energy (hle : ∀ i, ℱ i ≤ mΩ) (hmono : Monotone ℱ) {G : Fin (N + 1) → Ω → ℝ}
    {m : Fin N → Ω → ℝ} {q : ℝ} (h0 : MemLp (G 0) 2 P) (h0m : StronglyMeasurable[ℱ 0] (G 0))
    (hG : ∀ i : Fin N, G i.succ = fun ω => G i.castSucc ω + m i ω) (hm : ∀ i, MemLp (m i) 2 P)
    (hmm : ∀ i, StronglyMeasurable[ℱ i.succ] (m i))
    (hc : ∀ i, P[m i | ℱ i.castSucc] =ᵐ[P] 0) (hq : ∀ i, ∫ ω, m i ω ^ 2 ∂P ≤ q)
    (k : Fin (N + 1)) :
    MemLp (G k) 2 P ∧ StronglyMeasurable[ℱ k] (G k) ∧
      ∫ ω, G k ω ^ 2 ∂P ≤ ∫ ω, G 0 ω ^ 2 ∂P + k * q := by
  induction k using Fin.induction with
  | zero => exact ⟨h0, h0m, by simp⟩
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hmono' := hmono (Fin.castSucc_lt_succ (i := i)).le
    rw [hG]
    refine ⟨h1.add (hm i), (h2.mono hmono').add (hmm i), ?_⟩
    have hx : ∫ ω, G i.castSucc ω * m i ω ∂P = 0 := by
      rw [integral_mul_eq_integral_mul_condExp (hle _) h1 h2 (hm i)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hc i] with ω h
      rw [h]
      simp
    have e : ∀ ω, (G i.castSucc ω + m i ω) ^ 2
        = G i.castSucc ω ^ 2 + (2 * (G i.castSucc ω * m i ω) + m i ω ^ 2) := fun ω => by ring
    have i1 : Integrable (fun ω => G i.castSucc ω * m i ω) P := h1.integrable_mul (hm i)
    have i2 : Integrable (fun ω => 2 * (G i.castSucc ω * m i ω) + m i ω ^ 2) P :=
      (i1.const_mul 2).add (hm i).integrable_sq
    simp only [e]
    rw [integral_add h1.integrable_sq i2, integral_add (i1.const_mul 2) (hm i).integrable_sq,
      integral_const_mul, hx]
    have h4 := hq i
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_castSucc] at h3 ⊢
    linarith

/-- **The energy of a sum with a drift.** -/
theorem integral_cum_add_sq_le (hle : ∀ i, ℱ i ≤ mΩ) (hmono : Monotone ℱ)
    {d m : Fin N → Ω → ℝ} {δ q : ℝ} (hd : ∀ i, MemLp (d i) 2 P)
    (hδ : ∀ i, ∫ ω, d i ω ^ 2 ∂P ≤ δ) (hm : ∀ i, MemLp (m i) 2 P)
    (hmm : ∀ i, StronglyMeasurable[ℱ i.succ] (m i))
    (hc : ∀ i, P[m i | ℱ i.castSucc] =ᵐ[P] 0) (hq : ∀ i, ∫ ω, m i ω ^ 2 ∂P ≤ q) (hq0 : 0 ≤ q)
    (k : Fin (N + 1)) :
    ∫ ω, cum (fun i => d i ω + m i ω) k ^ 2 ∂P ≤ 2 * (N ^ 2 * δ) + 2 * (N * q) := by
  have hk : ((k : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.lt_succ_iff.1 k.isLt)
  obtain ⟨h1, -, h2⟩ := martingale_energy hle hmono (G := fun k ω => cum (fun i => m i ω) k)
    (P := P) (q := q) (by simp) (by simpa using stronglyMeasurable_const)
    (fun i => funext fun ω => cum_succ _ i) hm hmm hc hq k
  have hds : MemLp (fun ω => cum (fun i => d i ω) k) 2 P := memLp_finsetSum _ fun i _ => hd _
  have i3 : Integrable (fun ω => ∑ i, d i ω ^ 2) P :=
    integrable_finsetSum _ fun i _ => (hd i).integrable_sq
  have h3 : ∫ ω, cum (fun i => d i ω) k ^ 2 ∂P ≤ N ^ 2 * δ := by
    have h4 : ∀ ω, cum (fun i => d i ω) k ^ 2 ≤ N * ∑ i, d i ω ^ 2 := fun ω => by
      have h5 : cum (fun i => d i ω) k ^ 2 ≤ k * cum (fun i => d i ω ^ 2) k := by
        unfold cum
        refine (sq_sum_le_card_mul_sum_sq).trans (le_of_eq ?_)
        simp
      refine h5.trans (mul_le_mul hk (cum_le_sum (fun i => sq_nonneg _) k)
        (cum_nonneg (fun i => sq_nonneg _) k) (Nat.cast_nonneg N))
    refine (integral_mono hds.integrable_sq (i3.const_mul _) h4).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hd i).integrable_sq, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => hδ i).trans ?_)
      (Nat.cast_nonneg N)
    simp
  have h5 : ∫ ω, cum (fun i => d i ω + m i ω) k ^ 2 ∂P
      ≤ ∫ ω, (2 * cum (fun i => d i ω) k ^ 2 + 2 * cum (fun i => m i ω) k ^ 2) ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((hds.integrable_sq.const_mul 2).add (h1.integrable_sq.const_mul 2)) (ae_of_all _ fun ω => ?_)
    simp only [cum_add]
    nlinarith [sq_nonneg (cum (fun i => d i ω) k - cum (fun i => m i ω) k)]
  rw [integral_add (hds.integrable_sq.const_mul 2) (h1.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at h5
  have h6 := mul_le_mul_of_nonneg_right hk hq0
  simp only [cum_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
    zero_add] at h2
  linarith

end APosteriori.SlopeChain
