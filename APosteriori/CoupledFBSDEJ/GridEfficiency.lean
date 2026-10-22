/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridStochasticInputs
import Mathlib.Algebra.Order.Chebyshev

/-!
# Cumulative sums, node martingale differences and the efficiency constant

The tools of the efficiency estimate `Eπ ≤ C_eff Dπ` of a candidate against the exact discrete
solution (`HVecTuple.efficiency`). Subtracting the exact scheme from the candidate's residuals
gives the residual identities `Cˣᵢ = δXᵢ₊₁ − δX₀ − ∑_{j ≤ i} (τ δbⱼ + δsⱼ·Vⱼ)` and
`Cʸᵢ = δYᵢ₊₁ − δY₀ + ∑_{j ≤ i} (τ δfⱼ − δZⱼ·Vⱼ) − δMᵢ₊₁`; the increments and the martingale
differences are orthogonal across nodes, so their cumulative energies are the sums of the per-node
energies; Cauchy–Schwarz bounds the drift sums; and the Lipschitz bounds on the coefficient
differences close the estimate with the constant `C_eff(L, T)`.

## Main definitions

* `cum` — cumulative sums over the nodes.
* `IsNodeMartingaleDifference` — node increments orthogonal to the past and adapted to the next
  node.
* `GridTuple.effConst` — the efficiency constant `C_eff(L, T)`.

## Main statements

* `cum_succ`, `cum_telescope` — the recursion and the telescoping of cumulative sums.
* `IsNodeMartingaleDifference.norm_cum_sq` — the energy of the cumulative sums of node martingale
  differences.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

section Cum

variable {V : Type*} [AddCommGroup V] {N : ℕ}

/-- The cumulative sums `∑_{j < i} F j` of a family indexed by the nodes. -/
def cum (F : Fin N → V) (i : Fin (N + 1)) : V :=
  ∑ j : Fin (i : ℕ), F ⟨j, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ i.isLt)⟩

@[simp] theorem cum_zero (F : Fin N → V) : cum F 0 = 0 := by simp [cum]

/-- `cum F (i + 1) = cum F i + F i`. -/
theorem cum_succ (F : Fin N → V) (i : Fin N) : cum F i.succ = cum F i.castSucc + F i :=
  Fin.sum_univ_castSucc fun j : Fin ((i : ℕ) + 1) => F ⟨j, Nat.lt_of_lt_of_le j.isLt i.isLt⟩

theorem cum_last (F : Fin N → V) : cum F (Fin.last N) = ∑ j, F j := rfl

theorem cum_add (F G : Fin N → V) (i : Fin (N + 1)) :
    cum (fun j => F j + G j) i = cum F i + cum G i := Finset.sum_add_distrib

theorem cum_sub (F G : Fin N → V) (i : Fin (N + 1)) :
    cum (fun j => F j - G j) i = cum F i - cum G i := Finset.sum_sub_distrib _ _

theorem cum_smul {R : Type*} [Semiring R] [Module R V] (c : R) (F : Fin N → V) (i : Fin (N + 1)) :
    cum (fun j => c • F j) i = c • cum F i := Finset.smul_sum.symm

/-- The cumulative sum of the increments of `G` is `G i − G 0`. -/
theorem cum_telescope (G : Fin (N + 1) → V) (i : Fin (N + 1)) :
    cum (fun j => G j.succ - G j.castSucc) i = G i - G 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => rw [cum_succ, ih]; abel

theorem cum_mono {F : Fin N → ℝ} (hF : ∀ j, 0 ≤ F j) : Monotone (cum F) :=
  Fin.monotone_iff_le_succ.mpr fun i => by rw [cum_succ]; linarith [hF i]

theorem cum_le_sum {F : Fin N → ℝ} (hF : ∀ j, 0 ≤ F j) (i : Fin (N + 1)) :
    cum F i ≤ ∑ j, F j := by
  rw [← cum_last]
  exact cum_mono hF (Fin.le_last i)

theorem cum_nonneg {F : Fin N → ℝ} (hF : ∀ j, 0 ≤ F j) (i : Fin (N + 1)) : 0 ≤ cum F i :=
  Finset.sum_nonneg fun _ _ => hF _

/-- Cauchy–Schwarz for cumulative sums: `‖∑_{j<i} v j‖² ≤ i ∑_{j<i} ‖v j‖²`. -/
theorem norm_cum_sq_le_card_mul {W : Type*} [SeminormedAddCommGroup W] (v : Fin N → W)
    (i : Fin (N + 1)) : ‖cum v i‖ ^ 2 ≤ (i : ℕ) * cum (fun j => ‖v j‖ ^ 2) i := by
  unfold cum
  calc ‖∑ j : Fin (i : ℕ), v ⟨j, _⟩‖ ^ 2
      ≤ (∑ j : Fin (i : ℕ), ‖v ⟨j, _⟩‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (Finset.univ : Finset (Fin (i : ℕ))).card * ∑ j : Fin (i : ℕ), ‖v ⟨j, _⟩‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = (i : ℕ) * ∑ j : Fin (i : ℕ), ‖v ⟨j, _⟩‖ ^ 2 := by simp

end Cum

section Hilbert

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_add_sq_le_two (x y : V) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have := parallelogram_law_with_norm ℝ x y
  nlinarith [sq_nonneg ‖x - y‖]

theorem norm_sub_sq_le_two (x y : V) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [sub_eq_add_neg]
  simpa using norm_add_sq_le_two x (-y)

theorem norm_sub_sub_sub_sq_le (a b c d : V) :
    ‖a - b - c - d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : a - b - c - d = (a - b) - (c + d) := by abel
  rw [h1]
  have h2 := norm_sub_sq_le_two (a - b) (c + d)
  have h3 := norm_sub_sq_le_two a b
  have h4 := norm_add_sq_le_two c d
  nlinarith

theorem norm_sub_add_sub_sq_le (a b c d : V) :
    ‖a - b + c - d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : a - b + c - d = a - b - (-c) - d := by abel
  rw [h1]
  simpa [norm_neg] using norm_sub_sub_sub_sq_le a b (-c) d

end Hilbert

section MartingaleDifference

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N : ℕ}

/-- A family of node increments in `L²`, orthogonal to the node σ-algebra and adapted to the next
one. -/
structure IsNodeMartingaleDifference (ℱ : Fin (N + 1) → MeasurableSpace Ω)
    (m : Fin N → Lp ℝ 2 μ) : Prop where
  orth : ∀ (j : Fin N) {A : Ω → ℝ} (hA : MemLp A 2 μ), StronglyMeasurable[ℱ j.castSucc] A →
    inner ℝ (hA.toLp A) (m j) = 0
  adapted : ∀ j : Fin N, ∃ g : Ω → ℝ, StronglyMeasurable[ℱ j.succ] g ∧ (m j : Ω → ℝ) =ᵐ[μ] g

namespace IsNodeMartingaleDifference
open APosteriori

variable {ℱ : Fin (N + 1) → MeasurableSpace Ω} {m m' : Fin N → Lp ℝ 2 μ}

theorem sub (h : IsNodeMartingaleDifference ℱ m) (h' : IsNodeMartingaleDifference ℱ m') :
    IsNodeMartingaleDifference ℱ fun j => m j - m' j where
  orth j _ hA hAm := by rw [inner_sub_right, h.orth j hA hAm, h'.orth j hA hAm, sub_zero]
  adapted j := by
    obtain ⟨g, hg, hgm⟩ := h.adapted j
    obtain ⟨g', hg', hgm'⟩ := h'.adapted j
    exact ⟨g - g', hg.sub hg', (Lp.coeFn_sub _ _).trans (hgm.sub hgm')⟩

theorem inner_eq_zero_of_lt (hmono : Monotone ℱ) (h : IsNodeMartingaleDifference ℱ m)
    {i j : Fin N} (hij : i < j) : inner ℝ (m i) (m j) = 0 := by
  obtain ⟨g, hg, hgm⟩ := h.adapted i
  have hmem : MemLp g 2 μ := (Lp.memLp (m i)).ae_eq hgm
  have heq : hmem.toLp g = m i := Lp.ext (hmem.coeFn_toLp.trans hgm.symm)
  rw [← heq]
  exact h.orth j hmem (hg.mono (hmono (Fin.succ_le_castSucc_iff.mpr hij)))

theorem inner_eq_zero_of_ne (hmono : Monotone ℱ) (h : IsNodeMartingaleDifference ℱ m)
    {i j : Fin N} (hij : i ≠ j) : inner ℝ (m i) (m j) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h.inner_eq_zero_of_lt hmono hlt
  · rw [real_inner_comm]
    exact h.inner_eq_zero_of_lt hmono hgt

/-- The energy of a cumulative sum of node martingale differences is the cumulative sum of the
energies. -/
theorem norm_cum_sq (hmono : Monotone ℱ) (h : IsNodeMartingaleDifference ℱ m)
    (i : Fin (N + 1)) : ‖cum m i‖ ^ 2 = cum (fun j => ‖m j‖ ^ 2) i := by
  unfold cum
  exact norm_sum_sq_of_pairwise_inner_eq_zero _ _ fun a _ b _ hab =>
    h.inner_eq_zero_of_ne hmono fun e => hab (Fin.ext (Fin.mk.inj e))

end IsNodeMartingaleDifference

end MartingaleDifference

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {N d : ℕ}

namespace GridTuple
open APosteriori

/-! ### Efficiency -/

section Efficiency

/-- The efficiency constant `C_eff(L, T)`. -/
noncomputable def effConst (L T : ℝ) : ℝ :=
  1 + 2 * (1 + L) + 4 * (2 + (T + 1) * (2 * T + 1) * L) + 4 * (5 + 2 * T * (2 * T + 1) * L)

end Efficiency

end GridTuple

end APosteriori.CoupledFBSDEJ
