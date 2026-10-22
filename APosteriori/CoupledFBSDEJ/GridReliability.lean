/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridStability

/-!
# Cumulative sums in `L²` and the arithmetic of the reliability bound

Finite and cumulative sums in `L²` are almost everywhere the corresponding sums of the
representatives, and `MeasureTheory.MemLp.toLp` commutes with cumulative sums. The stability
constant is nonnegative, and the closing arithmetic of the reliability bound (Theorem 4.1(ii))
combines the triangle inequality `sX ≤ 2 cX + 2 Xm`, `sY ≤ 2 cY + 2 Ym`, a stability estimate
`Xm + Ym + S + M ≤ Cs (r₀ + ζ + P)` and the bounds `P ≤ 3 L T (cX + cY)`,
`ζ ≤ 4 (cY + r_T + L cX)` into
`sX + sY + S + M ≤ (4 + 2 Cs (9 + 4 L + 6 L T)) (r₀ + r_T + cX + cY)`.

## Main statements

* `Lp.coeFn_finset_sum`, `coeFn_cum`, `toLp_cum`, `memLp_cum` — finite and cumulative sums in
  `L²`.
* `stabConst_nonneg` — the stability constant is nonnegative.
* `reliability_arith` — the closing arithmetic of the reliability bound.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section LpSums

/-- A finite sum in `L²` is almost everywhere the finite sum of the representatives. -/
theorem Lp.coeFn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ j ∈ s, f j : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω => ∑ j ∈ s, (f j : Ω → ℝ) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with ω h
    simpa using h
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with ω h1 h2
    simp only [h1, Pi.add_apply, h2, Finset.sum_insert hi]

/-- The cumulative sum in `L²` is almost everywhere the cumulative sum of the representatives. -/
theorem coeFn_cum {N : ℕ} (v : Fin N → Lp ℝ 2 μ) (i : Fin (N + 1)) :
    ((cum v i : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] cum (fun j => (v j : Ω → ℝ)) i := by
  unfold cum
  filter_upwards [Lp.coeFn_finset_sum Finset.univ fun j : Fin (i : ℕ) =>
    v ⟨j, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ i.isLt)⟩] with ω h
  rw [h, Finset.sum_apply]

/-- `MemLp.toLp` of a cumulative sum of functions is the cumulative sum of their classes. -/
theorem toLp_cum {N : ℕ} (F : Fin N → Ω → ℝ) (hF : ∀ j, MemLp (F j) 2 μ) (i : Fin (N + 1))
    (hc : MemLp (cum F i) 2 μ) :
    hc.toLp (cum F i) = cum (fun j => (hF j).toLp (F j)) i := by
  refine Lp.ext ?_
  have h3 : ∀ᵐ ω ∂μ, ∀ j : Fin N, ((hF j).toLp (F j) : Ω → ℝ) ω = F j ω :=
    Filter.eventually_all.mpr fun j => (hF j).coeFn_toLp
  filter_upwards [hc.coeFn_toLp, coeFn_cum (fun j => (hF j).toLp (F j)) i, h3] with ω h1 h2 h3
  rw [h1, h2]
  unfold cum
  simp only [Finset.sum_apply, h3]

end LpSums

variable [IsProbabilityMeasure μ] {N d : ℕ}

namespace GridTuple
open APosteriori

section Aux

omit [IsProbabilityMeasure μ]

/-- The cumulative sums of square-integrable variables are square integrable. -/
theorem _root_.APosteriori.CoupledFBSDEJ.memLp_cum {F : Fin N → Ω → ℝ}
    (hF : ∀ j, MemLp (F j) 2 μ) (i : Fin (N + 1)) : MemLp (cum F i) 2 μ := by
  unfold cum
  exact memLp_finsetSum' Finset.univ fun j _ => hF _

/-! ### The constants of the reliability bound -/

end Aux

/-- The stability constant is nonnegative. -/
theorem _root_.APosteriori.CoupledFBSDEJ.stabConst_nonneg {τ T L θ ε KF KB β₁ : ℝ} (hτ : 0 ≤ τ)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : 0 < θ) (hε : 0 < ε) (hKF : 0 ≤ KF) (hKB : 0 ≤ KB)
    (hβ₁ : 0 < β₁) : 0 ≤ stabConst τ T L θ ε KF KB β₁ := by
  have hCF : 0 ≤ CF τ L := by unfold CF; positivity
  have hCθ : 0 ≤ Cθ L θ := by
    unfold Cθ; have : 0 ≤ (L + 1) / θ := div_nonneg (by linarith) hθ.le; linarith
  have hA₃ : 0 ≤ stabA₃ τ L KF := by unfold stabA₃; exact mul_nonneg hKF hCF
  have hB₃ : 0 ≤ stabB₃ τ L KF := by unfold stabB₃; exact mul_nonneg hKF (by linarith)
  have hA₄ : 0 ≤ stabA₄ T L θ KB := by
    unfold stabA₄
    exact mul_nonneg hKB (add_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) hθ.le) hT))
  have hB₄ : 0 ≤ stabB₄ L θ KB := by unfold stabB₄; exact mul_nonneg hKB (by linarith)
  have hc₁ : 0 ≤ stabc₁ τ T L ε := by unfold stabc₁; positivity
  have hc₄ : 0 ≤ stabc₄ τ ε := by unfold stabc₄; positivity
  have hCd : 0 ≤ stabCd τ T L θ ε KF KB := by
    unfold stabCd
    exact add_nonneg (add_nonneg (mul_nonneg hc₁ hB₃)
      (mul_nonneg hε.le (add_nonneg (mul_nonneg hA₄ hB₃) hB₄))) hc₄
  have hcX : 0 ≤ stabcX τ T L θ ε KF KB β₁ := by
    unfold stabcX
    exact add_nonneg (mul_nonneg hA₃ (div_nonneg (by linarith) hβ₁.le)) hB₃
  have hcY : 0 ≤ stabcY τ T L θ ε KF KB β₁ := by
    unfold stabcY; exact add_nonneg (mul_nonneg hA₄ hcX) hB₄
  have h1 : 0 ≤ (1 + 2 * L + θ * T) * stabcX τ T L θ ε KF KB β₁ :=
    mul_nonneg (by positivity) hcX
  have h2 : 0 ≤ (1 + Cθ L θ * T) * stabcY τ T L θ ε KF KB β₁ :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hCθ hT)) hcY
  have h3 : 0 ≤ 2 * stabCd τ T L θ ε KF KB / β₁ := div_nonneg (by linarith) hβ₁.le
  unfold stabConst
  linarith

/-- The closing arithmetic of the reliability bound. -/
theorem _root_.APosteriori.CoupledFBSDEJ.reliability_arith
    {sX sY cX cY Xm Ym S M r0 rT P ζ Cs L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hCs : 0 ≤ Cs)
    (hX : sX ≤ 2 * cX + 2 * Xm) (hY : sY ≤ 2 * cY + 2 * Ym)
    (hstab : Xm + Ym + S + M ≤ Cs * (r0 + ζ + P)) (hP : P ≤ 3 * L * T * (cX + cY))
    (hζ : ζ ≤ 4 * (cY + rT + L * cX)) (h0 : 0 ≤ r0) (hrT : 0 ≤ rT) (hcX : 0 ≤ cX)
    (hcY : 0 ≤ cY) (hS : 0 ≤ S) (hM : 0 ≤ M) :
    sX + sY + S + M ≤ (4 + 2 * Cs * (9 + 4 * L + 6 * L * T)) * (r0 + rT + cX + cY) := by
  have f1 : L * cX ≤ L * (r0 + rT + cX + cY) := mul_le_mul_of_nonneg_left (by linarith) hL
  have f2 : L * T * cX ≤ L * T * (r0 + rT + cX + cY) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hL hT)
  have f3 : L * T * cY ≤ L * T * (r0 + rT + cX + cY) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hL hT)
  have hdata : r0 + ζ + P ≤ (9 + 4 * L + 6 * L * T) * (r0 + rT + cX + cY) := by linarith
  have hstab' := hstab.trans (mul_le_mul_of_nonneg_left hdata hCs)
  linarith

end GridTuple

end APosteriori.CoupledFBSDEJ
