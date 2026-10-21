/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecRiccati

/-!
# The offset recursion of the scalar linear base case and its bounds

Let the integrands take values in a real Hilbert space `H`, with an `L²` increment step `Iᵢ` at
each node, let `β₁, β₂ ≥ 0`, and let `(χ, γ, φ, ζ)` be a square-integrable adapted source. The
scalar linear base case is solved through the Riccati iterates `Pᵢ ≥ 0` and the offset recursion

`p_N = ζ`,   `pᵢ = Aᵢ⁻¹ (τ sᵢ + E[p_{i+1} | ℱᵢ])`,   `sᵢ = P_{i+1} χᵢ − φᵢ`,
`Aᵢ = 1 + τ β₁ P_{i+1} ≥ 1`,

the Kunita–Watanabe decomposition `p_{i+1} = E[p_{i+1} | ℱᵢ] + Iᵢ Z̃ᵢ + Rᵢ` of the offset, the
integrands `Zᵢ = (1 + β₁ P_{i+1})⁻¹ (P_{i+1} γᵢ + Z̃ᵢ)` and the orthogonal martingale
`M_k = ∑_{j<k} R_j`. With `‖·‖` the norm of `L²(Ω)`, the bounds (a)–(c) of step (ii) of
Appendix A.3 hold with constants independent of the mesh:

* (a) `‖pᵢ‖ ≤ ‖p_{i+1}‖ + τ ‖sᵢ‖` by `Aᵢ ≥ 1` and the contraction of the conditional
  expectation, so `E|pᵢ|² ≤ 2 E|ζ|² + 2 N τ ∑ⱼ τ E|sⱼ|²`;
* (b) `τ E‖Z̃ᵢ‖² + E|Rᵢ|² = E|p_{i+1}|² − E|E[p_{i+1} | ℱᵢ]|²` by the orthogonality of the three
  parts, and `E[p_{i+1} | ℱᵢ] = Aᵢ pᵢ − τ sᵢ` with `Aᵢ ≥ 1` gives, for `τ ≤ 1`,
  `E|E[p_{i+1} | ℱᵢ]|² ≥ (1 − τ) E|pᵢ|² − τ E|sᵢ|²`; summed and telescoped,
  `∑ᵢ (τ E‖Z̃ᵢ‖² + E|Rᵢ|²) ≤ E|ζ|² + ∑ᵢ τ E|pᵢ|² + ∑ᵢ τ E|sᵢ|²`, and `E|M_N|² = ∑ᵢ E|Rᵢ|²`;
* (c) `E‖Zᵢ‖² ≤ 2 P_{i+1}² E‖γᵢ‖² + 2 E‖Z̃ᵢ‖²` by `(1 + β₁ P_{i+1})⁻¹ ≤ 1`.

## Main definitions

* `HLinearBase.src` — the source `sᵢ = P_{i+1} χᵢ − φᵢ` of the offset recursion.
* `HLinearBase.pv`, `HLinearBase.srcv` — the offset and the source in `L²`.

## Main statements

* `HLinearBase.pv_castSucc` — the offset recursion in `L²`.
* `HLinearBase.norm_pv_castSucc_le`, `HLinearBase.norm_pv_le`, `HLinearBase.integral_p_sq_le` —
  bound (a).
* `HLinearBase.kw_energy_eq`, `HLinearBase.sum_kw_energy_le`, `HLinearBase.integral_M_last_sq` —
  bound (b).
* `HLinearBase.integral_norm_Z_sq_le` — bound (c).
-/

open MeasureTheory ProbabilityTheory APosteriori.OneStep

namespace APosteriori.CoupledFBSDEJ.HLinearBase
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
  (D : HGridDrivers μ N H) (β₁ β₂ : ℝ) (s : HPerturbation D)

/-- The source `sᵢ = P_{i+1} χᵢ − φᵢ` of the offset recursion. -/
noncomputable def src (i : Fin N) (ω : Ω) : ℝ := P D β₁ β₂ i.succ * s.χ i ω - s.φ i ω

omit [IsProbabilityMeasure μ] in
theorem memLp_src (i : Fin N) : MemLp (src D β₁ β₂ s i) 2 μ :=
  ((s.memLp_χ i).const_mul _).sub (s.memLp_φ i)

/-- The offset `pᵢ` in `L²`. -/
noncomputable def pv (i : Fin (N + 1)) : Lp ℝ 2 μ := (memLp_p D β₁ β₂ s i).toLp _

/-- The source `sᵢ` in `L²`. -/
noncomputable def srcv (i : Fin N) : Lp ℝ 2 μ := (memLp_src D β₁ β₂ s i).toLp _

omit [IsProbabilityMeasure μ] in
theorem norm_pv_sq (i : Fin (N + 1)) :
    ‖pv D β₁ β₂ s i‖ ^ 2 = ∫ ω, p D β₁ β₂ s i ω ^ 2 ∂μ :=
  norm_toLp_sq _

omit [IsProbabilityMeasure μ] in
theorem norm_srcv_sq (i : Fin N) :
    ‖srcv D β₁ β₂ s i‖ ^ 2 = ∫ ω, src D β₁ β₂ s i ω ^ 2 ∂μ :=
  norm_toLp_sq _

variable {β₁ β₂}

/-! ### Bound (a) -/

/-- **The offset recursion in `L²`**: `pᵢ = Aᵢ⁻¹ (τ sᵢ + E[p_{i+1} | ℱᵢ])`. -/
theorem pv_castSucc (i : Fin N) :
    pv D β₁ β₂ s i.castSucc = (1 + D.τ * β₁ * P D β₁ β₂ i.succ)⁻¹
      • (D.τ • srcv D β₁ β₂ s i
        + (condExpL2 ℝ ℝ (D.le_ambient i.castSucc) (pv D β₁ β₂ s i.succ) : Lp ℝ 2 μ)) := by
  refine Lp.ext ?_
  filter_upwards [(memLp_p D β₁ β₂ s i.castSucc).coeFn_toLp,
    Lp.coeFn_smul (1 + D.τ * β₁ * P D β₁ β₂ i.succ)⁻¹ (D.τ • srcv D β₁ β₂ s i
      + (condExpL2 ℝ ℝ (D.le_ambient i.castSucc) (pv D β₁ β₂ s i.succ) : Lp ℝ 2 μ)),
    Lp.coeFn_add (D.τ • srcv D β₁ β₂ s i)
      (condExpL2 ℝ ℝ (D.le_ambient i.castSucc) (pv D β₁ β₂ s i.succ) : Lp ℝ 2 μ),
    Lp.coeFn_smul D.τ (srcv D β₁ β₂ s i), (memLp_src D β₁ β₂ s i).coeFn_toLp,
    (memLp_p D β₁ β₂ s i.succ).condExpL2_ae_eq_condExp (𝕜 := ℝ) (D.le_ambient i.castSucc)]
    with ω h1 h2 h3 h4 h5 h6
  rw [pv, h1, h2, Pi.smul_apply, h3, Pi.add_apply, h4, Pi.smul_apply, srcv, h5, pv, h6,
    p_castSucc, smul_eq_mul, smul_eq_mul, src]
  ring

omit [IsProbabilityMeasure μ] in
/-- The factor `Aᵢ = 1 + τ β₁ P_{i+1}` is at least `1`. -/
theorem one_le_A (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin (N + 1)) :
    1 ≤ 1 + D.τ * β₁ * P D β₁ β₂ i := by
  have := mul_nonneg (mul_nonneg D.τ_nonneg hβ₁) (P_nonneg D hβ₁ hβ₂ i)
  linarith

/-- **The one-step bound of (a)**: `‖pᵢ‖ ≤ ‖p_{i+1}‖ + τ ‖sᵢ‖`. -/
theorem norm_pv_castSucc_le (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin N) :
    ‖pv D β₁ β₂ s i.castSucc‖ ≤ ‖pv D β₁ β₂ s i.succ‖ + D.τ * ‖srcv D β₁ β₂ s i‖ := by
  have hA := one_le_A D hβ₁ hβ₂ i.succ
  have hc0 : 0 ≤ (1 + D.τ * β₁ * P D β₁ β₂ i.succ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hc1 : (1 + D.τ * β₁ * P D β₁ β₂ i.succ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
  have hb : ‖D.τ • srcv D β₁ β₂ s i
      + (condExpL2 ℝ ℝ (D.le_ambient i.castSucc) (pv D β₁ β₂ s i.succ) : Lp ℝ 2 μ)‖
      ≤ D.τ * ‖srcv D β₁ β₂ s i‖ + ‖pv D β₁ β₂ s i.succ‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg D.τ_nonneg]
    · exact norm_condExpL2_le _ _
  rw [pv_castSucc, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
  have := mul_le_mul hc1 hb (norm_nonneg _) zero_le_one
  linarith

omit [IsProbabilityMeasure μ] in
/-- The offset at the terminal node is the terminal defect. -/
theorem pv_last : pv D β₁ β₂ s (Fin.last N) = s.memLp_ζ.toLp s.ζ := by
  unfold pv
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun ω => by rw [p_last])

/-- **The telescoped bound of (a)**: `‖pᵢ‖ ≤ ‖ζ‖ + ∑ⱼ τ ‖sⱼ‖`. -/
theorem norm_pv_le (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin (N + 1)) :
    ‖pv D β₁ β₂ s i‖ ≤ ‖s.memLp_ζ.toLp s.ζ‖ + ∑ j, D.τ * ‖srcv D β₁ β₂ s j‖ := by
  have hF : ∀ k : Fin (N + 1), ‖pv D β₁ β₂ s k‖ + cum (fun j => D.τ * ‖srcv D β₁ β₂ s j‖) k
      ≤ ‖s.memLp_ζ.toLp s.ζ‖ + ∑ j, D.τ * ‖srcv D β₁ β₂ s j‖ := by
    intro k
    induction k using Fin.reverseInduction with
    | last => rw [pv_last, cum_last]
    | cast j ih =>
      rw [cum_succ] at ih
      have := norm_pv_castSucc_le D s hβ₁ hβ₂ j
      linarith
  have hc : 0 ≤ cum (fun j => D.τ * ‖srcv D β₁ β₂ s j‖) i :=
    cum_nonneg (fun j => mul_nonneg D.τ_nonneg (norm_nonneg _)) i
  linarith [hF i]

/-- **Bound (a)**: `E|pᵢ|² ≤ 2 E|ζ|² + 2 N τ ∑ⱼ τ E|sⱼ|²` at every node. -/
theorem integral_p_sq_le (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin (N + 1)) :
    ∫ ω, p D β₁ β₂ s i ω ^ 2 ∂μ
      ≤ 2 * ∫ ω, s.ζ ω ^ 2 ∂μ
        + 2 * ((N : ℝ) * D.τ) * ∑ j, D.τ * ∫ ω, src D β₁ β₂ s j ω ^ 2 ∂μ := by
  have h := norm_pv_le D s hβ₁ hβ₂ i
  have hτ := D.τ_nonneg
  have hcs : (∑ j, D.τ * ‖srcv D β₁ β₂ s j‖) ^ 2
      ≤ ((N : ℝ) * D.τ) * ∑ j, D.τ * ‖srcv D β₁ β₂ s j‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => Real.sqrt D.τ)
      (fun j => Real.sqrt D.τ * ‖srcv D β₁ β₂ s j‖)
    have e1 : ∀ j : Fin N, Real.sqrt D.τ * (Real.sqrt D.τ * ‖srcv D β₁ β₂ s j‖)
        = D.τ * ‖srcv D β₁ β₂ s j‖ := fun j => by
      rw [← mul_assoc, Real.mul_self_sqrt hτ]
    have e2 : ∀ j : Fin N, (Real.sqrt D.τ * ‖srcv D β₁ β₂ s j‖) ^ 2
        = D.τ * ‖srcv D β₁ β₂ s j‖ ^ 2 := fun j => by
      rw [mul_pow, Real.sq_sqrt hτ]
    simp only [e1, e2, Real.sq_sqrt hτ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    exact this
  have hnn : 0 ≤ ∑ j, D.τ * ‖srcv D β₁ β₂ s j‖ :=
    Finset.sum_nonneg fun j _ => mul_nonneg hτ (norm_nonneg _)
  have hsq : ‖pv D β₁ β₂ s i‖ ^ 2
      ≤ 2 * ‖s.memLp_ζ.toLp s.ζ‖ ^ 2 + 2 * (∑ j, D.τ * ‖srcv D β₁ β₂ s j‖) ^ 2 := by
    nlinarith [norm_nonneg (pv D β₁ β₂ s i), norm_nonneg (s.memLp_ζ.toLp s.ζ),
      sq_nonneg (‖s.memLp_ζ.toLp s.ζ‖ - ∑ j, D.τ * ‖srcv D β₁ β₂ s j‖)]
  rw [← norm_pv_sq, ← norm_toLp_sq s.memLp_ζ]
  simp only [← norm_srcv_sq]
  nlinarith

/-! ### Bound (b) -/

/-- For `A ≥ 1` and `0 ≤ τ ≤ 1`, `(A x − τ y)² ≥ (1 − τ) x² − τ y²`. -/
theorem sq_sub_ge {A x y τ : ℝ} (hA : 1 ≤ A) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) : (1 - τ) * x ^ 2 - τ * y ^ 2 ≤ (A * x - τ * y) ^ 2 := by
  have e : (A * x - τ * y) ^ 2
      = (1 - τ) * (A * x) ^ 2 + τ * (A * x - y) ^ 2 + (τ ^ 2 - τ) * y ^ 2 := by ring
  have h1 : x ^ 2 ≤ (A * x) ^ 2 := by
    have e1 : (A * x) ^ 2 - x ^ 2 = (A ^ 2 - 1) * x ^ 2 := by ring
    have e2 : 0 ≤ A ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg e2 (sq_nonneg x)]
  have h2 : (1 - τ) * x ^ 2 ≤ (1 - τ) * (A * x) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith [mul_nonneg hτ (sq_nonneg (A * x - y)), sq_nonneg (τ * y)]

/-- **The lower bound of (b)**: for `τ ≤ 1`,
`E|E[p_{i+1} | ℱᵢ]|² ≥ (1 − τ) E|pᵢ|² − τ E|sᵢ|²`. -/
theorem norm_condExp_sq_ge (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hτ1 : D.τ ≤ 1) (i : Fin N) :
    (1 - D.τ) * ‖pv D β₁ β₂ s i.castSucc‖ ^ 2 - D.τ * ‖srcv D β₁ β₂ s i‖ ^ 2
      ≤ ‖(condExpL2 ℝ ℝ (D.le_ambient i.castSucc) (pv D β₁ β₂ s i.succ) : Lp ℝ 2 μ)‖ ^ 2 := by
  set A := 1 + D.τ * β₁ * P D β₁ β₂ i.succ
  have hA := one_le_A D hβ₁ hβ₂ i.succ
  have hE : (condExpL2 ℝ ℝ (D.le_ambient i.castSucc) (pv D β₁ β₂ s i.succ) : Lp ℝ 2 μ)
      = A • pv D β₁ β₂ s i.castSucc - D.τ • srcv D β₁ β₂ s i := by
    rw [pv_castSucc, smul_smul, mul_inv_cancel₀ (by linarith : (0 : ℝ) < A).ne', one_smul]
    abel
  rw [hE]
  have hrev := abs_norm_sub_norm_le (A • pv D β₁ β₂ s i.castSucc) (D.τ • srcv D β₁ β₂ s i)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ A by linarith), abs_of_nonneg D.τ_nonneg] at hrev
  have hsq := sq_le_sq' (abs_le.mp hrev).1 (abs_le.mp hrev).2
  exact (sq_sub_ge hA D.τ_nonneg hτ1).trans hsq

variable [CompleteSpace H]

/-- **The energy of the martingale part of the offset**:
`τ E‖Z̃ᵢ‖² + E|Rᵢ|² = E|p_{i+1}|² − E|E[p_{i+1} | ℱᵢ]|²`. -/
theorem kw_energy_eq (i : Fin N) :
    D.τ * ∫ ω, ‖Zp D β₁ β₂ s i ω‖ ^ 2 ∂μ + ∫ ω, Rp D β₁ β₂ s i ω ^ 2 ∂μ
      = ‖pv D β₁ β₂ s i.succ‖ ^ 2
        - ‖(condExpL2 ℝ ℝ (D.le_ambient i.castSucc) (pv D β₁ β₂ s i.succ) : Lp ℝ 2 μ)‖ ^ 2 := by
  set hm := D.le_ambient i.castSucc
  set ξ := pv D β₁ β₂ s i.succ
  have hZ : ∫ ω, ‖Zp D β₁ β₂ s i ω‖ ^ 2 ∂μ = ‖(D.step i).kwCoeff hm ξ‖ ^ 2 := by
    rw [← norm_toLpMeas_sq _ (memLp_Zp D β₁ β₂ s i) (adapted_Zp D β₁ β₂ s i), toLpMeas_Zp]
    rfl
  have hR : ∫ ω, Rp D β₁ β₂ s i ω ^ 2 ∂μ = ‖(D.step i).kwRem hm ξ‖ ^ 2 := by
    rw [← norm_toLp_sq (memLp_Rp D β₁ β₂ s i)]
    unfold Rp
    rw [(D.step i).toLp_kwRemFun]
    rfl
  have hdec := (D.step i).norm_sub_I_sq hm ξ 0
  rw [map_zero, sub_zero, sub_zero] at hdec
  have hmem := sub_condExpL2_mem_orthogonal hm ξ
  have horth : inner ℝ (condExpL2 ℝ ℝ hm ξ : Lp ℝ 2 μ) (ξ - (condExpL2 ℝ ℝ hm ξ : Lp ℝ 2 μ))
      = 0 :=
    (Submodule.mem_orthogonal _ _).mp hmem _ (condExpL2 ℝ ℝ hm ξ).2
  have hpy : ‖ξ‖ ^ 2 = ‖(condExpL2 ℝ ℝ hm ξ : Lp ℝ 2 μ)‖ ^ 2
      + ‖ξ - (condExpL2 ℝ ℝ hm ξ : Lp ℝ 2 μ)‖ ^ 2 := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [add_sub_cancel] at this
    simp only [sq]
    linarith
  rw [hZ, hR]
  linarith

/-- **Bound (b)**: for `τ ≤ 1`,
`∑ᵢ (τ E‖Z̃ᵢ‖² + E|Rᵢ|²) ≤ E|ζ|² + ∑ᵢ τ E|pᵢ|² + ∑ᵢ τ E|sᵢ|²`. -/
theorem sum_kw_energy_le (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hτ1 : D.τ ≤ 1) :
    ∑ i, (D.τ * ∫ ω, ‖Zp D β₁ β₂ s i ω‖ ^ 2 ∂μ + ∫ ω, Rp D β₁ β₂ s i ω ^ 2 ∂μ)
      ≤ ∫ ω, s.ζ ω ^ 2 ∂μ + ∑ i : Fin N, D.τ * ∫ ω, p D β₁ β₂ s i.castSucc ω ^ 2 ∂μ
        + ∑ i, D.τ * ∫ ω, src D β₁ β₂ s i ω ^ 2 ∂μ := by
  set g : Fin (N + 1) → ℝ := fun k => ‖pv D β₁ β₂ s k‖ ^ 2
  have hstep : ∀ i : Fin N,
      D.τ * ∫ ω, ‖Zp D β₁ β₂ s i ω‖ ^ 2 ∂μ + ∫ ω, Rp D β₁ β₂ s i ω ^ 2 ∂μ
        ≤ (g i.succ - g i.castSucc) + D.τ * ∫ ω, p D β₁ β₂ s i.castSucc ω ^ 2 ∂μ
          + D.τ * ∫ ω, src D β₁ β₂ s i ω ^ 2 ∂μ := fun i => by
    rw [kw_energy_eq, ← norm_pv_sq, ← norm_srcv_sq]
    have := norm_condExp_sq_ge D s hβ₁ hβ₂ hτ1 i
    simp only [g]
    linarith
  have htel : ∑ i : Fin N, (g i.succ - g i.castSucc) = g (Fin.last N) - g 0 := by
    rw [← cum_last, cum_telescope]
  have hg0 : 0 ≤ g 0 := sq_nonneg _
  have hgN : g (Fin.last N) = ∫ ω, s.ζ ω ^ 2 ∂μ := by
    simp only [g, pv_last, norm_toLp_sq]
  refine (Finset.sum_le_sum fun i _ => hstep i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, htel, hgN]
  linarith

/-- **The terminal martingale energy**: `E|M_N|² = ∑ᵢ E|Rᵢ|²`. -/
theorem integral_M_last_sq :
    ∫ ω, M D β₁ β₂ s (Fin.last N) ω ^ 2 ∂μ = ∑ i, ∫ ω, Rp D β₁ β₂ s i ω ^ 2 ∂μ := by
  set Θ := tuple D β₁ β₂ s (MemLp.zero (μ := μ)) stronglyMeasurable_const
  have h := Θ.isNodeMartingaleDifference_dMv.norm_cum_sq D.mono (Fin.last N)
  have hcum : cum Θ.dMv (Fin.last N) = Θ.Mv (Fin.last N) := by
    unfold HGridTuple.dMv
    rw [cum_telescope (fun k => Θ.Mv k), Θ.Mv_zero, sub_zero]
  rw [hcum, cum_last] at h
  have hM : ‖Θ.Mv (Fin.last N)‖ ^ 2 = ∫ ω, M D β₁ β₂ s (Fin.last N) ω ^ 2 ∂μ :=
    norm_toLp_sq _
  have hR : ∀ i, ‖Θ.dMv i‖ ^ 2 = ∫ ω, Rp D β₁ β₂ s i ω ^ 2 ∂μ := fun i => by
    unfold HGridTuple.dMv HGridTuple.Mv
    rw [← MemLp.toLp_sub, norm_toLp_sq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    change (M D β₁ β₂ s i.succ ω - M D β₁ β₂ s i.castSucc ω) ^ 2 = Rp D β₁ β₂ s i ω ^ 2
    rw [← congrFun (M_succ_sub D β₁ β₂ s i) ω]
  rw [← hM, h]
  exact Finset.sum_congr rfl fun i _ => hR i

/-! ### Bound (c) -/

omit [IsProbabilityMeasure μ] in
/-- **Bound (c)**: `E‖Zᵢ‖² ≤ 2 P_{i+1}² E‖γᵢ‖² + 2 E‖Z̃ᵢ‖²`. -/
theorem integral_norm_Z_sq_le (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin N) :
    ∫ ω, ‖Z D β₁ β₂ s i ω‖ ^ 2 ∂μ
      ≤ 2 * P D β₁ β₂ i.succ ^ 2 * ∫ ω, ‖s.γ i ω‖ ^ 2 ∂μ
        + 2 * ∫ ω, ‖Zp D β₁ β₂ s i ω‖ ^ 2 ∂μ := by
  have hP := P_nonneg D hβ₁ hβ₂ i.succ
  have hB : 1 ≤ 1 + β₁ * P D β₁ β₂ i.succ := by nlinarith
  have hc0 : 0 ≤ (1 + β₁ * P D β₁ β₂ i.succ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hc1 : (1 + β₁ * P D β₁ β₂ i.succ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
  have hpt : ∀ ω, ‖Z D β₁ β₂ s i ω‖ ^ 2
      ≤ 2 * P D β₁ β₂ i.succ ^ 2 * ‖s.γ i ω‖ ^ 2 + 2 * ‖Zp D β₁ β₂ s i ω‖ ^ 2 := fun ω => by
    have h1 : ‖Z D β₁ β₂ s i ω‖ ≤ P D β₁ β₂ i.succ * ‖s.γ i ω‖ + ‖Zp D β₁ β₂ s i ω‖ := by
      unfold Z
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      have h2 : ‖P D β₁ β₂ i.succ • s.γ i ω + Zp D β₁ β₂ s i ω‖
          ≤ P D β₁ β₂ i.succ * ‖s.γ i ω‖ + ‖Zp D β₁ β₂ s i ω‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hP]
      have := mul_le_mul hc1 h2 (norm_nonneg _) zero_le_one
      linarith
    have h0 : 0 ≤ ‖Z D β₁ β₂ s i ω‖ := norm_nonneg _
    nlinarith [sq_nonneg (P D β₁ β₂ i.succ * ‖s.γ i ω‖ - ‖Zp D β₁ β₂ s i ω‖),
      mul_nonneg hP (norm_nonneg (s.γ i ω)), norm_nonneg (Zp D β₁ β₂ s i ω)]
  have hi1 : Integrable (fun ω => ‖s.γ i ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (s.memLp_γ i).1).mp (s.memLp_γ i)
  have hi2 : Integrable (fun ω => ‖Zp D β₁ β₂ s i ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (memLp_Zp D β₁ β₂ s i).1).mp (memLp_Zp D β₁ β₂ s i)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul _)
    (hi2.const_mul _)]
  exact integral_mono ((memLp_two_iff_integrable_sq_norm (memLp_Z D β₁ β₂ s i).1).mp
    (memLp_Z D β₁ β₂ s i)) ((hi1.const_mul _).add (hi2.const_mul _)) hpt

end APosteriori.CoupledFBSDEJ.HLinearBase
