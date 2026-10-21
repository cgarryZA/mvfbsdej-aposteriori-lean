/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecLinearBaseModes
import APosteriori.LinBaseConst

/-!
# The bound of the linear base case, uniform in the mesh

Let `G ∈ ℝ^{m×n}`, `β₁, β₂ ≥ 0`, and let `Θ` be the vector solution of the linear base case
(step (ii) of Appendix A.3) with a square-integrable adapted source `s = (χ, γ, φ, ζ)` and a
square-integrable `ℱ₀`-measurable datum `ξ₀`, constructed through the Riccati recursion along the
eigen-directions of `G Gᵀ`. On a grid of horizon `N τ ≤ T` with `τ ≤ 1` and
`τ ‖G‖ (β₁ β₂)^{1/2} ≤ 1`,

`‖Θ‖²_{𝒮_π} = maxₖ E|Xₖ|² + maxₖ E|Yₖ|² + ∑ᵢ τ ∑_c E‖Z_{c,i}‖² + E|M_N|²`
`  ≤ C_lin (E|ξ₀|² + E|ζ|² + P)`,

with `P = ∑ᵢ τ (E|χᵢ|² + ∑ₐ E‖γ_{a,i}‖² + E|φᵢ|²)` and `C_lin = linBaseConst ‖G‖ β₁ β₂ T` a
function of `‖G‖, β₁, β₂, T` only, independent of `τ` and `N`.

The proof follows (a)–(d): bounds (a)–(c) along every eigen-direction with the Riccati bound
`K_P`; and (d) the forward relation
`X_{i+1} = Xᵢ + τ (−β₁ Gᵀ Yᵢ + χᵢ) + Iᵢ (−β₁ Gᵀ Zᵢ + γᵢ)`, whose increment is orthogonal to
`L²(ℱᵢ)`, so that, with `E|Yᵢ|² ≤ 2 K_P² E|Xᵢ|² + 2 ∑ₖ E|p⁽ᵏ⁾ᵢ|²`,

`E|X_{i+1}|² ≤ (1 + c₀ τ) E|Xᵢ|² + τ bᵢ`,   `c₀ = 1 + 8 β₁² ‖G‖² K_P²`,

and discrete Grönwall gives `maxᵢ E|Xᵢ|² ≤ e^{c₀ T} (E|ξ₀|² + ∑ᵢ τ bᵢ)`.

## Main statements

* `HVecLinearBase.integral_X_succ_sq` — the energy of the forward relation.
* `HVecLinearBase.eX_succ_le`, `HVecLinearBase.eX_succ_le'` — the forward step (d).
* `HVecLinearBase.eX_le` — the Grönwall bound on the forward values.
* `HVecLinearBase.normSq_tuple_le` — the bound of step (ii).
* `HVecLinearBase.exists_tuple_le` — existence for the vector linear base case, with the bound.
* `HVecTuple.exists_solves_linearGenerator_le` — the linear base case for the coefficients of the
  model, with the bound.
-/

open MeasureTheory ProbabilityTheory Filter APosteriori.OneStep MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace HVecLinearBase
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {N n m : ℕ}
  (D : HGridDrivers μ N H) {G : Matrix (Fin m) (Fin n) ℝ} (E : EigenData G) (β₁ β₂ : ℝ)
  (s : HVecPert D n m) {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, MemLp (ξ₀ a) 2 μ)
  (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a))

/-! ### The forward step -/

/-- **The energy of the forward relation**: the increment of the forward coordinate `a` is
orthogonal to `L²(ℱᵢ)`, so
`E|X_{a,i+1}|² = E|X_{a,i} + τ (b_{a,i} + χ_{a,i})|² + τ E‖s_{a,i} + γ_{a,i}‖²`. -/
theorem integral_X_succ_sq (a : Fin n) (i : Fin N) :
    ∫ ω, X D E β₁ β₂ s hξ hξm a i.succ ω ^ 2 ∂μ
      = ∫ ω, (X D E β₁ β₂ s hξ hξm a i.castSucc ω
          + D.τ * (bF D E β₁ β₂ s hξ hξm a i.castSucc ω + (s.fwd a).χ i ω)) ^ 2 ∂μ
        + D.τ * ∫ ω, ‖sF D E β₁ β₂ s hξ hξm a i ω + (s.fwd a).γ i ω‖ ^ 2 ∂μ := by
  have hV : MemLp (fun ω => X D E β₁ β₂ s hξ hξm a i.castSucc ω
      + D.τ * (bF D E β₁ β₂ s hξ hξm a i.castSucc ω + (s.fwd a).χ i ω)) 2 μ :=
    (memLp_X D E β₁ β₂ s hξ hξm a i.castSucc).add
      (((memLp_bF D E β₁ β₂ s hξ hξm a i.castSucc).add ((s.fwd a).memLp_χ i)).const_mul _)
  have hVm : StronglyMeasurable[D.ℱ i.castSucc] (fun ω => X D E β₁ β₂ s hξ hξm a i.castSucc ω
      + D.τ * (bF D E β₁ β₂ s hξ hξm a i.castSucc ω + (s.fwd a).χ i ω)) :=
    (adapted_X D E β₁ β₂ s hξ hξm a i.castSucc).add
      (((adapted_bF D E β₁ β₂ s hξ hξm a i.castSucc).add ((s.fwd a).adapted_χ i)).const_mul _)
  set U := Sv D E β₁ β₂ s hξ hξm a i + (s.fwd a).γv i with hU
  have heq : (memLp_X D E β₁ β₂ s hξ hξm a i.succ).toLp _ = hV.toLp _ + (D.step i).I U := by
    refine Lp.ext ?_
    filter_upwards [(memLp_X D E β₁ β₂ s hξ hξm a i.succ).coeFn_toLp,
      Lp.coeFn_add (hV.toLp _) ((D.step i).I U), hV.coeFn_toLp,
      (D.step i).coeFn_I_ae_eq_incrFun U] with ω h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, X_succ]
  have hU2 : ‖U‖ ^ 2 = ∫ ω, ‖sF D E β₁ β₂ s hξ hξm a i ω + (s.fwd a).γ i ω‖ ^ 2 ∂μ := by
    rw [hU, Sv, HFwdPert.γv, ← toLpMeas_add, norm_toLpMeas_sq]
    rfl
  rw [← norm_toLp_sq (memLp_X D E β₁ β₂ s hξ hξm a i.succ), heq, norm_add_sq_real,
    (D.step i).inner_toLp_I_eq_zero U hV hVm, (D.step i).norm_sq, hU2, norm_toLp_sq hV]
  ring

variable {β₁ β₂}

/-- **The forward step (d)**: for `τ ≤ 1`,
`E|X_{i+1}|² ≤ (1 + τ) E|Xᵢ|² + 4 τ β₁² ‖G‖² E|Yᵢ|² + 4 τ E|χᵢ|² + 2 τ β₁² ‖G‖² ∑_c E‖Z_{c,i}‖²
+ 2 τ ∑ₐ E‖γ_{a,i}‖²`. -/
theorem eX_succ_le (hτ1 : D.τ ≤ 1) (i : Fin N) :
    ∑ a, ∫ ω, X D E β₁ β₂ s hξ hξm a i.succ ω ^ 2 ∂μ
      ≤ (1 + D.τ) * ∑ a, ∫ ω, X D E β₁ β₂ s hξ hξm a i.castSucc ω ^ 2 ∂μ
        + 4 * D.τ * β₁ ^ 2 * ‖GX G‖ ^ 2
          * ∑ c, ∫ ω, ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y i.castSucc ω ^ 2 ∂μ
        + 4 * D.τ * s.pχ i
        + 2 * D.τ * β₁ ^ 2 * ‖GX G‖ ^ 2
          * ∑ c, ∫ ω, ‖((tuple D E β₁ β₂ s hξ hξm).bwd c).Z i ω‖ ^ 2 ∂μ
        + 2 * D.τ * s.pγ i := by
  have hτ := D.τ_nonneg
  set g := ‖GX G‖
  simp only [integral_X_succ_sq]
  -- the drift part
  have hdrift : ∀ ω, ∑ a, (X D E β₁ β₂ s hξ hξm a i.castSucc ω
      + D.τ * (bF D E β₁ β₂ s hξ hξm a i.castSucc ω + (s.fwd a).χ i ω)) ^ 2
      ≤ (1 + D.τ) * ∑ a, X D E β₁ β₂ s hξ hξm a i.castSucc ω ^ 2
        + 4 * D.τ * β₁ ^ 2 * g ^ 2
          * ∑ c, ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y i.castSucc ω ^ 2
        + 4 * D.τ * ∑ a, (s.fwd a).χ i ω ^ 2 := fun ω => by
    have hG := sum_sq_vecMul_le_opNorm G fun c =>
      ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y i.castSucc ω
    have hb : ∑ a, bF D E β₁ β₂ s hξ hξm a i.castSucc ω ^ 2
        = β₁ ^ 2 * ∑ a, (∑ c, G c a * ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y i.castSucc ω) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        change (-β₁ * ∑ c, G c a * _) ^ 2 = _
        rw [neg_mul, neg_sq, mul_pow]
        rfl
    have hstep : ∀ a, (X D E β₁ β₂ s hξ hξm a i.castSucc ω
        + D.τ * (bF D E β₁ β₂ s hξ hξm a i.castSucc ω + (s.fwd a).χ i ω)) ^ 2
        ≤ (1 + D.τ) * X D E β₁ β₂ s hξ hξm a i.castSucc ω ^ 2
          + 4 * D.τ * bF D E β₁ β₂ s hξ hξm a i.castSucc ω ^ 2
          + 4 * D.τ * (s.fwd a).χ i ω ^ 2 := fun a => by
      set x := X D E β₁ β₂ s hξ hξm a i.castSucc ω
      set b := bF D E β₁ β₂ s hξ hξm a i.castSucc ω
      set c := (s.fwd a).χ i ω
      have h1 : (x + D.τ * (b + c)) ^ 2 ≤ (1 + D.τ) * x ^ 2 + (D.τ + D.τ ^ 2) * (b + c) ^ 2 := by
        nlinarith [mul_nonneg hτ (sq_nonneg (x - (b + c))), sq_nonneg (b + c)]
      have h2 : (b + c) ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (b - c)]
      have h3 : D.τ + D.τ ^ 2 ≤ 2 * D.τ := by nlinarith
      nlinarith [mul_le_mul h3 h2 (sq_nonneg _) (by positivity), sq_nonneg b, sq_nonneg c]
    refine (Finset.sum_le_sum fun a _ => hstep a).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hb]
    nlinarith [mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ 4 * D.τ * β₁ ^ 2)]
  -- the increment part
  have hinc : ∀ ω, ∑ a, ‖sF D E β₁ β₂ s hξ hξm a i ω + (s.fwd a).γ i ω‖ ^ 2
      ≤ 2 * β₁ ^ 2 * g ^ 2 * ∑ c, ‖((tuple D E β₁ β₂ s hξ hξm).bwd c).Z i ω‖ ^ 2
        + 2 * ∑ a, ‖(s.fwd a).γ i ω‖ ^ 2 := fun ω => by
    have hG := sum_norm_sum_transpose_smul_sq_le_opNorm G fun c =>
      ((tuple D E β₁ β₂ s hξ hξm).bwd c).Z i ω
    have hs : ∑ a, ‖sF D E β₁ β₂ s hξ hξm a i ω‖ ^ 2
        = β₁ ^ 2 * ∑ a, ‖∑ c, G c a • ((tuple D E β₁ β₂ s hξ hξm).bwd c).Z i ω‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        change ‖-β₁ • ∑ c, G c a • _‖ ^ 2 = _
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
        rfl
    have hstep : ∀ a, ‖sF D E β₁ β₂ s hξ hξm a i ω + (s.fwd a).γ i ω‖ ^ 2
        ≤ 2 * ‖sF D E β₁ β₂ s hξ hξm a i ω‖ ^ 2 + 2 * ‖(s.fwd a).γ i ω‖ ^ 2 := fun a =>
      (norm_add_sq_le_two _ _).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum fun a _ => hstep a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs]
    nlinarith [mul_le_mul_of_nonneg_left hG (sq_nonneg β₁)]
  -- integrate
  have iX : ∀ a, Integrable (fun ω => X D E β₁ β₂ s hξ hξm a i.castSucc ω ^ 2) μ := fun a =>
    (memLp_X D E β₁ β₂ s hξ hξm a i.castSucc).integrable_sq
  have iV : ∀ a, Integrable (fun ω => (X D E β₁ β₂ s hξ hξm a i.castSucc ω
      + D.τ * (bF D E β₁ β₂ s hξ hξm a i.castSucc ω + (s.fwd a).χ i ω)) ^ 2) μ := fun a =>
    ((memLp_X D E β₁ β₂ s hξ hξm a i.castSucc).add
      (((memLp_bF D E β₁ β₂ s hξ hξm a i.castSucc).add ((s.fwd a).memLp_χ i)).const_mul
        _)).integrable_sq
  have iY : ∀ c, Integrable
      (fun ω => ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y i.castSucc ω ^ 2) μ := fun c =>
    (((tuple D E β₁ β₂ s hξ hξm).bwd c).memLp_Y _).integrable_sq
  have iχ : ∀ a, Integrable (fun ω => (s.fwd a).χ i ω ^ 2) μ := fun a =>
    ((s.fwd a).memLp_χ i).integrable_sq
  have iS : ∀ a, Integrable
      (fun ω => ‖sF D E β₁ β₂ s hξ hξm a i ω + (s.fwd a).γ i ω‖ ^ 2) μ := fun a =>
    integrable_norm_sq_of_memLp ((memLp_sF D E β₁ β₂ s hξ hξm a i).add ((s.fwd a).memLp_γ i))
  have iZ : ∀ c, Integrable
      (fun ω => ‖((tuple D E β₁ β₂ s hξ hξm).bwd c).Z i ω‖ ^ 2) μ := fun c =>
    integrable_norm_sq_of_memLp (((tuple D E β₁ β₂ s hξ hξm).bwd c).memLp_Z i)
  have iγ : ∀ a, Integrable (fun ω => ‖(s.fwd a).γ i ω‖ ^ 2) μ := fun a =>
    integrable_norm_sq_of_memLp ((s.fwd a).memLp_γ i)
  have hχ : s.pχ i = ∑ a, ∫ ω, (s.fwd a).χ i ω ^ 2 ∂μ :=
    Finset.sum_congr rfl fun a _ => norm_toLp_sq _
  have hγ : s.pγ i = ∑ a, ∫ ω, ‖(s.fwd a).γ i ω‖ ^ 2 ∂μ := rfl
  have I1 : ∑ a, ∫ ω, (X D E β₁ β₂ s hξ hξm a i.castSucc ω
      + D.τ * (bF D E β₁ β₂ s hξ hξm a i.castSucc ω + (s.fwd a).χ i ω)) ^ 2 ∂μ
      ≤ (1 + D.τ) * ∑ a, ∫ ω, X D E β₁ β₂ s hξ hξm a i.castSucc ω ^ 2 ∂μ
        + 4 * D.τ * β₁ ^ 2 * g ^ 2
          * ∑ c, ∫ ω, ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y i.castSucc ω ^ 2 ∂μ
        + 4 * D.τ * s.pχ i := by
    have jX := (integrable_finsetSum Finset.univ fun a _ => iX a).const_mul (1 + D.τ)
    have jY := (integrable_finsetSum Finset.univ fun c _ => iY c).const_mul
      (4 * D.τ * β₁ ^ 2 * g ^ 2)
    have jχ := (integrable_finsetSum Finset.univ fun a _ => iχ a).const_mul (4 * D.τ)
    have e : (1 + D.τ) * ∑ a, ∫ ω, X D E β₁ β₂ s hξ hξm a i.castSucc ω ^ 2 ∂μ
        + 4 * D.τ * β₁ ^ 2 * g ^ 2
          * ∑ c, ∫ ω, ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y i.castSucc ω ^ 2 ∂μ
        + 4 * D.τ * s.pχ i
        = ∫ ω, ((1 + D.τ) * ∑ a, X D E β₁ β₂ s hξ hξm a i.castSucc ω ^ 2
          + 4 * D.τ * β₁ ^ 2 * g ^ 2
            * ∑ c, ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y i.castSucc ω ^ 2
          + 4 * D.τ * ∑ a, (s.fwd a).χ i ω ^ 2) ∂μ := by
      have jXY : Integrable (fun ω => (1 + D.τ) * ∑ a, X D E β₁ β₂ s hξ hξm a i.castSucc ω ^ 2
          + 4 * D.τ * β₁ ^ 2 * g ^ 2
            * ∑ c, ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y i.castSucc ω ^ 2) μ := jX.add jY
      rw [integral_add jXY jχ, integral_add jX jY, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_finsetSum _ fun a _ => iX a,
        integral_finsetSum _ fun c _ => iY c, integral_finsetSum _ fun a _ => iχ a, hχ]
    rw [e, ← integral_finsetSum _ fun a _ => iV a]
    exact integral_mono (integrable_finsetSum Finset.univ fun a _ => iV a) ((jX.add jY).add jχ)
      hdrift
  have I2 : ∑ a, ∫ ω, ‖sF D E β₁ β₂ s hξ hξm a i ω + (s.fwd a).γ i ω‖ ^ 2 ∂μ
      ≤ 2 * β₁ ^ 2 * g ^ 2 * ∑ c, ∫ ω, ‖((tuple D E β₁ β₂ s hξ hξm).bwd c).Z i ω‖ ^ 2 ∂μ
        + 2 * s.pγ i := by
    have jZ := (integrable_finsetSum Finset.univ fun c _ => iZ c).const_mul (2 * β₁ ^ 2 * g ^ 2)
    have jγ := (integrable_finsetSum Finset.univ fun a _ => iγ a).const_mul 2
    have e : 2 * β₁ ^ 2 * g ^ 2 * ∑ c, ∫ ω, ‖((tuple D E β₁ β₂ s hξ hξm).bwd c).Z i ω‖ ^ 2 ∂μ
        + 2 * s.pγ i
        = ∫ ω, (2 * β₁ ^ 2 * g ^ 2 * ∑ c, ‖((tuple D E β₁ β₂ s hξ hξm).bwd c).Z i ω‖ ^ 2
          + 2 * ∑ a, ‖(s.fwd a).γ i ω‖ ^ 2) ∂μ := by
      rw [integral_add jZ jγ, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun c _ => iZ c, integral_finsetSum _ fun a _ => iγ a, hγ]
    rw [e, ← integral_finsetSum _ fun a _ => iS a]
    exact integral_mono (integrable_finsetSum Finset.univ fun a _ => iS a) (jZ.add jγ) hinc
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left I2 hτ]

/-! ### The Grönwall bound on the forward values -/

variable {K : ℝ} (hK : ∀ k i, E.lam k * HLinearBase.P D (β₁ * E.lam k) β₂ i ^ 2 ≤ K ^ 2)
include hK

/-- The forward step with the backward values eliminated: for `τ ≤ 1`,
`E|X_{i+1}|² ≤ (1 + c₀ τ) E|Xᵢ|² + τ bᵢ`, `c₀ = 1 + 8 β₁² ‖G‖² K²`, with
`bᵢ = 8 β₁² ‖G‖² ∑ₖ E|p⁽ᵏ⁾ᵢ|² + 4 E|χᵢ|² + 2 β₁² ‖G‖² ∑_c E‖Z_{c,i}‖² + 2 ∑ₐ E‖γ_{a,i}‖²`. -/
theorem eX_succ_le' (hτ1 : D.τ ≤ 1) (i : Fin N) :
    ∑ a, ∫ ω, X D E β₁ β₂ s hξ hξm a i.succ ω ^ 2 ∂μ
      ≤ (1 + D.τ * (1 + 8 * β₁ ^ 2 * ‖GX G‖ ^ 2 * K ^ 2))
          * ∑ a, ∫ ω, X D E β₁ β₂ s hξ hξm a i.castSucc ω ^ 2 ∂μ
        + D.τ * (8 * β₁ ^ 2 * ‖GX G‖ ^ 2
            * ∑ k, ∫ ω, HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) i.castSucc ω ^ 2 ∂μ
          + 4 * s.pχ i
          + 2 * β₁ ^ 2 * ‖GX G‖ ^ 2
            * ∑ c, ∫ ω, ‖((tuple D E β₁ β₂ s hξ hξm).bwd c).Z i ω‖ ^ 2 ∂μ
          + 2 * s.pγ i) := by
  have h1 := eX_succ_le D E (β₁ := β₁) (β₂ := β₂) s hξ hξm hτ1 i
  have h2 := eY_le D E s hK hξ hξm i.castSucc
  have hc : 0 ≤ 4 * D.τ * β₁ ^ 2 * ‖GX G‖ ^ 2 := by have := D.τ_nonneg; positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  nlinarith

/-- **The Grönwall bound on the forward values (d)**: for `τ ≤ 1` on a grid of horizon
`N τ ≤ T`, `E|Xᵢ|² ≤ e^{c₀ T} (E|ξ₀|² + ∑ⱼ τ bⱼ)` at every node. -/
theorem eX_le (hτ1 : D.τ ≤ 1) {T : ℝ}
    (hNT : (N : ℝ) * D.τ ≤ T) (i : Fin (N + 1)) :
    ∑ a, ∫ ω, X D E β₁ β₂ s hξ hξm a i ω ^ 2 ∂μ
      ≤ Real.exp ((1 + 8 * β₁ ^ 2 * ‖GX G‖ ^ 2 * K ^ 2) * T)
        * (∑ a, ∫ ω, ξ₀ a ω ^ 2 ∂μ
          + ∑ j : Fin N, D.τ * (8 * β₁ ^ 2 * ‖GX G‖ ^ 2
              * ∑ k, ∫ ω, HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) j.castSucc ω ^ 2 ∂μ
            + 4 * s.pχ j
            + 2 * β₁ ^ 2 * ‖GX G‖ ^ 2
              * ∑ c, ∫ ω, ‖((tuple D E β₁ β₂ s hξ hξm).bwd c).Z j ω‖ ^ 2 ∂μ
            + 2 * s.pγ j)) := by
  have hτ := D.τ_nonneg
  set c₀ := 1 + 8 * β₁ ^ 2 * ‖GX G‖ ^ 2 * K ^ 2 with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set eX : Fin (N + 1) → ℝ := fun k => ∑ a, ∫ ω, X D E β₁ β₂ s hξ hξm a k ω ^ 2 ∂μ
  set b : Fin N → ℝ := fun j => 8 * β₁ ^ 2 * ‖GX G‖ ^ 2
      * ∑ k, ∫ ω, HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) j.castSucc ω ^ 2 ∂μ
    + 4 * s.pχ j
    + 2 * β₁ ^ 2 * ‖GX G‖ ^ 2 * ∑ c, ∫ ω, ‖((tuple D E β₁ β₂ s hξ hξm).bwd c).Z j ω‖ ^ 2 ∂μ
    + 2 * s.pγ j
  have heX : ∀ k, 0 ≤ eX k := fun k =>
    Finset.sum_nonneg fun a _ => integral_nonneg fun ω => sq_nonneg _
  have hb : ∀ j, 0 ≤ b j := fun j => by
    have h1 : 0 ≤ ∑ k,
        ∫ ω, HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) j.castSucc ω ^ 2 ∂μ :=
      Finset.sum_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _
    have h2 : 0 ≤ s.pχ j := Finset.sum_nonneg fun a _ => sq_nonneg _
    have h3 : 0 ≤ ∑ c, ∫ ω, ‖((tuple D E β₁ β₂ s hξ hξm).bwd c).Z j ω‖ ^ 2 ∂μ :=
      Finset.sum_nonneg fun c _ => integral_nonneg fun ω => sq_nonneg _
    have h4 : 0 ≤ s.pγ j :=
      Finset.sum_nonneg fun a _ => integral_nonneg fun ω => sq_nonneg _
    simp only [b]
    positivity
  let A : ℕ → ℝ := fun k => if h : k ≤ N then eX ⟨k, Nat.lt_succ_of_le h⟩ else eX (Fin.last N)
  let B : ℕ → ℝ := fun k => if h : k < N then D.τ * b ⟨k, h⟩ else 0
  have hB : ∀ k, 0 ≤ B k := fun k => by
    simp only [B]
    split_ifs
    · exact mul_nonneg hτ (hb _)
    · exact le_rfl
  have hstep : ∀ k, A (k + 1) ≤ (1 + D.τ * c₀) * A k + B k := by
    intro k
    by_cases hk : k < N
    · have h := eX_succ_le' D E s hξ hξm hK hτ1 ⟨k, hk⟩
      simp only [A, B, dif_pos hk, dif_pos (Nat.succ_le_of_lt hk), dif_pos hk.le]
      exact h
    · have hA : A (k + 1) = A k := by
        simp only [A]
        rw [dif_neg (by omega)]
        by_cases hkN : k ≤ N
        · rw [dif_pos hkN]
          have : k = N := by omega
          subst this
          rfl
        · rw [dif_neg hkN]
      have hAk : 0 ≤ A k := by
        simp only [A]
        split_ifs <;> exact heX _
      simp only [B, dif_neg hk, add_zero, hA]
      nlinarith [mul_nonneg (mul_nonneg hτ hc₀0) hAk]
  have hG := gronwall_disc_exp A B (D.τ * c₀) (mul_nonneg hτ hc₀0)
    (by simp only [A]; split_ifs <;> exact heX _) hB hstep (i : ℕ)
  have hAi : A (i : ℕ) = eX i := by
    simp only [A, dif_pos (Nat.lt_succ_iff.mp i.isLt)]
  have hA0 : A 0 = ∑ a, ∫ ω, ξ₀ a ω ^ 2 ∂μ := by
    simp only [A, dif_pos (Nat.zero_le N)]
    rfl
  have hsum : ∑ k ∈ Finset.range (i : ℕ), B k ≤ ∑ j : Fin N, D.τ * b j := by
    have h1 : ∑ k ∈ Finset.range (i : ℕ), B k ≤ ∑ k ∈ Finset.range N, B k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (Nat.lt_succ_iff.mp i.isLt)) fun k _ _ => hB k
    have h2 : ∑ k ∈ Finset.range N, B k = ∑ j : Fin N, D.τ * b j := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => by simp only [B, dif_pos j.isLt]
    linarith
  have hexp : Real.exp (D.τ * c₀ * (i : ℕ)) ≤ Real.exp (c₀ * T) := by
    apply Real.exp_le_exp.mpr
    have hi : ((i : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have : D.τ * ((i : ℕ) : ℝ) ≤ T := by nlinarith
    nlinarith
  rw [hAi, hA0] at hG
  have hnn : 0 ≤ ∑ a, ∫ ω, ξ₀ a ω ^ 2 ∂μ + ∑ k ∈ Finset.range (i : ℕ), B k :=
    add_nonneg (Finset.sum_nonneg fun a _ => integral_nonneg fun ω => sq_nonneg _)
      (Finset.sum_nonneg fun k _ => hB k)
  calc eX i ≤ Real.exp (D.τ * c₀ * (i : ℕ)) * (∑ a, ∫ ω, ξ₀ a ω ^ 2 ∂μ
        + ∑ k ∈ Finset.range (i : ℕ), B k) := hG
    _ ≤ Real.exp (c₀ * T) * (∑ a, ∫ ω, ξ₀ a ω ^ 2 ∂μ + ∑ j : Fin N, D.τ * b j) :=
        mul_le_mul hexp (by linarith) hnn (Real.exp_pos _).le

omit hK

/-- **The bound of the linear base case, uniform in the mesh** (step (ii) of Appendix A.3): for
`β₁, β₂ ≥ 0`, on a grid of horizon `N τ ≤ T` with `τ ≤ 1` and `τ ‖G‖ (β₁ β₂)^{1/2} ≤ 1`, the vector
solution of the linear base case with source `s` and datum `ξ₀` satisfies
`maxₖ E|Xₖ|² + maxₖ E|Yₖ|² + ∑ᵢ τ ∑_c E‖Z_{c,i}‖² + E|M_N|² ≤ C_lin (E|ξ₀|² + E|ζ|² + P)`,
`C_lin = linBaseConst ‖G‖ β₁ β₂ T`. -/
theorem normSq_tuple_le (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hτ1 : D.τ ≤ 1)
    (hmesh : D.τ * ‖GX G‖ * Real.sqrt (β₁ * β₂) ≤ 1) {T : ℝ} (hNT : (N : ℝ) * D.τ ≤ T) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun k => ∑ a, ∫ ω, X D E β₁ β₂ s hξ hξm a k ω ^ 2 ∂μ)
      + Finset.univ.sup' Finset.univ_nonempty
        (fun k => ∑ c, ∫ ω, ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y k ω ^ 2 ∂μ)
      + ∑ i, D.τ * ∑ c, ∫ ω, ‖((tuple D E β₁ β₂ s hξ hξm).bwd c).Z i ω‖ ^ 2 ∂μ
      + ∑ c, ∫ ω, ((tuple D E β₁ β₂ s hξ hξm).bwd c).M (Fin.last N) ω ^ 2 ∂μ
      ≤ linBaseConst ‖GX G‖ β₁ β₂ T * (∑ a, ∫ ω, ξ₀ a ω ^ 2 ∂μ + s.pζ + s.normSq) := by
  have hK : ∀ k i, E.lam k * HLinearBase.P D (β₁ * E.lam k) β₂ i ^ 2
      ≤ riccatiConst ‖GX G‖ β₁ β₂ T ^ 2 := fun k i => by
    obtain ⟨h0, h1⟩ := HLinearBase.sqrt_lam_mul_P_le_riccatiConst D E hβ₁ hβ₂ hmesh hNT k i
    have h2 := pow_le_pow_left₀ h0 h1 2
    rwa [mul_pow, Real.sq_sqrt (E.lam_nonneg k)] at h2
  have hn : s.normSq = ∑ j, D.τ * (s.pχ j + s.pγ j + s.pφ j) := rfl
  rw [hn]
  exact le_linBaseConst_mul_of_bounds s.pχ s.pγ s.pφ
    (fun j => ∑ c, ∫ ω, ‖((tuple D E β₁ β₂ s hξ hξm).bwd c).Z j ω‖ ^ 2 ∂μ)
    (fun i => ∑ k, ∫ ω, HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω ^ 2 ∂μ)
    (fun k => ∑ a, ∫ ω, X D E β₁ β₂ s hξ hξm a k ω ^ 2 ∂μ)
    (fun k => ∑ c, ∫ ω, ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y k ω ^ 2 ∂μ)
    (fun k j => ∫ ω, ‖HLinearBase.Zp D (β₁ * E.lam k) β₂ (srcHat D E s k) j ω‖ ^ 2 ∂μ)
    (fun k j => ∫ ω, HLinearBase.Rp D (β₁ * E.lam k) β₂ (srcHat D E s k) j ω ^ 2 ∂μ)
    rfl D.τ_nonneg hNT
    (Finset.sum_nonneg fun a _ => integral_nonneg fun ω => sq_nonneg _) s.pζ_nonneg
    s.pχ_nonneg s.pγ_nonneg s.pφ_nonneg
    (fun k j => integral_nonneg fun ω => sq_nonneg _)
    (fun k j => integral_nonneg fun ω => sq_nonneg _)
    (sum_integral_p_sq_le D E s hK hβ₁ hβ₂) (sum_kw_le D E s hK hβ₁ hβ₂ hτ1)
    (sum_Z_le D E s hK hξ hξm hβ₁ hβ₂) (eM_eq D E (β₁ := β₁) (β₂ := β₂) s hξ hξm)
    (eX_le D E s hξ hξm hK hτ1 hNT) (eY_le D E s hK hξ hξm)

end HVecLinearBase

namespace HVecLinearBase
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {N n m : ℕ}

/-- **Existence for the vector linear base case, with the bound uniform in the mesh** (step (ii)
of Appendix A.3): for `β₁, β₂ ≥ 0`, on a grid of horizon `N τ ≤ T` with `τ ≤ 1` and
`τ ‖G‖ (β₁ β₂)^{1/2} ≤ 1`, every square-integrable adapted vector source `s` and every
square-integrable `ℱ₀`-measurable datum `ξ₀`, there is a vector tuple solving the scheme of the
linear `G`-monotone generator `(−β₁ Gᵀ y, −β₁ Gᵀ z, β₂ G x, G x)` perturbed by `s`, with datum
`ξ₀`, and with
`maxₖ E|Xₖ|² + maxₖ E|Yₖ|² + ∑ᵢ τ ∑_c E‖Z_{c,i}‖² + E|M_N|² ≤ C_lin (E|ξ₀|² + E|ζ|² + P)`. -/
theorem exists_tuple_le (D : HGridDrivers μ N H) (G : Matrix (Fin m) (Fin n) ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (s : HVecPert D n m) {ξ₀ : Fin n → Ω → ℝ}
    (hξ : ∀ a, MemLp (ξ₀ a) 2 μ) (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a))
    (hτ1 : D.τ ≤ 1) (hmesh : D.τ * ‖GX G‖ * Real.sqrt (β₁ * β₂) ≤ 1) {T : ℝ}
    (hNT : (N : ℝ) * D.τ ≤ T) :
    ∃ Θ : HVecTuple D n m, Θ.IsPerturbedScheme s ∧ (∀ a, (Θ.fwd a).X 0 = ξ₀ a)
      ∧ (∀ a i ω, (Θ.fwd a).b i ω = -β₁ * ∑ c, G c a * (Θ.bwd c).Y i.castSucc ω)
      ∧ (∀ a i ω, (Θ.fwd a).s i ω = -β₁ • ∑ c, G c a • (Θ.bwd c).Z i ω)
      ∧ (∀ c i ω, (Θ.bwd c).f i ω = β₂ * ∑ a, G c a * (Θ.fwd a).X i.castSucc ω)
      ∧ (∀ c ω, (Θ.bwd c).g ω = ∑ a, G c a * (Θ.fwd a).X (Fin.last N) ω)
      ∧ Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ a, ∫ ω, (Θ.fwd a).X k ω ^ 2 ∂μ)
        + Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ c, ∫ ω, (Θ.bwd c).Y k ω ^ 2 ∂μ)
        + ∑ i, D.τ * ∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂μ
        + ∑ c, ∫ ω, (Θ.bwd c).M (Fin.last N) ω ^ 2 ∂μ
        ≤ linBaseConst ‖GX G‖ β₁ β₂ T * (∑ a, ∫ ω, ξ₀ a ω ^ 2 ∂μ + s.pζ + s.normSq) := by
  obtain ⟨E⟩ := exists_eigenData G
  exact ⟨tuple D E β₁ β₂ s hξ hξm, isPerturbedScheme_tuple D E β₁ β₂ s hξ hξm hβ₁ hβ₂,
    fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    normSq_tuple_le D E (β₁ := β₁) (β₂ := β₂) s hξ hξm hβ₁ hβ₂ hτ1 hmesh hNT⟩

end HVecLinearBase

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}

/-- **The linear base case for the coefficients of the model, with the bound uniform in the
mesh** (step (ii) of Appendix A.3): for `β₁, β₂ ≥ 0`, on a grid of horizon `N τ ≤ T` with `τ ≤ 1`
and `τ ‖G‖ (β₁ β₂)^{1/2} ≤ 1`, every square-integrable adapted vector source `s` and every
square-integrable `ℱ₀`-measurable datum `ξ₀`, there is a vector tuple solving the scheme of the
linear generator `(−β₁ Gᵀ y, −β₁ Gᵀ z, −β₁ Gᵀ u, β₂ G x, G x)` with source `s` and initial value
`ξ₀`, following it, with
`maxₖ E|Xₖ|² + maxₖ E|Yₖ|² + ∑ᵢ τ ∑_c E‖Z_{c,i}‖² + E|M_N|² ≤ C_lin (E|ξ₀|² + E|ζ|² + P)`,
`C_lin = linBaseConst ‖G‖ β₁ β₂ T`. -/
theorem exists_solves_linearGenerator_le (G : Matrix (Fin m) (Fin n) ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (s : HVecPert D n m) {ξ₀ : Fin n → Ω → ℝ}
    (hξ : ∀ a, MemLp (ξ₀ a) 2 μ) (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a))
    (hτ1 : D.τ ≤ 1) (hmesh : D.τ * ‖GX G‖ * Real.sqrt (β₁ * β₂) ≤ 1) {T : ℝ}
    (hNT : (N : ℝ) * D.τ ≤ T) :
    ∃ Θ : HVecTuple D n m, Θ.Solves (linearGenerator G β₁ β₂) T s
      ∧ Θ.Follows (linearGenerator G β₁ β₂) T ∧ (∀ a, (Θ.fwd a).X 0 = ξ₀ a)
      ∧ Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ a, ∫ ω, (Θ.fwd a).X k ω ^ 2 ∂μ)
        + Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ c, ∫ ω, (Θ.bwd c).Y k ω ^ 2 ∂μ)
        + ∑ i, D.τ * ∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂μ
        + ∑ c, ∫ ω, (Θ.bwd c).M (Fin.last N) ω ^ 2 ∂μ
        ≤ linBaseConst ‖GX G‖ β₁ β₂ T * (∑ a, ∫ ω, ξ₀ a ω ^ 2 ∂μ + s.pζ + s.normSq) := by
  obtain ⟨Θ, hs, h0, hb, hS, hf, hg, hbd⟩ :=
    HVecLinearBase.exists_tuple_le D G hβ₁ hβ₂ s hξ hξm hτ1 hmesh hNT
  have hF : Θ.Follows (linearGenerator G β₁ β₂) T :=
    ⟨fun i a => funext fun ω => by rw [hb, evalB_linearGenerator],
      fun i a => funext fun ω => by rw [hS, evalS_linearGenerator],
      fun i c => funext fun ω => by rw [hf, evalF_linearGenerator],
      fun c => funext fun ω => by rw [hg, evalG_linearGenerator]⟩
  exact ⟨Θ, solves_of_isPerturbedScheme hs hF, hF, h0, hbd⟩

end HVecTuple

end APosteriori.CoupledFBSDEJ
