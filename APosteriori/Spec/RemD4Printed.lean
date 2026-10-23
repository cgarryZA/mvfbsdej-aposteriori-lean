/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.Examples
import MVFBSDEJ.WellPosedness.Robustness.CouplingNorm

/-!
# Remark D.1: joint admissibility of the linear benchmark with the printed data

Remark D.1 of the a-posteriori paper: for the linear benchmark of §6.1.1,

`b = ā G⁺G 𝔼X − β₁ Gᵀ Y`, `σ = σ₀ − β₁ Gᵀ Z`, `h = h₀ − β₁ Gᵀ U`,
`f = β₂ G X + c̄ G 𝔼X`, `g = G X + Ḡ G 𝔼X`,

under the hypotheses of Remark D.1, one set of data serves every hypothesis at once: the matrix
`G`, `α = 1`, `β̂ᵢ = min{βᵢ, λ_min}` and

`L = max{β₁ ‖G‖, β₂ ‖G‖, |ā| + |c̄| ‖G‖, ‖G‖ max{1, |Ḡ|}}`,

with `λ_min > 0` the smallest eigenvalue of the dissipation matrix
`M = [[β₂ + c̄, −|ā| √c_G / 2], [−|ā| √c_G / 2, β₁]]`, `c_G = s_min(G)⁻²`, satisfy Assumptions 2.3
and 2.5, Convention 3.1 for every `N` and Assumption C.1 with `L_μ = L`.

* **Assumption 2.3.** `‖G⁺G‖ ≤ 1`, `|m_X(μ) − m_X(μ')| ≤ W₂(μ, μ')`, and `Gᵀ` acting on the
  channels `Y`, `Z`, `U` has norm at most `‖G‖`, so
  `|δb| + |δσ|_F + ‖δh‖ + |δf| ≤ β₂ ‖G‖ |δX| + β₁ ‖G‖ (|δY| + |δZ|_F + ‖δU‖)
    + (|ā| + |c̄| ‖G‖) W₂(μ, μ')` and `|δg_T| ≤ ‖G‖ |δX_T| + |Ḡ| ‖G‖ W₂(ρ, ρ')`.
* **Assumption 2.5.** The smallest eigenvalue of a symmetric `2 × 2` matrix `[[p, q], [q, r]]`
  is `((p + r) − √((p − r)² + 4 q²)) / 2`, a function of `q²`, so `M` has the smallest eigenvalue
  of the matrix with off-diagonal entries `−ā √c_G / 2`; it bounds the quadratic form from below:
  `p x² + 2 q x y + r y² ≥ λ_min (x² + y²)`. With this floor the interior inequality of Assumption
  2.5 holds with `β̂₁, β̂₂`; the determinant condition makes `λ_min` positive.
* **Convention 3.1.** The coefficients do not depend on the time.

## Main definitions

* `lambdaMin2` — `((p + r) − √((p − r)² + 4 q²)) / 2`.
* `benchLambdaMin` — the smallest eigenvalue `λ_min` of the dissipation matrix `M`.
* `benchLipPrinted` — the printed constant `L`.

## Main statements

* `quad_ge_lambdaMin2` — the Rayleigh bound of the `2 × 2` form.
* `quad2_ge_benchLambdaMin`, `benchLambdaMin_pos` — the Rayleigh bound of the dissipation form
  with `λ_min`, and `λ_min > 0` under the determinant condition.
* `lipschitzCoefficients_bench_printed`, `lipschitzTerminalP2_bench_printed` — the bounds of
  Assumption 2.3 with the printed `L`.
* `bench_assumptionsB_printed` — Remark D.1: the bundle.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law Matrix

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
        APosteriori.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec APosteriori.CoupledFBSDEJ.Dissipation

/-! ### The smallest eigenvalue of a symmetric `2 × 2` matrix -/

section Eigen

/-- The smallest eigenvalue `((p + r) − √((p − r)² + 4 q²)) / 2` of the symmetric matrix
`[[p, q], [q, r]]`. -/
noncomputable def lambdaMin2 (p q r : ℝ) : ℝ :=
  ((p + r) - Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2)) / 2

variable {p q r : ℝ}

/-- The square root in `lambdaMin2` squares to the discriminant. -/
theorem sq_sqrt_disc (p q r : ℝ) :
    Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2) ^ 2 = (p - r) ^ 2 + 4 * q ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `p − λ_min` and `r − λ_min` are nonnegative, with product `q²`. -/
theorem lambdaMin2_shift (p q r : ℝ) :
    0 ≤ p - lambdaMin2 p q r ∧ 0 ≤ r - lambdaMin2 p q r
      ∧ (p - lambdaMin2 p q r) * (r - lambdaMin2 p q r) = q ^ 2 := by
  have hs := sq_sqrt_disc p q r
  have hs0 := Real.sqrt_nonneg ((p - r) ^ 2 + 4 * q ^ 2)
  set s := Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2)
  have hpr : |p - r| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q])
  have e1 : p - lambdaMin2 p q r = (p - r + s) / 2 := by unfold lambdaMin2; ring
  have e2 : r - lambdaMin2 p q r = (r - p + s) / 2 := by unfold lambdaMin2; ring
  rw [e1, e2]
  refine ⟨by linarith [neg_abs_le (p - r)], by linarith [le_abs_self (p - r)], ?_⟩
  nlinarith

/-- A binary quadratic form `A x² + 2 q x y + C y²` with `A, C ≥ 0` and `A C = q²` is
nonnegative: `(A + C)` times it is `(A x + q y)² + (q x + C y)²`. -/
theorem quad_nonneg_of_mul_eq_sq {A C q : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hAC : A * C = q ^ 2)
    (x y : ℝ) : 0 ≤ A * x ^ 2 + 2 * q * x * y + C * y ^ 2 := by
  have key : (A + C) * (A * x ^ 2 + 2 * q * x * y + C * y ^ 2)
      = (A * x + q * y) ^ 2 + (q * x + C * y) ^ 2 := by
    linear_combination (x ^ 2 + y ^ 2) * hAC
  rcases (add_nonneg hA hC).lt_or_eq with hpos | hzero
  · have h0 : 0 ≤ (A + C) * (A * x ^ 2 + 2 * q * x * y + C * y ^ 2) := by
      rw [key]; positivity
    exact (mul_nonneg_iff_of_pos_left hpos).mp h0
  · have hA0 : A = 0 := by linarith
    have hC0 : C = 0 := by linarith
    have hq0 : q = 0 := by
      have : q ^ 2 = 0 := by rw [← hAC, hA0, zero_mul]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    rw [hA0, hC0, hq0]
    simp

/-- **The Rayleigh bound for a symmetric `2 × 2` matrix**:
`p x² + 2 q x y + r y² ≥ λ_min (x² + y²)`, `λ_min = lambdaMin2 p q r`. -/
theorem quad_ge_lambdaMin2 (p q r x y : ℝ) :
    lambdaMin2 p q r * (x ^ 2 + y ^ 2) ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2 := by
  obtain ⟨hA, hC, hAC⟩ := lambdaMin2_shift p q r
  have h := quad_nonneg_of_mul_eq_sq hA hC hAC x y
  have e : p * x ^ 2 + 2 * q * x * y + r * y ^ 2
      = lambdaMin2 p q r * (x ^ 2 + y ^ 2)
        + ((p - lambdaMin2 p q r) * x ^ 2 + 2 * q * x * y + (r - lambdaMin2 p q r) * y ^ 2) := by
    ring
  linarith

/-- **`λ_min` is positive exactly when the matrix is positive definite**: for `p + r > 0` and
`q² < p r`, `λ_min > 0`. -/
theorem lambdaMin2_pos (hpr : 0 < p + r) (hdet : q ^ 2 < p * r) : 0 < lambdaMin2 p q r := by
  have hs := sq_sqrt_disc p q r
  have hs0 := Real.sqrt_nonneg ((p - r) ^ 2 + 4 * q ^ 2)
  unfold lambdaMin2
  have : Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2) < p + r := by
    rw [Real.sqrt_lt' hpr]
    nlinarith
  linarith

end Eigen

/-! ### The dissipation matrix of the benchmark -/

section Matrix

variable {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar β₁ β₂ : ℝ)

/-- The smallest eigenvalue `λ_min` of the dissipation matrix
`M = [[β₂ + c̄, −|ā| √c_G / 2], [−|ā| √c_G / 2, β₁]]`, computed with the off-diagonal entry
`−ā √c_G / 2`, which has the same square. -/
noncomputable def benchLambdaMin : ℝ :=
  lambdaMin2 (β₂ + cbar) (-(abar * Real.sqrt ((sMin G ^ 2)⁻¹) / 2)) β₁

/-- `√c_G = s_min(G)⁻¹`. -/
theorem sqrt_cG : Real.sqrt ((sMin G ^ 2)⁻¹) = (sMin G)⁻¹ := by
  rw [Real.sqrt_inv, Real.sqrt_sq (sMin_nonneg G)]

variable {G abar cbar β₁ β₂}

/-- **The Rayleigh bound of the benchmark's dissipation form**:
`(β₂ + c̄) x² − ā √c_G x y + β₁ y² ≥ λ_min (x² + y²)`. -/
theorem quad2_ge_benchLambdaMin (x y : ℝ) :
    benchLambdaMin G abar cbar β₁ β₂ * (x ^ 2 + y ^ 2)
      ≤ quad2 β₁ β₂ cbar abar (sMin G)⁻¹ x y := by
  have h := quad_ge_lambdaMin2 (β₂ + cbar) (-(abar * Real.sqrt ((sMin G ^ 2)⁻¹) / 2)) β₁ x y
  rw [sqrt_cG] at h
  unfold benchLambdaMin quad2
  rw [sqrt_cG]
  linarith

/-- **`λ_min > 0` under the determinant condition** `ā² c_G / 4 < (β₂ + c̄) β₁` with `β₁ > 0`. -/
theorem benchLambdaMin_pos (hβ₁ : 0 < β₁)
    (hdet : abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁) :
    0 < benchLambdaMin G abar cbar β₁ β₂ := by
  have hdet' : abar ^ 2 * (sMin G)⁻¹ ^ 2 / 4 < (β₂ + cbar) * β₁ := det_inv_sMin_iff.mpr hdet
  have ha := APosteriori.add_pos_of_det hβ₁ hdet'
  refine lambdaMin2_pos (by linarith) ?_
  have hsq : Real.sqrt ((sMin G ^ 2)⁻¹) ^ 2 = (sMin G ^ 2)⁻¹ := Real.sq_sqrt (by positivity)
  nlinarith

end Matrix

/-! ### Assumption 2.3 with the printed constant -/

section Lipschitz

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

variable (G abar cbar Gbar β₁ β₂) in
/-- The printed Lipschitz constant
`L = max{β₁ ‖G‖, β₂ ‖G‖, |ā| + |c̄| ‖G‖, ‖G‖ max{1, |Ḡ|}}` of Remark D.1. -/
noncomputable def benchLipPrinted : ℝ :=
  max (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) (|abar| + |cbar| * ‖GX G‖))
    (‖GX G‖ * max 1 |Gbar|)

/-- The printed constant is nonnegative. -/
theorem benchLipPrinted_nonneg : 0 ≤ benchLipPrinted G abar cbar Gbar β₁ β₂ :=
  le_max_of_le_right (mul_nonneg (norm_nonneg _) (le_max_of_le_left zero_le_one))

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **Assumption 2.3, interior, pointwise, for the benchmark with the printed constant**: for
`β₁, β₂ ≥ 0`, at every time, pair of points and pair of laws,
`|δb| + |δσ|_F + ‖δh‖ + |δf| ≤ β₂ ‖G‖ |δX| + β₁ ‖G‖ (|δY| + |δZ|_F + ‖δU‖)
  + (|ā| + |c̄| ‖G‖) W₂(μ, μ') ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖ + W₂(μ, μ'))`. -/
theorem lipschitzCoefficients_bench_printed (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    LipschitzCoefficients (benchLipPrinted G abar cbar Gbar β₁ β₂)
      (w2H (HX := EuclideanSpace ℝ (Fin n)) (HY := EuclideanSpace ℝ (Fin m))
        (HZY := EuclideanSpace ℝ (Fin m × Fin d)) (HUY := Lp (EuclideanSpace ℝ (Fin m)) 2 ν))
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).b (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).f := by
  intro t θ θ' μ μ'
  simp only [benchCoeffs]
  have hm := norm_tupleMean_fst_sub_le μ μ'
  have hA : ‖ContinuousLinearMap.adjoint (GX G)‖ = ‖GX G‖ := LinearIsometryEquiv.norm_map _ _
  have hAz := norm_adjoint_GZ_le (d := d) G
  have hAu := norm_adjoint_GU_le G ν
  generalize ContinuousLinearMap.adjoint (GX G) = A at hA
  generalize ContinuousLinearMap.adjoint (GZ (d := d) G) = Az at hAz
  generalize ContinuousLinearMap.adjoint (GU G ν) = Au at hAu
  have eb : abar • kerPerpProj G (tupleMean μ).1 - β₁ • A θ.2.1
      - (abar • kerPerpProj G (tupleMean μ').1 - β₁ • A θ'.2.1)
      = abar • kerPerpProj G ((tupleMean μ).1 - (tupleMean μ').1)
        - β₁ • A (θ.2.1 - θ'.2.1) := by
    rw [map_sub, map_sub]; module
  have eσ : σ₀ - β₁ • Az θ.2.2.1 - (σ₀ - β₁ • Az θ'.2.2.1)
      = (0 : ℝ) • σ₀ - β₁ • Az (θ.2.2.1 - θ'.2.2.1) := by
    rw [map_sub]; module
  have eh : h₀ - β₁ • Au θ.2.2.2 - (h₀ - β₁ • Au θ'.2.2.2)
      = (0 : ℝ) • h₀ - β₁ • Au (θ.2.2.2 - θ'.2.2.2) := by
    rw [map_sub]; module
  have ef : β₂ • GX G θ.1 + cbar • GX G (tupleMean μ).1
        - (β₂ • GX G θ'.1 + cbar • GX G (tupleMean μ').1)
      = β₂ • GX G (θ.1 - θ'.1) - (-cbar) • GX G ((tupleMean μ).1 - (tupleMean μ').1) := by
    rw [map_sub, map_sub]; module
  generalize (tupleMean μ).1 - (tupleMean μ').1 = δm at hm eb ef
  set nG := ‖GX G‖
  have nG0 : 0 ≤ nG := norm_nonneg _
  set x := ‖θ.1 - θ'.1‖
  set y := ‖θ.2.1 - θ'.2.1‖
  set z := ‖θ.2.2.1 - θ'.2.2.1‖
  set u := ‖θ.2.2.2 - θ'.2.2.2‖
  set W := w2H μ μ'
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hz0 : 0 ≤ z := norm_nonneg _
  have hu0 : 0 ≤ u := norm_nonneg _
  have hW0 : 0 ≤ ‖δm‖ := norm_nonneg _
  have hb : ‖abar • kerPerpProj G δm - β₁ • A (θ.2.1 - θ'.2.1)‖
      ≤ |abar| * W + β₁ * nG * y := by
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    have h2 : ‖A (θ.2.1 - θ'.2.1)‖ ≤ nG * y := hA ▸ A.le_opNorm _
    rw [abs_of_nonneg hβ₁, mul_assoc β₁]
    exact add_le_add (mul_le_mul_of_nonneg_left ((norm_kerPerpProj_le G δm).trans hm)
      (abs_nonneg _)) (mul_le_mul_of_nonneg_left h2 hβ₁)
  have hσ : ‖(0 : ℝ) • σ₀ - β₁ • Az (θ.2.2.1 - θ'.2.2.1)‖ ≤ β₁ * nG * z := by
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    have h2 : ‖Az (θ.2.2.1 - θ'.2.2.1)‖ ≤ nG * z :=
      (Az.le_opNorm _).trans (mul_le_mul_of_nonneg_right hAz hz0)
    rw [abs_zero, zero_mul, zero_add, abs_of_nonneg hβ₁, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hβ₁
  have hh : ‖(0 : ℝ) • h₀ - β₁ • Au (θ.2.2.2 - θ'.2.2.2)‖ ≤ β₁ * nG * u := by
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    have h2 : ‖Au (θ.2.2.2 - θ'.2.2.2)‖ ≤ nG * u :=
      (Au.le_opNorm _).trans (mul_le_mul_of_nonneg_right hAu hu0)
    rw [abs_zero, zero_mul, zero_add, abs_of_nonneg hβ₁, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hβ₁
  have hf : ‖β₂ • GX G (θ.1 - θ'.1) - (-cbar) • GX G δm‖ ≤ β₂ * nG * x + |cbar| * nG * W := by
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    rw [abs_neg, abs_of_nonneg hβ₂, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left ((GX G).le_opNorm _) hβ₂)
      (mul_le_mul_of_nonneg_left (((GX G).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hm nG0)) (abs_nonneg _))
  rw [eb, eσ, eh, ef]
  have hW : 0 ≤ W := w2H_nonneg _ _
  set L := benchLipPrinted G abar cbar Gbar β₁ β₂
  have hL1 : β₁ * nG ≤ L :=
    le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hL2 : β₂ * nG ≤ L :=
    le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hL3 : |abar| + |cbar| * nG ≤ L := le_max_of_le_left (le_max_right _ _)
  have e : tupleNorm (θ - θ') = x + y + z + u := rfl
  rw [e]
  have c1 := mul_le_mul_of_nonneg_right hL2 hx0
  have c2 := mul_le_mul_of_nonneg_right hL1 hy0
  have c3 := mul_le_mul_of_nonneg_right hL1 hz0
  have c4 := mul_le_mul_of_nonneg_right hL1 hu0
  have c5 := mul_le_mul_of_nonneg_right hL3 hW
  have e2 : L * (x + y + z + u + W) = L * x + L * y + L * z + L * u + L * W := by ring
  rw [e2]
  nlinarith

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **Assumption 2.3, terminal, pointwise, for the benchmark with the printed constant**:
`|g(x, ρ) − g(x', ρ')| ≤ ‖G‖ |x − x'| + |Ḡ| ‖G‖ W₂(ρ, ρ') ≤ L (|x − x'| + W₂(ρ, ρ'))`. -/
theorem lipschitzTerminalP2_bench_printed :
    LipschitzTerminalP2 (benchLipPrinted G abar cbar Gbar β₁ β₂)
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g := by
  intro x x' ρ ρ'
  have e : GX G x + Gbar • GX G (barycentre ρ) - (GX G x' + Gbar • GX G (barycentre ρ'))
      = (1 : ℝ) • GX G (x - x') - (-Gbar) • GX G (barycentre ρ - barycentre ρ') := by
    rw [map_sub, map_sub]; module
  simp only [benchCoeffs]
  rw [e]
  refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
  have h1 := (GX G).le_opNorm (x - x')
  have h2 := (GX G).le_opNorm (barycentre ρ - barycentre ρ')
  have h3 := norm_barycentre_sub_le ρ ρ'
  have nG := norm_nonneg (GX G)
  have nx := norm_nonneg (x - x')
  have hw := w2P_nonneg ρ ρ'
  have aG := abs_nonneg Gbar
  rw [abs_one, one_mul, abs_neg]
  have h4 : |Gbar| * ‖GX G (barycentre ρ - barycentre ρ')‖ ≤ |Gbar| * (‖GX G‖ * w2P ρ ρ') :=
    mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 nG)) aG
  have hM : ‖GX G‖ * max 1 |Gbar| ≤ benchLipPrinted G abar cbar Gbar β₁ β₂ := le_max_right _ _
  have hm1 : ‖GX G‖ ≤ ‖GX G‖ * max 1 |Gbar| :=
    le_mul_of_one_le_right nG (le_max_left _ _)
  have hm2 : |Gbar| * ‖GX G‖ ≤ ‖GX G‖ * max 1 |Gbar| := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) nG
  have c1 := mul_le_mul_of_nonneg_right (hm1.trans hM) nx
  have c2 := mul_le_mul_of_nonneg_right (hm2.trans hM) hw
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- **Assumption 2.3 for the benchmark with the printed constant**, for `β₁, β₂ ≥ 0`. -/
theorem assumption23_bench_printed (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    Assumption23 ℱ P T (benchLipPrinted G abar cbar Gbar β₁ β₂)
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) :=
  assumption23_iff.mpr ⟨benchLipPrinted_nonneg,
    Eventually.of_forall fun t Θ Θ' _ _ _ _ => Eventually.of_forall fun ω =>
      lipschitzCoefficients_bench_printed hβ₁ hβ₂ t (Θ ω) (Θ' ω) _ _,
    terminalLipschitz_of_lipschitzTerminalP2 lipschitzTerminalP2_bench_printed⟩

/-- **Assumption C.1 for the benchmark with `L_μ` the printed constant.** -/
theorem assumptionC1_bench_printed (T : ℝ) :
    AssumptionC1 T (benchLipPrinted G abar cbar Gbar β₁ β₂)
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) := by
  refine (assumptionC1_bench T).mono (max_le ?_ ?_)
  · exact le_max_of_le_left (le_max_right _ _)
  · unfold benchLawLipT
    have nG := norm_nonneg (GX G)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 |Gbar|) nG).trans (le_max_right _ _)

end Lipschitz

/-! ### Remark D.1 -/

section RemarkD4

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- **Assumption 2.5 for the benchmark with `β̂ᵢ = min{βᵢ, λ_min}`**: under the hypotheses of
Remark D.1, with `λ_min` the smallest eigenvalue of the dissipation matrix, the constants
`(1, β̂₁, β̂₂)` are admissible and the interior and terminal inequalities of Assumption 2.5 hold
with them along the diagonal. -/
theorem assumption25_bench_printed (hG : G.rank = min m n) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (hβ₂m : n < m → 0 < β₂) (hGbar : 0 ≤ Gbar)
    (hdet : abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁) :
    0 < benchLambdaMin G abar cbar β₁ β₂
      ∧ Constants n m 1 (min β₁ (benchLambdaMin G abar cbar β₁ β₂))
          (min β₂ (benchLambdaMin G abar cbar β₁ β₂))
      ∧ DiagonalMonotone ℱ P T G (min β₁ (benchLambdaMin G abar cbar β₁ β₂))
          (min β₂ (benchLambdaMin G abar cbar β₁ β₂))
          (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ TerminalMonotone ℱ P T G 1 (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g := by
  have hlam := benchLambdaMin_pos hβ₁ hdet
  exact ⟨hlam, APosteriori.constants_bench hβ₁ hβ₂ hβ₂m hlam,
    APosteriori.diagonalMonotone_bench_of_floor (APosteriori.norm_kerPerpProj_le_inv_sMin_mul hG)
      quad2_ge_benchLambdaMin,
    APosteriori.terminalMonotone_bench hGbar⟩

/-- **Remark D.1: joint admissibility of the linear benchmark with the printed data.** Over any
filtered probability space, for a horizon `T > 0` and `ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)`, under the
hypotheses of Remark D.1 (`G` of full rank, `β₁ > 0`, `β₂ ≥ 0` with `β₂ > 0` when `m > n`,
`Ḡ ≥ 0`, `ā² c_G / 4 < (β₂ + c̄) β₁`), with `λ_min > 0` the smallest eigenvalue of the dissipation
matrix, `β̂ᵢ = min{βᵢ, λ_min}` and `L = max{β₁ ‖G‖, β₂ ‖G‖, |ā| + |c̄| ‖G‖, ‖G‖ max{1, |Ḡ|}}`:
the joint Borel measurability of §2.2, Assumption 2.2 with `ξ₀`, Assumption 2.3 with `L`, Assumption
2.5 with `G`, `α = 1` and `β̂₁, β̂₂`, Convention 3.1 on every grid with `G`, `L` and `β̂₁, β̂₂`,
Assumption 5.4 with `ω ≡ 0`, and Assumption C.1 with `L_μ = L`. -/
theorem bench_assumptionsB_printed (hT : 0 < T) (hG : G.rank = min m n) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 ≤ β₂) (hβ₂m : n < m → 0 < β₂) (hGbar : 0 ≤ Gbar)
    (hdet : abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁)
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)} (hξ₀ : StronglyMeasurable[ℱ 0] ξ₀)
    (hξ₀2 : MemLp ξ₀ 2 P) :
    0 < benchLambdaMin G abar cbar β₁ β₂
      ∧ JointBorel T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ Assumption22 ℱ P T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀
      ∧ Assumption23 ℱ P T (benchLipPrinted G abar cbar Gbar β₁ β₂)
          (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ Assumption25 ℱ P T G 1 (min β₁ (benchLambdaMin G abar cbar β₁ β₂))
          (min β₂ (benchLambdaMin G abar cbar β₁ β₂))
          (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ (∀ N, Convention31 ℱ P T N G (benchLipPrinted G abar cbar Gbar β₁ β₂)
          (min β₁ (benchLambdaMin G abar cbar β₁ β₂))
          (min β₂ (benchLambdaMin G abar cbar β₁ β₂))
          (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀))
      ∧ CoeffTimeRegular T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ AssumptionC1 T (benchLipPrinted G abar cbar Gbar β₁ β₂)
          (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) := by
  have hJ := jointBorel_bench (ν := ν) (G := G) (abar := abar) (cbar := cbar) (Gbar := Gbar)
    (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) T
  have h23 := assumption23_bench_printed (ℱ := ℱ) (P := P) (T := T) (ν := ν) (G := G)
    (abar := abar) (cbar := cbar) (Gbar := Gbar) (σ₀ := σ₀) (h₀ := h₀) hβ₁.le hβ₂
  obtain ⟨hlam, hconst, hM, hMT⟩ := assumption25_bench_printed (ℱ := ℱ) (P := P) (T := T)
    (ν := ν) (σ₀ := σ₀) (h₀ := h₀) hG hβ₁ hβ₂ hβ₂m hGbar hdet
  have h25 := Assumption25.of_monotone hJ h23 hconst hM hMT
  have hreg := APosteriori.coeffTimeRegular_bench (ν := ν) (G := G) (abar := abar)
    (cbar := cbar) (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) T
  exact ⟨hlam, hJ, ⟨hξ₀, hξ₀2, originValues_iff_coeffOrigin.mpr (APosteriori.coeffOrigin_bench T)⟩,
    h23, h25, convention31_of_assumptions hT hJ h23 h25 hreg, hreg, assumptionC1_bench_printed T⟩

end RemarkD4

end APosteriori.Spec
