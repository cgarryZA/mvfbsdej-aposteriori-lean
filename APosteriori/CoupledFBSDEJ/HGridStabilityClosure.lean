/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridStability

/-!
# The per-step energy bounds of the difference, with Hilbert-valued integrands

For the difference `δ = Θ − Θ'` of an exact solution and a perturbed grid tuple with integrands in
a real inner product space `H`, the forward relation of the difference gives the per-step bound
`‖δXᵢ₊₁‖² ≤ (1 + τ) ‖δXᵢ‖² + 2 (τ + τ²) (‖δbᵢ‖² + ‖χᵢ‖²) + 2τ (E‖δsᵢ‖² + E‖γᵢ‖²)` behind the
forward estimate (A.6). The backward relation, the per-step energy identity and the degree-one
Young split at `θ` give the coercive per-step bound (A.7). The mesh-weighted integrand error
`∑ᵢ τ E‖δZᵢ‖²` enters the closure of Proposition 3.5.

## Main definitions

* `HGridTuple.SZU` — the mesh-weighted integrand error.

## Main statements

* `HGridTuple.forward_step_bound_raw` — the forward per-step energy bound.
* `HGridTuple.backward_step_bound_raw` — the backward coercive per-step bound.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-! ### The forward and backward energy estimates of the difference -/

namespace HGridTuple
open APosteriori

variable {D : HGridDrivers μ N H} {Θ Θ' : HGridTuple D} {pert : HPerturbation D}

/-- The forward per-step energy bound of the difference through the coefficient differences
and the defects:
`‖δXᵢ₊₁‖² ≤ (1 + τ) ‖δXᵢ‖² + 2 (τ + τ²) (‖δbᵢ‖² + ‖χᵢ‖²) + 2τ (E‖δsᵢ‖² + E‖γᵢ‖²)`. -/
theorem forward_step_bound_raw (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) (i : Fin N) :
    ‖Θ.dX Θ' i.succ‖ ^ 2
      ≤ (1 + D.τ) * ‖Θ.dX Θ' i.castSucc‖ ^ 2
        + (D.τ + D.τ ^ 2) * (2 * (‖Θ.db Θ' i‖ ^ 2 + ‖pert.χv i‖ ^ 2))
        + 2 * (D.τ * Θ.eδs Θ' i + D.τ * pert.eγ i) := by
  have hτ := D.τ_nonneg
  have hpast : D.IsPast i (Θ.dX Θ' i.castSucc + D.τ • (Θ.db Θ' i - pert.χv i)) :=
    (Θ.isPast_dX Θ' i).add (((Θ.isPast_db Θ' i).sub (pert.isPast_χv i)).smul D.τ)
  have horth : inner ℝ (Θ.dX Θ' i.castSucc + D.τ • (Θ.db Θ' i - pert.χv i))
      (Θ.dsIncr Θ' i - pert.γIncr i) = 0 := by
    rw [inner_sub_right, dsIncr_eq, HPerturbation.γIncr, hpast.inner_I, hpast.inner_I,
      sub_zero]
  have hpyth : ‖Θ.dX Θ' i.succ‖ ^ 2
      = ‖Θ.dX Θ' i.castSucc + D.τ • (Θ.db Θ' i - pert.χv i)‖ ^ 2
        + ‖Θ.dsIncr Θ' i - pert.γIncr i‖ ^ 2 := by
    rw [dX_succ hΘ h' i, norm_add_sq_real, horth]; ring
  have hyoung : ‖Θ.dX Θ' i.castSucc + D.τ • (Θ.db Θ' i - pert.χv i)‖ ^ 2
      ≤ (1 + D.τ) * ‖Θ.dX Θ' i.castSucc‖ ^ 2
        + (D.τ + D.τ ^ 2) * ‖Θ.db Θ' i - pert.χv i‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ,
      mul_pow]
    have := real_inner_le_norm (Θ.dX Θ' i.castSucc) (Θ.db Θ' i - pert.χv i)
    nlinarith [sq_nonneg (‖Θ.dX Θ' i.castSucc‖ - ‖Θ.db Θ' i - pert.χv i‖), norm_nonneg
      (Θ.dX Θ' i.castSucc), norm_nonneg (Θ.db Θ' i - pert.χv i), hτ,
      mul_le_mul_of_nonneg_left this hτ]
  have hu := norm_sub_sq_le_two (Θ.db Θ' i) (pert.χv i)
  have hm : ‖Θ.dsIncr Θ' i - pert.γIncr i‖ ^ 2
      ≤ 2 * (D.τ * Θ.eδs Θ' i + D.τ * pert.eγ i) := by
    have h1 := norm_sub_sq_le_two (Θ.dsIncr Θ' i) (pert.γIncr i)
    rw [Θ.norm_dsIncr_sq Θ' i, pert.norm_γIncr_sq i] at h1
    linarith
  have hτ2 : 0 ≤ D.τ + D.τ ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hu hτ2
  rw [hpyth]
  linarith

/-- The backward per-step energy bound of the difference through the driver differences and the
defects, with the Young split at `θ` and `L + 1`:
`‖δYᵢ‖² + τ E‖δZᵢ‖² + ‖ΔδMᵢ‖²
  ≤ ‖δYᵢ₊₁‖² + ((L + 1)/θ + 1) τ ‖δYᵢ‖² + (θ/(L + 1)) τ ‖δfᵢ‖² + τ ‖φᵢ‖²`. -/
theorem backward_step_bound_raw [IsProbabilityMeasure μ] (hΘ : Θ.IsScheme)
    (h' : Θ'.IsPerturbedScheme pert) {L : ℝ} (hL : 0 ≤ L) {θ : ℝ} (hθ : 0 < θ) (i : Fin N) :
    ‖Θ.dY Θ' i.castSucc‖ ^ 2 + D.τ * Θ.eδZ Θ' i + ‖Θ.ddM Θ' i‖ ^ 2
      ≤ ‖Θ.dY Θ' i.succ‖ ^ 2 + ((L + 1) / θ + 1) * D.τ * ‖Θ.dY Θ' i.castSucc‖ ^ 2
        + θ / (L + 1) * D.τ * ‖Θ.df Θ' i‖ ^ 2 + D.τ * ‖pert.φv i‖ ^ 2 := by
  have hτ := D.τ_nonneg
  have hpast : D.IsPast i (Θ.dY Θ' i.castSucc - D.τ • (Θ.df Θ' i + pert.φv i)) :=
    (Θ.isPast_dY Θ' i).sub (((Θ.isPast_df Θ' i).add (pert.isPast_φv i)).smul D.τ)
  have hdec : Θ.dY Θ' i.succ = Θ.dY Θ' i.castSucc - D.τ • (Θ.df Θ' i + pert.φv i)
      + Θ.dzIncr Θ' i + 0 + Θ.ddM Θ' i := by
    rw [add_zero]; exact dY_succ hΘ h' i
  have hoZ : inner ℝ (Θ.dY Θ' i.castSucc - D.τ • (Θ.df Θ' i + pert.φv i))
      (Θ.dzIncr Θ' i) = 0 := by
    rw [dzIncr_eq]; exact hpast.inner_I _
  have hoM : inner ℝ (Θ.dY Θ' i.castSucc - D.τ • (Θ.df Θ' i + pert.φv i))
      (Θ.ddM Θ' i) = 0 := by
    rw [ddM, inner_sub_right, hpast.inner_dMv Θ, hpast.inner_dMv Θ', sub_zero]
  have hZM : inner ℝ (Θ.dzIncr Θ' i) (Θ.ddM Θ' i) = 0 := by
    rw [dzIncr_eq]; exact Θ.inner_I_ddM Θ' i _
  have hid := BackwardStep.energy_identity_of_orthogonal_decomposition
    (Θ.dY Θ' i.castSucc) (Θ.dY Θ' i.succ) (Θ.df Θ' i + pert.φv i) (Θ.dzIncr Θ' i) 0 (Θ.ddM Θ' i)
    D.τ (Θ.eδZ Θ' i) 0 (‖Θ.ddM Θ' i‖ ^ 2) hdec (Θ.norm_dzIncr_sq Θ' i) (by simp) rfl
    hoZ (inner_zero_right _) hoM (inner_zero_right _) hZM (inner_zero_left _)
  -- the cross term
  have hcs : inner ℝ (Θ.dY Θ' i.castSucc) (Θ.df Θ' i + pert.φv i)
      ≤ ‖Θ.dY Θ' i.castSucc‖ * (‖Θ.df Θ' i‖ + ‖pert.φv i‖) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
  have hL1 : 0 < L + 1 := by linarith
  have hy1 : 2 * ‖Θ.dY Θ' i.castSucc‖ * ‖Θ.df Θ' i‖
      ≤ (L + 1) / θ * ‖Θ.dY Θ' i.castSucc‖ ^ 2 + θ / (L + 1) * ‖Θ.df Θ' i‖ ^ 2 :=
    two_mul_le_div_add hL1 hθ
  have hy2 : 2 * ‖Θ.dY Θ' i.castSucc‖ * ‖pert.φv i‖
      ≤ ‖Θ.dY Θ' i.castSucc‖ ^ 2 + ‖pert.φv i‖ ^ 2 := by
    nlinarith [sq_nonneg (‖Θ.dY Θ' i.castSucc‖ - ‖pert.φv i‖)]
  have hv2 : 0 ≤ D.τ ^ 2 * ‖Θ.df Θ' i + pert.φv i‖ ^ 2 := by positivity
  have hcross : 2 * D.τ * inner ℝ (Θ.dY Θ' i.castSucc) (Θ.df Θ' i + pert.φv i)
      ≤ D.τ * (((L + 1) / θ + 1) * ‖Θ.dY Θ' i.castSucc‖ ^ 2
        + θ / (L + 1) * ‖Θ.df Θ' i‖ ^ 2 + ‖pert.φv i‖ ^ 2) := by
    have h1 : 2 * inner ℝ (Θ.dY Θ' i.castSucc) (Θ.df Θ' i + pert.φv i)
        ≤ ((L + 1) / θ + 1) * ‖Θ.dY Θ' i.castSucc‖ ^ 2 + θ / (L + 1) * ‖Θ.df Θ' i‖ ^ 2
          + ‖pert.φv i‖ ^ 2 := by
      nlinarith [hcs, hy1, hy2, norm_nonneg (Θ.dY Θ' i.castSucc)]
    have := mul_le_mul_of_nonneg_left h1 hτ
    linarith
  nlinarith [hid, hcross, hv2]

end HGridTuple

/-! ### The sums entering the closure -/

namespace HGridTuple
open APosteriori

variable {D : HGridDrivers μ N H} (Θ Θ' : HGridTuple D) (pert : HPerturbation D)

/-- The mesh-weighted integrand errors `∑ᵢ τ E‖δZᵢ‖²`. -/
noncomputable def SZU : ℝ := ∑ i : Fin N, D.τ * Θ.eδZ Θ' i

theorem SZU_nonneg : 0 ≤ Θ.SZU Θ' :=
  Finset.sum_nonneg fun i _ => mul_nonneg D.τ_nonneg (Θ.eδZ_nonneg Θ' i)

end HGridTuple

end APosteriori.CoupledFBSDEJ
