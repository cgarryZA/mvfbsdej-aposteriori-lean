/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HCellTemplate
import APosteriori.CoupledFBSDEJ.HGridHalves

/-!
# Pairings with a coefficient times a cell template

Let `D` be drivers with `H`-valued integrands and a cell σ-algebra, and `Ψ` a cell template at
the node `i`: square-integrable, measurable for the cell σ-algebra `𝒢ᵢ`, centred and uncorrelated
with the first chaos `jᵢ h` of the cell. For a bounded `ℱᵢ`-measurable coefficient `c` the
product `c Ψ` is square-integrable and orthogonal to every increment `Iᵢ U`.

## Main statements

* `HCellTemplate.memLp_coeff_mul_of_abs_le` — `c Ψ` is square-integrable.
* `HCellTemplate.integral_incrFun_mul_coeff_mul_val` — `c Ψ` is orthogonal to the increments
  `Iᵢ U`.
-/

open MeasureTheory ProbabilityTheory Filter APosteriori.OneStep

/-! ### A coefficient times a cell template -/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

section Template

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ} {𝒟 : HGridDrivers μ N H}
  {𝒞 : HCellSigma 𝒟} {i : Fin N} {c : Ω → ℝ} {K : ℝ}

omit [IsProbabilityMeasure μ] in
/-- A bounded coefficient times a square-integrable variable is square-integrable. -/
private theorem memLp_mul_of_abs_le (hc : AEStronglyMeasurable c μ) (hcb : ∀ ω, |c ω| ≤ K)
    {V : Ω → ℝ} (hV : MemLp V 2 μ) : MemLp (fun ω => c ω * V ω) 2 μ :=
  hV.of_le_mul (hc.mul hV.1) (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hcb ω) (abs_nonneg _))

namespace HCellTemplate
open APosteriori

variable (Ψ : HCellTemplate 𝒞 i) (hcm : StronglyMeasurable[𝒟.ℱ i.castSucc] c)
  (hcb : ∀ ω, |c ω| ≤ K)

include hcm hcb

omit [IsProbabilityMeasure μ] in
/-- A bounded `ℱᵢ`-measurable coefficient times a cell template is square-integrable. -/
theorem memLp_coeff_mul_of_abs_le : MemLp (fun ω => c ω * Ψ.val ω) 2 μ :=
  memLp_mul_of_abs_le (hcm.mono (𝒟.le_ambient _)).aestronglyMeasurable hcb Ψ.memLp

/-- **A coefficient times a cell template is orthogonal to the increments**: `E[Iᵢ U · c Ψ] = 0`
for every square-integrable `ℱᵢ`-measurable integrand `U` and a bounded `ℱᵢ`-measurable
coefficient `c`. -/
theorem integral_incrFun_mul_coeff_mul_val (U : lpMeas H ℝ (𝒟.ℱ i.castSucc) 2 μ) :
    ∫ ω, (𝒟.step i).incrFun U ω * (c ω * Ψ.val ω) ∂μ = 0 := by
  have hc2 : MemLp c 2 μ := MemLp.of_bound (hcm.mono (𝒟.le_ambient _)).aestronglyMeasurable K
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hcb ω)
  have h := Ψ.inner_I_coeff_mul_val hc2 hcm U
  rw [L2.inner_def] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [(𝒟.step i).coeFn_I_ae_eq_incrFun U, (Ψ.memLp_coeff_mul hc2 hcm).coeFn_toLp]
    with ω h1 h2
  rw [← h1, h2]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

end HCellTemplate

end Template

end APosteriori.CoupledFBSDEJ
