/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridTuple
import APosteriori.OneStep.L2IncrementDensity
import APosteriori.OneStep.StepInputs
import APosteriori.OneStep.CondExpBridge

/-!
# Cell σ-algebras and cell templates for drivers with Hilbert-valued integrands

Let `D` be drivers with `H`-valued integrands. A cell σ-algebra of `D` assigns to every node `i`
a σ-algebra `𝒢ᵢ ≤ ℱᵢ₊₁` independent of `ℱᵢ`, together with a family `jᵢ h`, `h ∈ H`, of
square-integrable `𝒢ᵢ`-measurable variables, the increments over the cell of the deterministic
integrands: the step sends the integrand `1_s · h` to `1_s · jᵢ h` for every `s ∈ ℱᵢ`. For a
Lévy driver, `jᵢ h` is the cell map `∑ₖ zₖ ΔWᵢᵏ + ∫ u dÑᵢ` of `h = (z, u)`.

A cell template at the node `i` is a square-integrable `𝒢ᵢ`-measurable variable `Ψ` that is
centred and uncorrelated with every `jᵢ h`. Since `𝒢ᵢ` is independent of `ℱᵢ`, a cell template
is conditionally uncorrelated with every `jᵢ h` given `ℱᵢ`. For a square-integrable
`ℱᵢ`-measurable coefficient `c`, the product `c Ψ` is then orthogonal to every increment `Iᵢ U`
of a square-integrable `ℱᵢ`-measurable integrand `U`: on `U = 1_s · h` the inner product is
`𝔼[1_s c · jᵢ h Ψ] = 𝔼[1_s c · 𝔼[jᵢ h Ψ | ℱᵢ]] = 0`, and these integrands are dense.

## Main definitions

* `HCellSigma` — a cell σ-algebra of drivers with `H`-valued integrands, with the increments
  `jᵢ h` of the deterministic integrands.
* `HCellTemplate` — a template at a node measurable for a cell σ-algebra.

## Main statements

* `HCellTemplate.indep_past` — a cell template is independent of the past.
* `HCellTemplate.condExp_j_mul_val` — a cell template is conditionally uncorrelated with every
  `jᵢ h`.
* `HCellTemplate.memLp_coeff_mul` — a square-integrable `ℱᵢ`-measurable coefficient times a cell
  template is square-integrable.
* `HCellTemplate.inner_I_coeff_mul_val` — a coefficient times a cell template is orthogonal to
  every increment `Iᵢ U`.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-- A cell σ-algebra of drivers with `H`-valued integrands: at every node `i` a σ-algebra
`𝒢ᵢ ≤ ℱᵢ₊₁` independent of `ℱᵢ`, and a family `jᵢ h`, `h ∈ H`, of square-integrable
`𝒢ᵢ`-measurable variables such that the step sends `1_s · h` to `1_s · jᵢ h` for `s ∈ ℱᵢ`. -/
structure HCellSigma (D : HGridDrivers μ N H) where
  /-- The σ-algebra of the cell following each node. -/
  𝒢 : Fin N → MeasurableSpace Ω
  le_succ : ∀ i, 𝒢 i ≤ D.ℱ i.succ
  indep : ∀ i, Indep (𝒢 i) (D.ℱ i.castSucc) μ
  /-- The increment over the cell of a deterministic integrand. -/
  j : Fin N → H → Ω → ℝ
  stronglyMeasurable_j : ∀ i h, StronglyMeasurable[𝒢 i] (j i h)
  memLp_j : ∀ i h, MemLp (j i h) 2 μ
  /-- The step sends `1_s · h` to `1_s · jᵢ h` for `s ∈ ℱᵢ`. -/
  I_indicator : ∀ i (s : Set Ω) (hs : MeasurableSet[D.ℱ i.castSucc] s) (hμs : μ s ≠ ⊤) (h : H),
    ((D.step i).I ⟨indicatorConstLp 2 (D.le_ambient _ s hs) hμs h,
      mem_lpMeas_indicatorConstLp (D.le_ambient _) hs hμs⟩ : Ω → ℝ) =ᵐ[μ] s.indicator (j i h)

namespace HCellSigma
open APosteriori

variable {D : HGridDrivers μ N H} (𝒞 : HCellSigma D)

theorem le_ambient (i : Fin N) : 𝒞.𝒢 i ≤ mΩ := (𝒞.le_succ i).trans (D.le_ambient _)

end HCellSigma

variable {D : HGridDrivers μ N H} (𝒞 : HCellSigma D)

/-- A template at the node `i` measurable for a cell σ-algebra: a square-integrable
`𝒢ᵢ`-measurable random variable, centred and uncorrelated with every `jᵢ h`. -/
structure HCellTemplate (i : Fin N) where
  /-- The template as a random variable. -/
  val : Ω → ℝ
  measurable : Measurable[𝒞.𝒢 i] val
  memLp : MemLp val 2 μ
  mean : ∫ ω, val ω ∂μ = 0
  orth : ∀ h : H, ∫ ω, 𝒞.j i h ω * val ω ∂μ = 0

namespace HCellTemplate
open APosteriori

variable {𝒞} {i : Fin N} (Ψ : HCellTemplate 𝒞 i)

/-- A cell template is independent of the past. -/
theorem indep_past : Indep (MeasurableSpace.comap Ψ.val inferInstance) (D.ℱ i.castSucc) μ :=
  indep_of_indep_of_le_left (𝒞.indep i) Ψ.measurable.comap_le

/-- A square-integrable `ℱᵢ`-measurable coefficient times a cell template is square-integrable. -/
theorem memLp_coeff_mul {c : Ω → ℝ} (hc : MemLp c 2 μ)
    (hcm : StronglyMeasurable[D.ℱ i.castSucc] c) : MemLp (fun ω => c ω * Ψ.val ω) 2 μ :=
  memLp_two_mul_of_indep hc hcm Ψ.memLp Ψ.indep_past

variable [IsProbabilityMeasure μ]

/-- A cell template is conditionally uncorrelated with every `jᵢ h`. -/
theorem condExp_j_mul_val (h : H) :
    μ[fun ω => 𝒞.j i h ω * Ψ.val ω | D.ℱ i.castSucc] =ᵐ[μ] fun _ => (0 : ℝ) := by
  have hm : StronglyMeasurable[𝒞.𝒢 i] fun ω => 𝒞.j i h ω * Ψ.val ω :=
    (𝒞.stronglyMeasurable_j i h).mul Ψ.measurable.stronglyMeasurable
  have h' := condExp_indep_eq (𝒞.le_ambient i) (D.le_ambient _) hm (𝒞.indep i)
  filter_upwards [h'] with ω hω
  rw [hω]; exact Ψ.orth h

/-- A square-integrable `ℱᵢ`-measurable coefficient times a cell template is orthogonal to every
increment `Iᵢ U` of a square-integrable `ℱᵢ`-measurable integrand. -/
theorem inner_I_coeff_mul_val {c : Ω → ℝ} (hc : MemLp c 2 μ)
    (hcm : StronglyMeasurable[D.ℱ i.castSucc] c) (U : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ) :
    inner ℝ ((D.step i).I U) ((Ψ.memLp_coeff_mul hc hcm).toLp _) = 0 := by
  set x := (Ψ.memLp_coeff_mul hc hcm).toLp (fun ω => c ω * Ψ.val ω)
  have key := apply_eq_zero_of_indicatorConstLp (D.le_ambient i.castSucc)
    ((innerSL ℝ x).comp (D.step i).I) ?_ U
  · simpa [real_inner_comm] using key
  intro s hs hμs h
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [real_inner_comm, L2.inner_def]
  have hx : (x : Ω → ℝ) =ᵐ[μ] fun ω => c ω * Ψ.val ω := MemLp.coeFn_toLp _
  have hjΨ : Integrable (fun ω => 𝒞.j i h ω * Ψ.val ω) μ :=
    (𝒞.memLp_j i h).integrable_mul Ψ.memLp
  have hA : StronglyMeasurable[D.ℱ i.castSucc] (s.indicator c) := hcm.indicator hs
  have hAint : Integrable (s.indicator c * fun ω => 𝒞.j i h ω * Ψ.val ω) μ :=
    integrable_mul_of_indep ((hc.integrable one_le_two).indicator (D.le_ambient _ s hs)) hA hjΨ
      (indep_of_indep_of_le_left (𝒞.indep i)
        ((𝒞.stronglyMeasurable_j i h).mul Ψ.measurable.stronglyMeasurable).measurable.comap_le)
  have e : ∫ ω, inner ℝ (((D.step i).I ⟨indicatorConstLp 2 (D.le_ambient _ s hs) hμs h,
        mem_lpMeas_indicatorConstLp (D.le_ambient _) hs hμs⟩ : Lp ℝ 2 μ) ω) (x ω) ∂μ
      = ∫ ω, s.indicator c ω * (𝒞.j i h ω * Ψ.val ω) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [𝒞.I_indicator i s hs hμs h, hx] with ω h1 h2
    rw [h1, h2]
    by_cases hω : ω ∈ s
    · simp only [Set.indicator_of_mem hω, RCLike.inner_apply, conj_trivial]; ring
    · simp [hω]
  rw [e]
  exact integral_mul_eq_zero_of_condExp_eq_zero (D.le_ambient _) hA hAint hjΨ
    (Ψ.condExp_j_mul_val h)

end HCellTemplate

end APosteriori.CoupledFBSDEJ
