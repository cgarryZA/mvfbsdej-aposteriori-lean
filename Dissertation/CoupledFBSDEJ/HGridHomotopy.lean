/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.CoupledFBSDEJ.GridStabilityB
import Mathlib
import Dissertation.CoupledFBSDEJ.HGridCoefficients
import Dissertation.CoupledFBSDEJ.HGridSources

/-!
# The linear generator and the scheme with a source, with Hilbert-valued integrands

Let the integrands take values in a real inner product space `H`, with an `L²` increment step
`Iᵢ` at each node. The continuation method embeds the scheme of the coefficients `c` in the
family `(1 − λ) c_lin + λ c`, `λ ∈ [0, 1]`, starting from the linear monotone generator
`c_lin = (−β₁ y, −β₁ z, β₂ x, x)`.

A tuple solves the scheme of `c` with a source `s` when the Euler relations hold with the
coefficient functions evaluated along its own state and the source in the perturbation slots;
the forward increment is `Iᵢ (Sᵢ + γᵢ)` for the square-integrable `ℱᵢ`-measurable integrand `Sᵢ`
a.e. equal to the evaluated forward integrand.

## Main definitions

* `HCoefficients.lin` — the linear monotone generator.
* `HCoefficients.Solves` — the scheme with a source.

## Main statements

* `eq_toLpMeas_of_ae_eq` — an element of `L²(m)` is the class of any square-integrable
  `m`-strongly measurable function a.e. equal to it.
-/

namespace Dissertation.CoupledFBSDEJ

open MeasureTheory ProbabilityTheory Dissertation.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-- An element of `L²(m)` a.e. equal to a square-integrable `m`-strongly measurable function is
the class of that function. -/
theorem eq_toLpMeas_of_ae_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : MeasurableSpace Ω} (S : @lpMeas Ω E ℝ _ _ _ m mΩ 2 μ) {U : Ω → E} (hU : MemLp U 2 μ)
    (hUm : StronglyMeasurable[m] U) (h : ((S : Lp E 2 μ) : Ω → E) =ᵐ[μ] U) :
    S = toLpMeas m hU hUm :=
  Subtype.ext (Lp.ext (h.trans hU.coeFn_toLp.symm))

attribute [ext] HCoefficients

namespace HCoefficients

/-- The linear monotone generator `(−β₁ y, −β₁ z, β₂ x, x)` of the continuation. -/
noncomputable def lin (N : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (β₁ β₂ : ℝ) : HCoefficients N H where
  b _ _ y _ := -β₁ * y
  s _ _ _ z := -β₁ • z
  f _ x _ _ := β₂ * x
  g x := x

end HCoefficients

/-! ### The scheme with a source -/

namespace HCoefficients

variable {D : HGridDrivers μ N H} (c : HCoefficients N H)

/-- `Θ` solves the scheme of the coefficients `c` with source `s`: the Euler relations with the
coefficient functions evaluated along the state of `Θ` and the source in the perturbation slots.
The forward increment is `Iᵢ (Sᵢ + γᵢ)`, where `Sᵢ` is the square-integrable `ℱᵢ`-measurable
integrand a.e. equal to the evaluated forward integrand. -/
structure Solves (s : HPerturbation D) (Θ : HGridTuple D) : Prop where
  forward : ∀ i, ∃ S : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ,
    ((S : Lp H 2 μ) : Ω → H) =ᵐ[μ] c.evalS Θ i ∧
      Θ.X i.succ =ᵐ[μ] fun ω => Θ.X i.castSucc ω + D.τ * (c.evalB Θ i ω + s.χ i ω)
        + (D.step i).incrFun (S + s.γv i) ω
  backward : ∀ i, Θ.Y i.succ =ᵐ[μ] fun ω => Θ.Y i.castSucc ω - D.τ * (c.evalF Θ i ω - s.φ i ω)
    + (D.step i).incrFun (Θ.Zv i) ω + (Θ.M i.succ ω - Θ.M i.castSucc ω)
  terminal : Θ.Y (Fin.last N) =ᵐ[μ] fun ω => c.evalG Θ ω + s.ζ ω

end HCoefficients

end Dissertation.CoupledFBSDEJ
