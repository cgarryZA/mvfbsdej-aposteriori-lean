/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridReliability

/-!
# Coefficient functions with Hilbert-valued integrands

Let the integrands take values in a real inner product space `H`. The coefficients of the scalar
model without a law argument are functions of the state `(x, y, z) ∈ ℝ × ℝ × H` at each node,
together with a terminal function, and are evaluated along the state of a grid tuple. For
`H = ℝᵈ × L²(ν)` with the `L²` product norm, `‖δz‖² = |δz_B|² + ‖δz_J‖²_ν` and
`⟪δs, δz⟫ = δs_B · δz_B + ⟪δs_J, δz_J⟫_ν`.

The error energies of two grid tuples, their pairings and the monotone combination are integrals
of the pointwise differences.

## Main definitions

* `HCoefficients` — the coefficient functions.
* `HCoefficients.evalB`, `HCoefficients.evalS`, `HCoefficients.evalF`, `HCoefficients.evalG` —
  the coefficient functions evaluated along the state of a tuple.

## Main statements

* `integrable_norm_sq_of_memLp`, `integrable_inner_of_memLp` — squared norms and pointwise inner
  products of square-integrable functions are integrable.
* `HGridTuple.norm_dX_sq`, `HGridTuple.inner_db_dY`, `HGridTuple.Bmono_eq` and their companions —
  the error energies, the pairings and the monotone combination as integrals.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N : ℕ}

/-- Coefficient functions of the scalar model without a law argument, with integrands in `H`: at
each node the drift, the `H`-valued forward integrand and the driver as functions of the state
`(x, y, z)`, and the terminal function. -/
structure HCoefficients (N : ℕ) (H : Type*) where
  /-- The drift. -/
  b : Fin N → ℝ → ℝ → H → ℝ
  /-- The forward integrand. -/
  s : Fin N → ℝ → ℝ → H → H
  /-- The driver. -/
  f : Fin N → ℝ → ℝ → H → ℝ
  /-- The terminal function. -/
  g : ℝ → ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### The error energies and pairings as integrals -/

/-- The squared norm of a square-integrable function is integrable. -/
theorem integrable_norm_sq_of_memLp {E : Type*} [NormedAddCommGroup E] {F : Ω → E}
    (hF : MemLp F 2 μ) : Integrable (fun ω => ‖F ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hF.1).mp hF

/-- The pointwise inner product of two square-integrable `H`-valued functions is integrable. -/
theorem integrable_inner_of_memLp {U V : Ω → H} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    Integrable (fun ω => inner ℝ (U ω) (V ω)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hU.toLp U) (hV.toLp V)).congr ?_
  filter_upwards [hU.coeFn_toLp, hV.coeFn_toLp] with ω h1 h2
  rw [h1, h2]

namespace HGridTuple
open APosteriori

variable {D : HGridDrivers μ N H} (Θ Θ' : HGridTuple D)

/-- `‖δXᵢ‖² = E|Xᵢ − X'ᵢ|²`. -/
theorem norm_dX_sq (i : Fin (N + 1)) :
    ‖Θ.dX Θ' i‖ ^ 2 = ∫ ω, (Θ.X i ω - Θ'.X i ω) ^ 2 ∂μ := by
  unfold dX Xv
  rw [← MemLp.toLp_sub (Θ.memLp_X i) (Θ'.memLp_X i), norm_toLp_sq]
  rfl

theorem norm_dY_sq (i : Fin (N + 1)) :
    ‖Θ.dY Θ' i‖ ^ 2 = ∫ ω, (Θ.Y i ω - Θ'.Y i ω) ^ 2 ∂μ := by
  unfold dY Yv
  rw [← MemLp.toLp_sub (Θ.memLp_Y i) (Θ'.memLp_Y i), norm_toLp_sq]
  rfl

theorem norm_db_sq (i : Fin N) :
    ‖Θ.db Θ' i‖ ^ 2 = ∫ ω, (Θ.b i ω - Θ'.b i ω) ^ 2 ∂μ := by
  unfold db bv
  rw [← MemLp.toLp_sub (Θ.memLp_b i) (Θ'.memLp_b i), norm_toLp_sq]
  rfl

theorem norm_df_sq (i : Fin N) :
    ‖Θ.df Θ' i‖ ^ 2 = ∫ ω, (Θ.f i ω - Θ'.f i ω) ^ 2 ∂μ := by
  unfold df fv
  rw [← MemLp.toLp_sub (Θ.memLp_f i) (Θ'.memLp_f i), norm_toLp_sq]
  rfl

theorem norm_dg_sq : ‖Θ.dg Θ'‖ ^ 2 = ∫ ω, (Θ.g ω - Θ'.g ω) ^ 2 ∂μ := by
  unfold dg gv
  rw [← MemLp.toLp_sub Θ.memLp_g Θ'.memLp_g, norm_toLp_sq]
  rfl

theorem inner_dX_dg :
    inner ℝ (Θ.dX Θ' (Fin.last N)) (Θ.dg Θ')
      = ∫ ω, (Θ.X (Fin.last N) ω - Θ'.X (Fin.last N) ω) * (Θ.g ω - Θ'.g ω) ∂μ := by
  unfold dX dg Xv gv
  rw [← MemLp.toLp_sub (Θ.memLp_X _) (Θ'.memLp_X _), ← MemLp.toLp_sub Θ.memLp_g Θ'.memLp_g,
    inner_toLp_toLp]
  rfl

/-- `⟨δbᵢ, δYᵢ⟩ = E[(bᵢ − b'ᵢ)(Yᵢ − Y'ᵢ)]`. -/
theorem inner_db_dY (i : Fin N) :
    inner ℝ (Θ.db Θ' i) (Θ.dY Θ' i.castSucc)
      = ∫ ω, (Θ.b i ω - Θ'.b i ω) * (Θ.Y i.castSucc ω - Θ'.Y i.castSucc ω) ∂μ := by
  unfold db dY bv Yv
  rw [← MemLp.toLp_sub (Θ.memLp_b i) (Θ'.memLp_b i),
    ← MemLp.toLp_sub (Θ.memLp_Y _) (Θ'.memLp_Y _), inner_toLp_toLp]
  rfl

theorem inner_df_dX (i : Fin N) :
    inner ℝ (Θ.df Θ' i) (Θ.dX Θ' i.castSucc)
      = ∫ ω, (Θ.f i ω - Θ'.f i ω) * (Θ.X i.castSucc ω - Θ'.X i.castSucc ω) ∂μ := by
  unfold df dX fv Xv
  rw [← MemLp.toLp_sub (Θ.memLp_f i) (Θ'.memLp_f i),
    ← MemLp.toLp_sub (Θ.memLp_X _) (Θ'.memLp_X _), inner_toLp_toLp]
  rfl

/-- The monotone combination as an integral. -/
theorem Bmono_eq (i : Fin N) :
    Θ.Bmono Θ' i = ∫ ω, ((Θ.b i ω - Θ'.b i ω) * (Θ.Y i.castSucc ω - Θ'.Y i.castSucc ω)
      + inner ℝ (Θ.s i ω - Θ'.s i ω) (Θ.Z i ω - Θ'.Z i ω)
      - (Θ.f i ω - Θ'.f i ω) * (Θ.X i.castSucc ω - Θ'.X i.castSucc ω)) ∂μ := by
  have h1 : Integrable (fun ω => (Θ.b i ω - Θ'.b i ω)
      * (Θ.Y i.castSucc ω - Θ'.Y i.castSucc ω)) μ :=
    ((Θ.memLp_b i).sub (Θ'.memLp_b i)).integrable_mul ((Θ.memLp_Y _).sub (Θ'.memLp_Y _))
  have h2 : Integrable (fun ω => inner ℝ (Θ.s i ω - Θ'.s i ω) (Θ.Z i ω - Θ'.Z i ω)) μ :=
    integrable_inner_of_memLp ((Θ.memLp_s i).sub (Θ'.memLp_s i))
      ((Θ.memLp_Z i).sub (Θ'.memLp_Z i))
  have h3 : Integrable (fun ω => (Θ.f i ω - Θ'.f i ω)
      * (Θ.X i.castSucc ω - Θ'.X i.castSucc ω)) μ :=
    ((Θ.memLp_f i).sub (Θ'.memLp_f i)).integrable_mul ((Θ.memLp_X _).sub (Θ'.memLp_X _))
  have h12 : Integrable (fun ω => (Θ.b i ω - Θ'.b i ω) * (Θ.Y i.castSucc ω - Θ'.Y i.castSucc ω)
      + inner ℝ (Θ.s i ω - Θ'.s i ω) (Θ.Z i ω - Θ'.Z i ω)) μ := h1.add h2
  rw [integral_sub h12 h3, integral_add h1 h2]
  unfold Bmono pairZ
  rw [Θ.inner_db_dY Θ' i, Θ.inner_df_dX Θ' i]

end HGridTuple

/-! ### Tuples built from coefficient functions -/

section Eval

variable {D : HGridDrivers μ N H} (c : HCoefficients N H) (Θ : HGridTuple D)

/-- The drift evaluated along the state of `Θ`. -/
noncomputable def HCoefficients.evalB (i : Fin N) : Ω → ℝ :=
  fun ω => c.b i (Θ.X i.castSucc ω) (Θ.Y i.castSucc ω) (Θ.Z i ω)

/-- The forward integrand evaluated along the state of `Θ`. -/
noncomputable def HCoefficients.evalS (i : Fin N) : Ω → H :=
  fun ω => c.s i (Θ.X i.castSucc ω) (Θ.Y i.castSucc ω) (Θ.Z i ω)

/-- The driver evaluated along the state of `Θ`. -/
noncomputable def HCoefficients.evalF (i : Fin N) : Ω → ℝ :=
  fun ω => c.f i (Θ.X i.castSucc ω) (Θ.Y i.castSucc ω) (Θ.Z i ω)

/-- The terminal function evaluated along the terminal state of `Θ`. -/
noncomputable def HCoefficients.evalG : Ω → ℝ :=
  fun ω => c.g (Θ.X (Fin.last N) ω)

end Eval

end APosteriori.CoupledFBSDEJ
