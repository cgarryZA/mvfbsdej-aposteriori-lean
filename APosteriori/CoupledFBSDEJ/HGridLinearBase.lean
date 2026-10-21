/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridHomotopy
import APosteriori.OneStep.L2IncrementKW

/-!
# The linear base case of the continuation, with Hilbert-valued integrands

Let the integrands take values in a real Hilbert space `H`, with an `L²` increment step `Iᵢ` at
each node. The scheme of the linear monotone generator `(−β₁ y, −β₁ z, β₂ x, x)` with an
arbitrary square-integrable adapted source `(χ, γ, φ, ζ)` and datum `ξ₀` is solved explicitly.
The affine ansatz `Yᵢ = Pᵢ Xᵢ + pᵢ` reduces the backward relation to the scalar Riccati recursion
`P_N = 1`, `Pᵢ = (1 + τ β₁ Pᵢ₊₁)⁻¹ (Pᵢ₊₁ + τ β₂)`, whose iterates are nonnegative, and to the
backward offset recursion `p_N = ζ`,
`pᵢ = (1 + τ β₁ Pᵢ₊₁)⁻¹ (τ Pᵢ₊₁ χᵢ − τ φᵢ + E[pᵢ₊₁ | ℱᵢ])`, which involves the source only. The
martingale part of `pᵢ₊₁` is its Kunita–Watanabe decomposition at the node,
`pᵢ₊₁ = E[pᵢ₊₁ | ℱᵢ] + Iᵢ Z̃ᵢ + Rᵢ` with the coefficient `Z̃ᵢ = τ⁻¹ Iᵢ† pᵢ₊₁` and the remainder
`Rᵢ` orthogonal to `L²(ℱᵢ)` and to every increment `Iᵢ U`: the integrands are
`Zᵢ = (1 + β₁ Pᵢ₊₁)⁻¹ (Pᵢ₊₁ γᵢ + Z̃ᵢ)` and the orthogonal martingale increment is the remainder.
The forward component is then the explicit Euler recursion from `ξ₀`, and the backward relation
holds almost everywhere by the three recursions and the linearity of `Iᵢ`.

## Main definitions

* `HLinearBase.P`, `HLinearBase.p` — the Riccati and offset recursions.
* `HLinearBase.Zp`, `HLinearBase.Rp` — the Kunita–Watanabe coefficient and remainder of the
  offset.
* `HLinearBase.Z`, `HLinearBase.X`, `HLinearBase.Y`, `HLinearBase.M` — the components.
* `HLinearBase.tuple` — the solution tuple.

## Main statements

* `HLinearBase.P_nonneg` — the Riccati iterates are nonnegative.
* `HLinearBase.M_mart`, `HLinearBase.M_orth` — the martingale part is a martingale orthogonal to
  every increment.
* `HLinearBase.solves_tuple` — the tuple solves the scheme of the linear generator with the
  given source.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

namespace HLinearBase
open APosteriori

/-! ### The Riccati and offset recursions -/

section Riccati

variable (D : HGridDrivers μ N H) (β₁ β₂ : ℝ)

/-- The scalar Riccati recursion `P_N = 1`, `P_i = (1 + τ β₁ P_{i+1})⁻¹ (P_{i+1} + τ β₂)`. -/
noncomputable def P : Fin (N + 1) → ℝ :=
  Fin.reverseInduction 1 fun _ Pn => (1 + D.τ * β₁ * Pn)⁻¹ * (Pn + D.τ * β₂)

theorem P_last : P D β₁ β₂ (Fin.last N) = 1 := Fin.reverseInduction_last

theorem P_castSucc (i : Fin N) :
    P D β₁ β₂ i.castSucc = (1 + D.τ * β₁ * P D β₁ β₂ i.succ)⁻¹ * (P D β₁ β₂ i.succ + D.τ * β₂) :=
  Fin.reverseInduction_castSucc i

variable {β₁ β₂}

/-- The Riccati iterates are nonnegative for `β₁, β₂ ≥ 0`. -/
theorem P_nonneg (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) : ∀ i, 0 ≤ P D β₁ β₂ i := by
  intro i
  induction i using Fin.reverseInduction with
  | last => rw [P_last]; exact zero_le_one
  | cast i ih =>
    rw [P_castSucc]
    have := D.τ_nonneg
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) (by positivity)

theorem one_add_tau_P_pos (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin (N + 1)) :
    0 < 1 + D.τ * β₁ * P D β₁ β₂ i := by
  have := D.τ_nonneg; have := P_nonneg D hβ₁ hβ₂ i; positivity

theorem one_add_P_pos (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin (N + 1)) :
    0 < 1 + β₁ * P D β₁ β₂ i := by
  have := P_nonneg D hβ₁ hβ₂ i; positivity

/-- The Riccati relation `P_i (1 + τ β₁ P_{i+1}) = P_{i+1} + τ β₂`. -/
theorem P_mul (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin N) :
    P D β₁ β₂ i.castSucc * (1 + D.τ * β₁ * P D β₁ β₂ i.succ) = P D β₁ β₂ i.succ + D.τ * β₂ := by
  rw [P_castSucc]
  have := (one_add_tau_P_pos D hβ₁ hβ₂ i.succ).ne'
  field_simp

variable (β₁ β₂) (s : HPerturbation D)

/-- The backward offset recursion `p_N = ζ`,
`p_i = (1 + τ β₁ P_{i+1})⁻¹ (τ P_{i+1} χ_i − τ φ_i + E[p_{i+1} | ℱ_i])`. -/
noncomputable def p : Fin (N + 1) → Ω → ℝ :=
  Fin.reverseInduction s.ζ fun i pn => fun ω =>
    (1 + D.τ * β₁ * P D β₁ β₂ i.succ)⁻¹
      * (D.τ * P D β₁ β₂ i.succ * s.χ i ω - D.τ * s.φ i ω + (μ[pn | D.ℱ i.castSucc]) ω)

theorem p_last : p D β₁ β₂ s (Fin.last N) = s.ζ := Fin.reverseInduction_last

theorem p_castSucc (i : Fin N) :
    p D β₁ β₂ s i.castSucc = fun ω => (1 + D.τ * β₁ * P D β₁ β₂ i.succ)⁻¹
      * (D.τ * P D β₁ β₂ i.succ * s.χ i ω - D.τ * s.φ i ω
        + (μ[p D β₁ β₂ s i.succ | D.ℱ i.castSucc]) ω) :=
  Fin.reverseInduction_castSucc i

theorem memLp_p : ∀ i, MemLp (p D β₁ β₂ s i) 2 μ := by
  intro i
  induction i using Fin.reverseInduction with
  | last => rw [p_last]; exact s.memLp_ζ
  | cast i ih =>
    rw [p_castSucc]
    exact ((((s.memLp_χ i).const_mul _).sub ((s.memLp_φ i).const_mul _)).add
      (ih.condExp one_le_two)).const_mul _

theorem adapted_p : ∀ i, StronglyMeasurable[D.ℱ i] (p D β₁ β₂ s i) := by
  intro i
  induction i using Fin.reverseInduction with
  | last => rw [p_last]; exact s.adapted_ζ
  | cast i ih =>
    rw [p_castSucc]
    exact ((((s.adapted_χ i).const_mul _).sub ((s.adapted_φ i).const_mul _)).add
      stronglyMeasurable_condExp).const_mul _

variable {β₁ β₂}

/-- The offset relation `p_i (1 + τ β₁ P_{i+1}) = τ P_{i+1} χ_i − τ φ_i + E[p_{i+1} | ℱ_i]`. -/
theorem p_mul (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin N) (ω : Ω) :
    p D β₁ β₂ s i.castSucc ω * (1 + D.τ * β₁ * P D β₁ β₂ i.succ)
      = D.τ * P D β₁ β₂ i.succ * s.χ i ω - D.τ * s.φ i ω
        + (μ[p D β₁ β₂ s i.succ | D.ℱ i.castSucc]) ω := by
  rw [p_castSucc]
  have := (one_add_tau_P_pos D hβ₁ hβ₂ i.succ).ne'
  field_simp

end Riccati

/-! ### The integrands, the state and the martingale part -/

section Components

variable [CompleteSpace H] (D : HGridDrivers μ N H) (β₁ β₂ : ℝ) (s : HPerturbation D)

/-- The Kunita–Watanabe coefficient `τ⁻¹ Iᵢ† p_{i+1}` of the offset at the node `i`. -/
noncomputable def Zp (i : Fin N) : Ω → H :=
  (D.step i).kwCoeffFun (D.le_ambient _) ((memLp_p D β₁ β₂ s i.succ).toLp _)

/-- The Kunita–Watanabe remainder of the offset at the node `i`. -/
noncomputable def Rp (i : Fin N) : Ω → ℝ :=
  (D.step i).kwRemFun (D.le_ambient _) (memLp_p D β₁ β₂ s i.succ)

/-- The backward integrands `Z_i = (1 + β₁ P_{i+1})⁻¹ (P_{i+1} γ_i + Z̃_i)`. -/
noncomputable def Z (i : Fin N) : Ω → H := fun ω =>
  (1 + β₁ * P D β₁ β₂ i.succ)⁻¹ • (P D β₁ β₂ i.succ • s.γ i ω + Zp D β₁ β₂ s i ω)

theorem memLp_Zp (i : Fin N) : MemLp (Zp D β₁ β₂ s i) 2 μ :=
  (D.step i).memLp_kwCoeffFun _ _

theorem adapted_Zp (i : Fin N) : StronglyMeasurable[D.ℱ i.castSucc] (Zp D β₁ β₂ s i) :=
  (D.step i).stronglyMeasurable_kwCoeffFun _ _

/-- The coefficient function is a representative of the Kunita–Watanabe coefficient. -/
theorem toLpMeas_Zp (i : Fin N) :
    toLpMeas _ (memLp_Zp D β₁ β₂ s i) (adapted_Zp D β₁ β₂ s i)
      = (D.step i).kwCoeff (D.le_ambient _) ((memLp_p D β₁ β₂ s i.succ).toLp _) :=
  (D.step i).toLpMeas_kwCoeffFun _ _

theorem memLp_Rp (i : Fin N) : MemLp (Rp D β₁ β₂ s i) 2 μ :=
  (D.step i).memLp_kwRemFun _ _

theorem adapted_Rp (i : Fin N) : StronglyMeasurable[D.ℱ i.succ] (Rp D β₁ β₂ s i) :=
  (D.step i).stronglyMeasurable_kwRemFun _ _ (D.mono (Fin.castSucc_le_succ i))
    (adapted_p D β₁ β₂ s i.succ)

theorem memLp_Z (i : Fin N) : MemLp (Z D β₁ β₂ s i) 2 μ :=
  (((s.memLp_γ i).const_smul _).add (memLp_Zp D β₁ β₂ s i)).const_smul _

theorem adapted_Z (i : Fin N) : StronglyMeasurable[D.ℱ i.castSucc] (Z D β₁ β₂ s i) :=
  (((s.adapted_γ i).const_smul _).add (adapted_Zp D β₁ β₂ s i)).const_smul _

/-- The forward integrand `−β₁ Z_i` of the linear generator along the solution, as a
square-integrable `ℱᵢ`-measurable integrand. -/
noncomputable def Sv (i : Fin N) : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ :=
  toLpMeas _ ((memLp_Z D β₁ β₂ s i).const_smul (-β₁)) ((adapted_Z D β₁ β₂ s i).const_smul (-β₁))

variable (ξ₀ : Ω → ℝ)

/-- The forward recursion `X₀ = ξ₀`,
`X_{i+1} = X_i + τ (−β₁ (P_i X_i + p_i) + χ_i) + I_i (−β₁ Z_i + γ_i)`. -/
noncomputable def X : Fin (N + 1) → Ω → ℝ :=
  Fin.induction ξ₀ fun i Xi => fun ω =>
    Xi ω + D.τ * (-β₁ * (P D β₁ β₂ i.castSucc * Xi ω + p D β₁ β₂ s i.castSucc ω) + s.χ i ω)
      + (D.step i).incrFun (Sv D β₁ β₂ s i + s.γv i) ω

theorem X_succ (i : Fin N) :
    X D β₁ β₂ s ξ₀ i.succ = fun ω => X D β₁ β₂ s ξ₀ i.castSucc ω
      + D.τ * (-β₁ * (P D β₁ β₂ i.castSucc * X D β₁ β₂ s ξ₀ i.castSucc ω
        + p D β₁ β₂ s i.castSucc ω) + s.χ i ω)
      + (D.step i).incrFun (Sv D β₁ β₂ s i + s.γv i) ω := rfl

/-- The backward component `Y_i = P_i X_i + p_i`. -/
noncomputable def Y (i : Fin (N + 1)) : Ω → ℝ := fun ω =>
  P D β₁ β₂ i * X D β₁ β₂ s ξ₀ i ω + p D β₁ β₂ s i ω

/-- The orthogonal martingale `M_i = ∑_{j<i} R_j`. -/
noncomputable def M : Fin (N + 1) → Ω → ℝ := cum (Rp D β₁ β₂ s)

variable {ξ₀} (hξ : MemLp ξ₀ 2 μ) (hξm : StronglyMeasurable[D.ℱ 0] ξ₀)

include hξ in
theorem memLp_X : ∀ i, MemLp (X D β₁ β₂ s ξ₀ i) 2 μ := by
  intro i
  induction i using Fin.induction with
  | zero => exact hξ
  | succ i ih =>
    rw [X_succ]
    have h1 : MemLp (fun ω => -β₁ * (P D β₁ β₂ i.castSucc * X D β₁ β₂ s ξ₀ i.castSucc ω
        + p D β₁ β₂ s i.castSucc ω) + s.χ i ω) 2 μ :=
      (((ih.const_mul _).add (memLp_p D β₁ β₂ s _)).const_mul _).add (s.memLp_χ i)
    exact (ih.add (h1.const_mul _)).add ((D.step i).memLp_incrFun _)

include hξm in
theorem adapted_X : ∀ i, StronglyMeasurable[D.ℱ i] (X D β₁ β₂ s ξ₀ i) := by
  intro i
  induction i using Fin.induction with
  | zero => exact hξm
  | succ i ih =>
    rw [X_succ]
    have hle := D.mono (Fin.castSucc_le_succ i)
    have h1 : StronglyMeasurable[D.ℱ i.succ] (fun ω => -β₁ * (P D β₁ β₂ i.castSucc
        * X D β₁ β₂ s ξ₀ i.castSucc ω + p D β₁ β₂ s i.castSucc ω) + s.χ i ω) :=
      ((((ih.mono hle).const_mul _).add ((adapted_p D β₁ β₂ s _).mono hle)).const_mul _).add
        ((s.adapted_χ i).mono hle)
    exact ((ih.mono hle).add (h1.const_mul _)).add ((D.step i).stronglyMeasurable_incrFun _)

include hξ in
theorem memLp_Y (i : Fin (N + 1)) : MemLp (Y D β₁ β₂ s ξ₀ i) 2 μ :=
  ((memLp_X D β₁ β₂ s hξ i).const_mul _).add (memLp_p D β₁ β₂ s i)

include hξm in
theorem adapted_Y (i : Fin (N + 1)) : StronglyMeasurable[D.ℱ i] (Y D β₁ β₂ s ξ₀ i) :=
  ((adapted_X D β₁ β₂ s hξm i).const_mul _).add (adapted_p D β₁ β₂ s i)

theorem memLp_M (i : Fin (N + 1)) : MemLp (M D β₁ β₂ s i) 2 μ :=
  memLp_cum (memLp_Rp D β₁ β₂ s) i

theorem adapted_M (i : Fin (N + 1)) : StronglyMeasurable[D.ℱ i] (M D β₁ β₂ s i) :=
  D.stronglyMeasurable_cum (adapted_Rp D β₁ β₂ s) i

theorem M_succ_sub (i : Fin N) :
    (fun ω => M D β₁ β₂ s i.succ ω - M D β₁ β₂ s i.castSucc ω) = Rp D β₁ β₂ s i := by
  funext ω
  simp only [M, cum_succ, Pi.add_apply]
  ring

theorem M_zero : M D β₁ β₂ s 0 =ᵐ[μ] 0 := by
  refine Filter.Eventually.of_forall fun ω => ?_
  simp [M, cum_zero]

/-- The martingale property of the orthogonal martingale: `E[M_{i+1} − M_i | ℱ_i] = 0`. -/
theorem M_mart [IsFiniteMeasure μ] (i : Fin N) :
    μ[fun ω => M D β₁ β₂ s i.succ ω - M D β₁ β₂ s i.castSucc ω | D.ℱ i.castSucc] =ᵐ[μ] 0 := by
  rw [M_succ_sub]
  exact (D.step i).condExp_kwRemFun (D.le_ambient _) (memLp_p D β₁ β₂ s i.succ)

/-- The martingale increments are orthogonal to every increment of the step:
`⟪I_i U, M_{i+1} − M_i⟫ = 0`. -/
theorem M_orth [IsFiniteMeasure μ] (i : Fin N) (U : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ) :
    inner ℝ ((D.step i).I U)
      ((memLp_M D β₁ β₂ s i.succ).toLp _ - (memLp_M D β₁ β₂ s i.castSucc).toLp _) = 0 := by
  have hsub : (memLp_M D β₁ β₂ s i.succ).toLp _ - (memLp_M D β₁ β₂ s i.castSucc).toLp _
      = (D.step i).kwRem (D.le_ambient _) ((memLp_p D β₁ β₂ s i.succ).toLp _) := by
    rw [← MemLp.toLp_sub, ← (D.step i).toLp_kwRemFun]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun ω =>
      congrFun (M_succ_sub D β₁ β₂ s i) ω)
  rw [hsub]
  exact (D.step i).inner_I_kwRem _ U _

variable [IsFiniteMeasure μ]

include hξ hξm in
/-- The tuple of the linear base case, driven by the source `s` from the datum `ξ₀`. -/
noncomputable def tuple : HGridTuple D where
  X := X D β₁ β₂ s ξ₀
  Y := Y D β₁ β₂ s ξ₀
  Z := Z D β₁ β₂ s
  M := M D β₁ β₂ s
  b i := fun ω => -β₁ * Y D β₁ β₂ s ξ₀ i.castSucc ω
  s i := fun ω => -β₁ • Z D β₁ β₂ s i ω
  f i := fun ω => β₂ * X D β₁ β₂ s ξ₀ i.castSucc ω
  g := X D β₁ β₂ s ξ₀ (Fin.last N)
  memLp_X := memLp_X D β₁ β₂ s hξ
  adapted_X := adapted_X D β₁ β₂ s hξm
  memLp_Y := memLp_Y D β₁ β₂ s hξ
  adapted_Y := adapted_Y D β₁ β₂ s hξm
  memLp_Z := memLp_Z D β₁ β₂ s
  adapted_Z := adapted_Z D β₁ β₂ s
  memLp_M := memLp_M D β₁ β₂ s
  adapted_M := adapted_M D β₁ β₂ s
  memLp_b _ := (memLp_Y D β₁ β₂ s hξ _).const_mul _
  adapted_b _ := (adapted_Y D β₁ β₂ s hξm _).const_mul _
  memLp_s i := (memLp_Z D β₁ β₂ s i).const_smul _
  adapted_s i := (adapted_Z D β₁ β₂ s i).const_smul _
  memLp_f _ := (memLp_X D β₁ β₂ s hξ _).const_mul _
  adapted_f _ := (adapted_X D β₁ β₂ s hξm _).const_mul _
  memLp_g := memLp_X D β₁ β₂ s hξ _
  adapted_g := adapted_X D β₁ β₂ s hξm _
  M_zero := M_zero D β₁ β₂ s
  M_mart := M_mart D β₁ β₂ s
  M_orth := M_orth D β₁ β₂ s

end Components

/-! ### The scheme of the linear generator -/

section Scheme

variable [CompleteSpace H] (D : HGridDrivers μ N H) (β₁ β₂ : ℝ) (s : HPerturbation D)
  (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)

include hβ₁ hβ₂ in
/-- The integrand relation `(1 + β₁ P_{i+1}) Z_i = P_{i+1} γ_i + Z̃_i`. -/
theorem Z_mul (i : Fin N) (ω : Ω) :
    (1 + β₁ * P D β₁ β₂ i.succ) • Z D β₁ β₂ s i ω
      = P D β₁ β₂ i.succ • s.γ i ω + Zp D β₁ β₂ s i ω := by
  unfold Z
  rw [smul_smul, mul_inv_cancel₀ (one_add_P_pos D hβ₁ hβ₂ i.succ).ne', one_smul]

/-- The Kunita–Watanabe decomposition of `p_{i+1}`, pointwise by definition of the remainder. -/
theorem p_succ_eq (i : Fin N) (ω : Ω) :
    p D β₁ β₂ s i.succ ω = (μ[p D β₁ β₂ s i.succ | D.ℱ i.castSucc]) ω
      + (D.step i).incrFun ((D.step i).kwCoeff (D.le_ambient _)
        ((memLp_p D β₁ β₂ s i.succ).toLp _)) ω + Rp D β₁ β₂ s i ω := by
  simp only [Rp, L2IncrementStep.kwRemFun]
  ring

include hβ₁ hβ₂ in
/-- The integrand relation in `L²`: `P_{i+1} (−β₁ Z_i + γ_i) + Z̃_i = Z_i`. -/
theorem smul_add_kwCoeff (i : Fin N) :
    P D β₁ β₂ i.succ • (Sv D β₁ β₂ s i + s.γv i)
        + (D.step i).kwCoeff (D.le_ambient _) ((memLp_p D β₁ β₂ s i.succ).toLp _)
      = toLpMeas _ (memLp_Z D β₁ β₂ s i) (adapted_Z D β₁ β₂ s i) := by
  rw [← toLpMeas_Zp, Sv, HPerturbation.γv, ← toLpMeas_add, ← toLpMeas_smul, ← toLpMeas_add]
  refine toLpMeas_congr _ _ _ _ _ (Filter.Eventually.of_forall fun ω => ?_)
  have h := Z_mul D β₁ β₂ s hβ₁ hβ₂ i ω
  simp only [Pi.add_apply, Pi.smul_apply]
  linear_combination (norm := module) -h

include hβ₁ hβ₂ in
/-- The integrand relation for the increments:
`P_{i+1} I_i (−β₁ Z_i + γ_i) + I_i Z̃_i = I_i Z_i` almost everywhere. -/
theorem incrFun_Z_ae (i : Fin N) :
    ∀ᵐ ω ∂μ, P D β₁ β₂ i.succ * (D.step i).incrFun (Sv D β₁ β₂ s i + s.γv i) ω
        + (D.step i).incrFun ((D.step i).kwCoeff (D.le_ambient _)
          ((memLp_p D β₁ β₂ s i.succ).toLp _)) ω
      = (D.step i).incrFun (toLpMeas _ (memLp_Z D β₁ β₂ s i) (adapted_Z D β₁ β₂ s i)) ω := by
  rw [← smul_add_kwCoeff D β₁ β₂ s hβ₁ hβ₂ i]
  filter_upwards [(D.step i).incrFun_add (P D β₁ β₂ i.succ • (Sv D β₁ β₂ s i + s.γv i))
      ((D.step i).kwCoeff (D.le_ambient _) ((memLp_p D β₁ β₂ s i.succ).toLp _)),
    (D.step i).incrFun_smul (Sv D β₁ β₂ s i + s.γv i) (P D β₁ β₂ i.succ)] with ω h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]

variable [IsFiniteMeasure μ] {ξ₀ : Ω → ℝ} (hξ : MemLp ξ₀ 2 μ)
  (hξm : StronglyMeasurable[D.ℱ 0] ξ₀)

include hβ₁ hβ₂ in
/-- The tuple of the linear base case solves the scheme of the linear generator with source
`s`. -/
theorem solves_tuple :
    (HCoefficients.lin N H β₁ β₂).Solves s (tuple D β₁ β₂ s hξ hξm) where
  forward i := ⟨Sv D β₁ β₂ s i, ((memLp_Z D β₁ β₂ s i).const_smul (-β₁)).coeFn_toLp,
    Filter.Eventually.of_forall fun ω => rfl⟩
  backward i := by
    filter_upwards [incrFun_Z_ae D β₁ β₂ s hβ₁ hβ₂ i] with ω hω
    change P D β₁ β₂ i.succ * X D β₁ β₂ s ξ₀ i.succ ω + p D β₁ β₂ s i.succ ω
      = P D β₁ β₂ i.castSucc * X D β₁ β₂ s ξ₀ i.castSucc ω + p D β₁ β₂ s i.castSucc ω
        - D.τ * (β₂ * X D β₁ β₂ s ξ₀ i.castSucc ω - s.φ i ω)
        + (D.step i).incrFun (toLpMeas _ (memLp_Z D β₁ β₂ s i) (adapted_Z D β₁ β₂ s i)) ω
        + (M D β₁ β₂ s i.succ ω - M D β₁ β₂ s i.castSucc ω)
    rw [X_succ, p_succ_eq D β₁ β₂ s i ω]
    have hM := congrFun (M_succ_sub D β₁ β₂ s i) ω
    have hR1 := P_mul D hβ₁ hβ₂ i
    have hR2 := p_mul D s hβ₁ hβ₂ i ω
    linear_combination (-(X D β₁ β₂ s ξ₀ i.castSucc ω)) * hR1 - hR2 + hω - hM
  terminal := by
    refine Filter.Eventually.of_forall fun ω => ?_
    change P D β₁ β₂ (Fin.last N) * X D β₁ β₂ s ξ₀ (Fin.last N) ω + p D β₁ β₂ s (Fin.last N) ω
      = X D β₁ β₂ s ξ₀ (Fin.last N) ω + s.ζ ω
    rw [P_last, p_last, one_mul]

end Scheme

end HLinearBase

end APosteriori.CoupledFBSDEJ
