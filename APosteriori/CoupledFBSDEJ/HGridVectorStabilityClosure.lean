/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridVectorStabilityRec

/-!
# Coefficient-perturbation stability of the vector model with Hilbert-valued integrands

Proposition 3.5 for a vector tuple with `n` forward and `m` backward coordinates, integrands in a
real inner product space `H` — at a Lévy driver `H = ℝᵈ × L²(ν)`, with jump integrands in
`L²(ν)` — and the coupling matrix `G ∈ ℝ^{m×n}` of Assumption 2.4. For an exact
vector tuple `Θ` and a perturbed vector tuple `Θ'` with perturbation data of norm `P`, under the
squared Lipschitz bounds on the coefficient differences with constant `L` and the terminal and
interior `G`-monotonicity of Assumption 2.5 along the two tuples,

`max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|² ≤ C_stab (E|δX₀|² + E|ζ|² + P)`,

where at a Lévy driver `∑_c E‖δZ_{c,i}‖² = E|δZᵢ|²_F + E‖δUᵢ‖²_{L²(ν)}`.

In the rank closure, on Case A (`n ≥ m`, `β₁ > 0`) the rank inequality
`|v|² ≤ c_G |Gᵀv|²` makes the `G`-weighted energy coercive for the backward errors,
`β₁ (∑ τ E|δYᵢ|² + ∑ τ ∑_c E‖δZ_{c,i}‖²) ≤ c_G E_G`; on Case B (`m ≥ n`, `α, β₂ > 0`) the rank
inequality `|x|² ≤ c_G |Gx|²` makes it coercive for the forward errors,
`α E|δX_N|² ≤ c_G E_G` and `β₂ ∑ τ E|δXᵢ|² ≤ c_G E_G`. The coupling matrix enters the energy
bound (A.5) through the factor `g² + 1` for any `g ≥ ‖G‖`, the operator norm, so the stability
constant is the scalar one at the effective coercivity `β₁ / (c_G (g² + 1))` on Case A and at the
effective constants `c_G (g² + 1) α⁻¹`, `c_G (g² + 1) β₂⁻¹` on Case B. It depends on `G` only
through `g` and `c_G`; for `G` of full rank, `g = ‖G‖` and `c_G = s_min(G)⁻²`.

## Main statements

* `HVecTuple.coercivity` — Case A coercivity of the `G`-weighted energy.
* `HVecTuple.coercivity_X`, `HVecTuple.coercivity_SX` — Case B coercivity.
* `HVecTuple.stability` — Proposition 3.5, Case A.
* `HVecTuple.stabilityB` — Proposition 3.5, Case B.
-/

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ} (Θ Θ' : HVecTuple D n m) {pert : HVecPert D n m}

/-! ### Coercivity of the `G`-weighted energy -/

section Coercivity

variable {G : Matrix (Fin m) (Fin n) ℝ} {cG : ℝ} {α β₁ β₂ : ℝ}

/-- Case A coercivity of the weighted energy:
`β₁ (∑ τ E|δYᵢ|² + ∑ τ ∑_c E‖δZ_{c,i}‖²) ≤ c_G E_G`. -/
theorem coercivity (hcG : 0 ≤ cG) (hA : VecTuple.RankA G cG) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 ≤ β₂) : β₁ * (Θ.SY Θ' + Θ.SZU Θ') ≤ cG * Θ.energyG Θ' G α β₁ β₂ := by
  have hτ := D.τ_nonneg
  have h1 : Θ.SY Θ' + Θ.SZU Θ'
      ≤ cG * ∑ i : Fin N, D.τ * (Θ.eGtY Θ' G i.castSucc + Θ.eGtZU Θ' G i) := by
    unfold SY SZU
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have e1 := Θ.eY_le_of_rankA Θ' hA i.castSucc
    have e2 := Θ.eZU_le_of_rankA Θ' hA i
    have := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hτ
    linarith
  have h2 : 0 ≤ cG * (α * Θ.eGX Θ' G (Fin.last N)) :=
    mul_nonneg hcG (mul_nonneg hα (Θ.eGX_nonneg Θ' G _))
  have h3 : 0 ≤ cG * (β₂ * ∑ i : Fin N, D.τ * Θ.eGX Θ' G i.castSucc) :=
    mul_nonneg hcG (mul_nonneg hβ₂ (Finset.sum_nonneg fun i _ =>
      mul_nonneg hτ (Θ.eGX_nonneg Θ' G _)))
  have h4 := mul_le_mul_of_nonneg_left h1 hβ₁
  unfold energyG
  linarith

/-- Case B terminal coercivity: `α E|δX_N|² ≤ c_G E_G`. -/
theorem coercivity_X (hcG : 0 ≤ cG) (hB : VecTuple.RankB G cG) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 ≤ β₂) : α * Θ.eX Θ' (Fin.last N) ≤ cG * Θ.energyG Θ' G α β₁ β₂ := by
  have hτ := D.τ_nonneg
  have h1 := mul_le_mul_of_nonneg_left (Θ.eX_le_of_rankB Θ' hB (Fin.last N)) hα
  have h3 : 0 ≤ cG * (β₂ * ∑ i : Fin N, D.τ * Θ.eGX Θ' G i.castSucc) :=
    mul_nonneg hcG (mul_nonneg hβ₂ (Finset.sum_nonneg fun i _ =>
      mul_nonneg hτ (Θ.eGX_nonneg Θ' G _)))
  have h4 : 0 ≤ cG * (β₁ * ∑ i : Fin N,
      D.τ * (Θ.eGtY Θ' G i.castSucc + Θ.eGtZU Θ' G i)) :=
    mul_nonneg hcG (mul_nonneg hβ₁ (Finset.sum_nonneg fun i _ =>
      mul_nonneg hτ (Θ.eGt_nonneg Θ' G i)))
  have e : α * (cG * Θ.eGX Θ' G (Fin.last N)) = cG * (α * Θ.eGX Θ' G (Fin.last N)) := by ring
  unfold energyG
  linarith

/-- Case B interior coercivity: `β₂ ∑ τ E|δXᵢ|² ≤ c_G E_G`. -/
theorem coercivity_SX (hcG : 0 ≤ cG) (hB : VecTuple.RankB G cG) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 ≤ β₂) : β₂ * Θ.SX Θ' ≤ cG * Θ.energyG Θ' G α β₁ β₂ := by
  have hτ := D.τ_nonneg
  have h1 : Θ.SX Θ' ≤ cG * ∑ i : Fin N, D.τ * Θ.eGX Θ' G i.castSucc := by
    unfold SX
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (Θ.eX_le_of_rankB Θ' hB i.castSucc) hτ
    linarith
  have h2 : 0 ≤ cG * (α * Θ.eGX Θ' G (Fin.last N)) :=
    mul_nonneg hcG (mul_nonneg hα (Θ.eGX_nonneg Θ' G _))
  have h4 : 0 ≤ cG * (β₁ * ∑ i : Fin N,
      D.τ * (Θ.eGtY Θ' G i.castSucc + Θ.eGtZU Θ' G i)) :=
    mul_nonneg hcG (mul_nonneg hβ₁ (Finset.sum_nonneg fun i _ =>
      mul_nonneg hτ (Θ.eGt_nonneg Θ' G i)))
  have h5 := mul_le_mul_of_nonneg_left h1 hβ₂
  unfold energyG
  linarith

end Coercivity

/-! ### Proposition 3.5 -/

section Closure

variable {Θ Θ'} {G : Matrix (Fin m) (Fin n) ℝ}

/-- Coefficient-perturbation stability of the vector model with `H`-valued integrands
(Proposition 3.5, Case A: `n ≥ m`, `β₁ > 0`, `|v|² ≤ c_G |Gᵀv|²`). For an exact vector solution
`Θ` and a perturbed vector tuple `Θ'` with perturbation data `pert`, under the squared Lipschitz
bounds with constant `L`, the `G`-monotonicity along the two tuples, any `g ≥ ‖G‖`, the discrete
Grönwall amplifications `K_F ≥ (1 + C_F τ)^N`, `K_B ≥ (1 + 2 C_θ τ)^N`, the mesh smallness
`C_θ τ ≤ 1/2` and the closure smallness `κ ≤ β/2` at the effective coercivity
`β = β₁ / (c_G (g² + 1))`,
`max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|² ≤ C_stab(β) (E|δX₀|² + E|ζ|² + P)`.
-/
theorem stability (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) {L : ℝ} (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) {g : ℝ} (hg : ‖GX G‖ ≤ g) {cG : ℝ} (hcG : 0 < cG)
    (hA : VecTuple.RankA G cG) {α β₁ β₂ : ℝ} (hα : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (hmono : Θ.MonotoneDiff Θ' G α β₁ β₂) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {ε : ℝ}
    (hε : 0 < ε) {KF KB : ℝ} (hKF : (1 + CF D.τ L * D.τ) ^ N ≤ KF)
    (hKB : (1 + 2 * Cθ L θ * D.τ) ^ N ≤ KB) (hsmall : Cθ L θ * D.τ ≤ 1 / 2)
    (hκ : stabκ D.τ ((N : ℝ) * D.τ) L θ ε KF KB ≤ β₁ / (cG * (g ^ 2 + 1)) / 2) :
    Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
      ≤ stabConst D.τ ((N : ℝ) * D.τ) L θ ε KF KB (β₁ / (cG * (g ^ 2 + 1)))
        * Θ.dataSq Θ' pert := by
  have hτ := D.τ_nonneg
  have hT : 0 ≤ (N : ℝ) * D.τ := by positivity
  have hCF : 0 ≤ CF D.τ L := by unfold CF; positivity
  have hCθ := Cθ_nonneg hL hθ
  have hKF0 : 0 ≤ KF := le_trans (by positivity) hKF
  have hKB0 : 0 ≤ KB := le_trans (by positivity) hKB
  have hg1 : 0 < g ^ 2 + 1 := by positivity
  set gG := g ^ 2 + 1 with hgG
  set β' := β₁ / (cG * gG) with hβ'
  have hβ'pos : 0 < β' := by rw [hβ']; positivity
  have h1 : Θ.energyG Θ' G α β₁ β₂ / gG
      ≤ ((ε + 2 * L * D.τ) * ((N : ℝ) * D.τ) + ε) * Θ.Xmax Θ'
        + (ε + 2 * L * D.τ) * (Θ.SY Θ' + Θ.SZU Θ') + ε * Θ.Ymax Θ'
        + (D.τ + (4 * ε)⁻¹) * Θ.dataSq Θ' pert := by
    rw [div_le_iff₀ hg1]
    have := Θ.energyG_le_closure hg hΘ h' hmono hL hLip hε
    unfold stabc₁ stabc₂ stabc₄ at this
    linarith
  have h2 : β' * (Θ.SY Θ' + Θ.SZU Θ') ≤ Θ.energyG Θ' G α β₁ β₂ / gG := by
    rw [le_div_iff₀ hg1]
    have hc := Θ.coercivity Θ' hcG.le hA hα hβ₁.le hβ₂
    have e : β' * (Θ.SY Θ' + Θ.SZU Θ') * gG = β₁ * (Θ.SY Θ' + Θ.SZU Θ') / cG := by
      rw [hβ']; field_simp
    rw [e, div_le_iff₀ hcG]
    linarith
  have h3 := Θ.Xmax_le_closure hΘ h' hL hLip hKF
  have h4 := Θ.Ymax_le_closure hΘ h' hL hLip hθ hθ1 hsmall hKB
  have h5 := Θ.eMN_le_closure hΘ h' hL hLip hθ hθ1
  have hA₃ : 0 ≤ KF * CF D.τ L := mul_nonneg hKF0 hCF
  have hA₄ : 0 ≤ KB * (2 * L + 2 * Cθ L θ * θ * ((N : ℝ) * D.τ)) :=
    mul_nonneg hKB0 (add_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) hθ.le) hT))
  have hc₁ : 0 ≤ (ε + 2 * L * D.τ) * ((N : ℝ) * D.τ) + ε := by positivity
  have hκ' : ((ε + 2 * L * D.τ) * ((N : ℝ) * D.τ) + ε) * (KF * CF D.τ L) + (ε + 2 * L * D.τ)
      + ε * (KB * (2 * L + 2 * Cθ L θ * θ * ((N : ℝ) * D.τ))) * (KF * CF D.τ L) ≤ β' / 2 := by
    unfold stabκ stabc₁ stabc₂ stabA₃ stabA₄ at hκ; exact hκ
  obtain ⟨-, hW, hXc, hYc⟩ := stability_closure hβ'pos hA₃ hA₄ hc₁ hε.le
    (add_nonneg (Θ.SY_nonneg Θ') (Θ.SZU_nonneg Θ')) h1 h2 h3 h4 hκ'
  have hXc' : Θ.Xmax Θ' ≤ stabcX D.τ ((N : ℝ) * D.τ) L θ ε KF KB β' * Θ.dataSq Θ' pert := hXc
  have hYc' : Θ.Ymax Θ' ≤ stabcY D.τ ((N : ℝ) * D.τ) L θ ε KF KB β' * Θ.dataSq Θ' pert := hYc
  have hW' : Θ.SY Θ' + Θ.SZU Θ'
      ≤ 2 * stabCd D.τ ((N : ℝ) * D.τ) L θ ε KF KB / β' * Θ.dataSq Θ' pert := hW
  have hSZU : Θ.SZU Θ'
      ≤ 2 * stabCd D.τ ((N : ℝ) * D.τ) L θ ε KF KB / β' * Θ.dataSq Θ' pert := by
    linarith [Θ.SY_nonneg Θ']
  have e1 := mul_le_mul_of_nonneg_left hXc'
    (add_nonneg (by linarith : (0 : ℝ) ≤ 2 * L) (mul_nonneg hθ.le hT))
  have e2 := mul_le_mul_of_nonneg_left hYc' (mul_nonneg hCθ hT)
  unfold stabConst
  linarith

/-- Coefficient-perturbation stability of the vector model with `H`-valued integrands
(Proposition 3.5, Case B: `m ≥ n`, `α, β₂ > 0`, `|x|² ≤ c_G |Gx|²`): under the hypotheses of the
first case with `θ ≤ 1/2` and the closure smallness `κ_B ≤ 1/2`, the estimate of the
`(α, β₂)`-branch holds at the effective constants `c_G (g² + 1) α⁻¹` and
`c_G (g² + 1) β₂⁻¹`, `g ≥ ‖G‖`. -/
theorem stabilityB (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) {L : ℝ} (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) {g : ℝ} (hg : ‖GX G‖ ≤ g) {cG : ℝ} (hcG : 0 < cG)
    (hB : VecTuple.RankB G cG) {α β₁ β₂ : ℝ} (hα : 0 < α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂)
    (hmono : Θ.MonotoneDiff Θ' G α β₁ β₂) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) {ε : ℝ}
    (hε : 0 < ε) {KF KB : ℝ} (hKF : (1 + CF D.τ L * D.τ) ^ N ≤ KF)
    (hKB : (1 + 2 * Cθ L θ * D.τ) ^ N ≤ KB) (hsmall : Cθ L θ * D.τ ≤ 1 / 2)
    (hκ : stabκB D.τ ((N : ℝ) * D.τ) L θ ε KF KB (cG * (g ^ 2 + 1) * α⁻¹)
      (cG * (g ^ 2 + 1) * β₂⁻¹) ≤ 1 / 2) :
    Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
      ≤ stabConstB D.τ ((N : ℝ) * D.τ) L θ ε KF KB (cG * (g ^ 2 + 1) * α⁻¹)
        (cG * (g ^ 2 + 1) * β₂⁻¹) * Θ.dataSq Θ' pert := by
  have hτ := D.τ_nonneg
  have hT : 0 ≤ (N : ℝ) * D.τ := by positivity
  have hCθ := Cθ_nonneg hL hθ
  have hKF0 : 0 ≤ KF := le_trans (pow_nonneg (by unfold CF; positivity) N) hKF
  have hKB0 : 0 ≤ KB := le_trans (pow_nonneg (by positivity) N) hKB
  have hg1 : 0 < g ^ 2 + 1 := by positivity
  set gG := g ^ 2 + 1 with hgG
  set a := cG * gG * α⁻¹ with ha_def
  set b := cG * gG * β₂⁻¹ with hb_def
  have ha : 0 ≤ a := by rw [ha_def]; positivity
  have hb : 0 ≤ b := by rw [hb_def]; positivity
  set E := Θ.energyG Θ' G α β₁ β₂ / gG with hE
  have hcX := Θ.coercivity_X Θ' hcG.le hB hα.le hβ₁ hβ₂.le
  have hcS := Θ.coercivity_SX Θ' hcG.le hB hα.le hβ₁ hβ₂.le
  have hE0 : 0 ≤ E := by
    rw [hE]
    refine div_nonneg ?_ hg1.le
    have := mul_nonneg hα.le (Θ.eX_nonneg Θ' (Fin.last N))
    have hcE : 0 ≤ cG * Θ.energyG Θ' G α β₁ β₂ := by linarith
    exact (mul_nonneg_iff_of_pos_left hcG).mp hcE
  have hxN : Θ.eX Θ' (Fin.last N) ≤ a * E := by
    rw [hE, ha_def]
    have e : cG * gG * α⁻¹ * (Θ.energyG Θ' G α β₁ β₂ / gG)
        = cG * Θ.energyG Θ' G α β₁ β₂ / α := by
      field_simp
    rw [e, le_div_iff₀ hα]
    linarith
  have hsX : Θ.SX Θ' ≤ b * E := by
    rw [hE, hb_def]
    have e : cG * gG * β₂⁻¹ * (Θ.energyG Θ' G α β₁ β₂ / gG)
        = cG * Θ.energyG Θ' G α β₁ β₂ / β₂ := by
      field_simp
    rw [e, le_div_iff₀ hβ₂]
    linarith
  -- the backward Grönwall bound through the energy
  have hY : Θ.Ymax Θ' ≤ stabBaY L θ KB a b * E + stabBbY L θ KB * Θ.dataSq Θ' pert := by
    have h := Θ.Ymax_le_closureB hΘ h' hL hLip hθ (by linarith) hsmall hKB
    have e1 := mul_le_mul_of_nonneg_left hxN (by linarith : (0 : ℝ) ≤ 2 * L)
    have e2 := mul_le_mul_of_nonneg_left hsX (by positivity : (0 : ℝ) ≤ 2 * Cθ L θ * θ)
    have h2 := mul_le_mul_of_nonneg_left (show 2 * L * Θ.eX Θ' (Fin.last N)
        + 2 * Cθ L θ * θ * Θ.SX Θ' + (2 + 2 * Cθ L θ) * Θ.dataSq Θ' pert
        ≤ 2 * L * (a * E) + 2 * Cθ L θ * θ * (b * E)
          + (2 + 2 * Cθ L θ) * Θ.dataSq Θ' pert by linarith) hKB0
    unfold stabBaY stabBbY
    linarith
  -- the summed coercive bound through the energy
  have hVM := Θ.coercive_sum_closure hΘ h' hL hLip hθ
  have hV0 := Θ.SZU_nonneg Θ'
  have hM0 := Θ.eMN_nonneg Θ'
  have e1 := mul_le_mul_of_nonneg_left hxN (by linarith : (0 : ℝ) ≤ 2 * L)
  have e2 := mul_le_mul_of_nonneg_left hsX hθ.le
  have e3 := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ Cθ L θ * ((N : ℝ) * D.τ))
  have hV : Θ.SZU Θ' ≤ stabBaV ((N : ℝ) * D.τ) L θ KB a b * E
      + stabBbV ((N : ℝ) * D.τ) L θ KB * Θ.dataSq Θ' pert := by
    have hhalf : 0 ≤ (1 / 2 - θ) * Θ.SZU Θ' := mul_nonneg (by linarith) hV0
    unfold stabBaV stabBbV
    linarith
  have hM : Θ.eMN Θ' ≤ stabBaM ((N : ℝ) * D.τ) L θ KB a b * E
      + stabBbM ((N : ℝ) * D.τ) L θ KB * Θ.dataSq Θ' pert := by
    have hpos : 0 ≤ (1 - θ) * Θ.SZU Θ' := mul_nonneg (by linarith) hV0
    unfold stabBaM stabBbM
    linarith
  -- the total interior error through the energy
  have hW : Θ.SY Θ' + Θ.SZU Θ' ≤ stabBaW ((N : ℝ) * D.τ) L θ KB a b * E
      + stabBbW ((N : ℝ) * D.τ) L θ KB * Θ.dataSq Θ' pert := by
    have e4 := Θ.SY_le Θ'
    have e5 := mul_le_mul_of_nonneg_left hY hT
    unfold stabBaW stabBbW
    linarith
  -- the forward Grönwall bound through the energy
  have hX : Θ.Xmax Θ' ≤ stabBaX D.τ ((N : ℝ) * D.τ) L θ KF KB a b * E
      + stabBbX D.τ ((N : ℝ) * D.τ) L θ KF KB * Θ.dataSq Θ' pert := by
    have h0 : Θ.Xmax Θ' ≤ stabA₃ D.τ L KF * (Θ.SY Θ' + Θ.SZU Θ')
        + stabB₃ D.τ L KF * Θ.dataSq Θ' pert := Θ.Xmax_le_closure hΘ h' hL hLip hKF
    have h1 := mul_le_mul_of_nonneg_left hW (stabA₃_nonneg hτ hL hKF0)
    unfold stabBaX stabBbX
    linarith
  -- the energy closure
  have hEc : E ≤ stabc₁ D.τ ((N : ℝ) * D.τ) L ε * Θ.Xmax Θ'
      + stabc₂ D.τ L ε * (Θ.SY Θ' + Θ.SZU Θ') + ε * Θ.Ymax Θ'
      + stabc₄ D.τ ε * Θ.dataSq Θ' pert := by
    rw [hE, div_le_iff₀ hg1]
    have := Θ.energyG_le_closure hg hΘ h' hmono hL hLip hε
    linarith
  have hc₁ : 0 ≤ stabc₁ D.τ ((N : ℝ) * D.τ) L ε := by unfold stabc₁; positivity
  have hc₂ : 0 ≤ stabc₂ D.τ L ε := by unfold stabc₂; positivity
  have hκ' : stabc₁ D.τ ((N : ℝ) * D.τ) L ε * stabBaX D.τ ((N : ℝ) * D.τ) L θ KF KB a b
      + stabc₂ D.τ L ε * stabBaW ((N : ℝ) * D.τ) L θ KB a b
      + ε * stabBaY L θ KB a b ≤ 1 / 2 := hκ
  have hE2 : E ≤ 2 * stabCdB D.τ ((N : ℝ) * D.τ) L θ ε KF KB * Θ.dataSq Θ' pert :=
    stability_closureB_energy hE0 hc₁ hc₂ hε.le hEc hX hW hY hκ'
  -- assembly
  have hsum : 0 ≤ stabBaX D.τ ((N : ℝ) * D.τ) L θ KF KB a b + stabBaY L θ KB a b
      + stabBaV ((N : ℝ) * D.τ) L θ KB a b + stabBaM ((N : ℝ) * D.τ) L θ KB a b :=
    add_nonneg (add_nonneg (add_nonneg (stabBaX_nonneg hτ hT hL hθ hKF0 hKB0 ha hb)
      (stabBaY_nonneg hL hθ hKB0 ha hb)) (stabBaV_nonneg hT hL hθ hKB0 ha hb))
      (stabBaM_nonneg hT hL hθ hKB0 ha hb)
  have hfin := mul_le_mul_of_nonneg_left hE2 hsum
  unfold stabConstB
  linarith

end Closure

end HVecTuple

end APosteriori.CoupledFBSDEJ
