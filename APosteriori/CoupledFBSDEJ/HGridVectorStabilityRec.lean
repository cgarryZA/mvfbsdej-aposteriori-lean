/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridVectorStabilityEnergy
import APosteriori.CoupledFBSDEJ.HGridStabilityClosure

/-!
# The forward and backward estimates of the vector model with Hilbert-valued integrands

For an exact vector tuple `Θ` and a perturbed vector tuple `Θ'` with integrands in a real inner
product space `H`, the forward and backward energy estimates of the difference are the scalar
ones on the coordinate tuples, summed over the coordinates. The forward relation gives the
`(1 + C_F τ)`-recursion of `E|δXᵢ|²` with `C_F = 2 (2 + τ) (1 + L)` and, by discrete Grönwall,
the forward estimate (A.6),

`max E|δXₖ|² ≤ K_F C_F (∑ τ E|δYᵢ|² + ∑ τ ∑_c E‖δZ_{c,i}‖²) + K_F (1 + C_F) d`,

for `K_F ≥ (1 + C_F τ)^N` and `d = E|δX₀|² + E|ζ|² + P`. The backward relation with the
degree-one Young split at `θ` gives the coercive per-step bound (A.7) with
`C_θ = (L + 1)/θ + 1 + θ`, its backward Grönwall form (A.8) for `C_θ τ ≤ 1/2`,

`max E|δYₖ|² ≤ K_B (E|δY_N|² + 2 C_θ (θ ∑ τ E|δXᵢ|² + ∑ τ E|φᵢ|²))`,

for `K_B ≥ (1 + 2 C_θ τ)^N`, and, summed over the grid, the control of the integrand energy
`∑ τ ∑_c E‖δZ_{c,i}‖²` — at a Lévy driver `∑ τ (E|δZᵢ|²_F + E‖δUᵢ‖²_{L²(ν)})` — and of the
martingale energy `E|δM_N|²`. No constant here depends on the coupling matrix.

## Main statements

* `HVecTuple.forward_step`, `HVecTuple.Xmax_le_closure` — the forward estimate (A.6).
* `HVecTuple.backward_step`, `HVecTuple.backward_sup` — the backward estimates (A.7)–(A.8).
* `HVecTuple.eY_last_le` — the terminal error.
* `HVecTuple.Ymax_le_closure`, `HVecTuple.Ymax_le_closureB` — the backward estimate in the
  closure forms of the two branches.
* `HVecTuple.coercive_sum`, `HVecTuple.eMN_le_closure`, `HVecTuple.coercive_sum_closure` — the
  integrand and martingale energies.
-/

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ} (Θ : HVecTuple D n m) {Θ' : HVecTuple D n m}
  {pert : HVecPert D n m} {L θ : ℝ}

/-! ### The forward estimate -/

omit [IsProbabilityMeasure μ] in
/-- The forward per-step energy bound (A.6) in the vector model:
`E|δX_{i+1}|² ≤ (1 + C_F τ) E|δXᵢ|² + C_F τ (E|δYᵢ|² + ∑_c E‖δZ_{c,i}‖² + E|χᵢ|² + ∑ₐ E‖γ_{a,i}‖²)`
with `C_F = 2 (2 + τ) (1 + L)`. -/
theorem forward_step (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) (i : Fin N) :
    Θ.eX Θ' i.succ
      ≤ (1 + 2 * (2 + D.τ) * (1 + L) * D.τ) * Θ.eX Θ' i.castSucc
        + 2 * (2 + D.τ) * (1 + L) * D.τ
          * ((Θ.eY Θ' i.castSucc + Θ.eZU Θ' i) + pert.pχ i + pert.pγ i) := by
  have hτ := D.τ_nonneg
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    HGridTuple.forward_step_bound_raw (hΘ.fwdTuple a) (h'.fwdTuple a) i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hpy : Θ.eX Θ' i.succ
      ≤ (1 + D.τ) * Θ.eX Θ' i.castSucc
        + (D.τ + D.τ ^ 2) * (2 * (∑ a, ‖(Θ.fwdTuple a).db (Θ'.fwdTuple a) i‖ ^ 2 + pert.pχ i))
        + 2 * (D.τ * ∑ a, (Θ.fwdTuple a).eδs (Θ'.fwdTuple a) i + D.τ * pert.pγ i) := by
    unfold eX HVecPert.pχ HVecPert.pγ
    linarith
  have hu : 2 * (∑ a, ‖(Θ.fwdTuple a).db (Θ'.fwdTuple a) i‖ ^ 2 + pert.pχ i)
      ≤ 2 * (L * (Θ.eX Θ' i.castSucc + (Θ.eY Θ' i.castSucc + Θ.eZU Θ' i)) + pert.pχ i) := by
    have := hLip.b i
    unfold errNode at this
    linarith
  have hm : 2 * (D.τ * ∑ a, (Θ.fwdTuple a).eδs (Θ'.fwdTuple a) i + D.τ * pert.pγ i)
      ≤ 2 * (D.τ * (L * (Θ.eX Θ' i.castSucc + (Θ.eY Θ' i.castSucc + Θ.eZU Θ' i)))
        + D.τ * pert.pγ i) := by
    have := mul_le_mul_of_nonneg_left (hLip.s i) hτ
    unfold errNode at this
    linarith
  have hr : 0 ≤ Θ.eY Θ' i.castSucc + Θ.eZU Θ' i :=
    add_nonneg (Θ.eY_nonneg Θ' _) (Θ.eZU_nonneg Θ' i)
  exact forward_arith hτ hL (Θ.eX_nonneg Θ' _) hr (pert.pχ_nonneg i) (pert.pγ_nonneg i) hpy hu hm

omit [IsProbabilityMeasure μ] in
/-- The forward Grönwall bound (A.6) in closure form:
`max E|δXₖ|² ≤ K_F C_F (∑ τ E|δYᵢ|² + ∑ τ ∑_c E‖δZ_{c,i}‖²) + K_F (1 + C_F) d`. -/
theorem Xmax_le_closure (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) {KF : ℝ} (hKF : (1 + CF D.τ L * D.τ) ^ N ≤ KF) :
    Θ.Xmax Θ' ≤ KF * CF D.τ L * (Θ.SY Θ' + Θ.SZU Θ')
      + KF * (1 + CF D.τ L) * Θ.dataSq Θ' pert := by
  have hτ := D.τ_nonneg
  have hCF : 0 ≤ CF D.τ L := by unfold CF; positivity
  have hKF0 : 0 ≤ KF := le_trans (by positivity) hKF
  have h := forward_sup_stability (Θ.eX Θ')
    (fun i => (Θ.eY Θ' i.castSucc + Θ.eZU Θ' i) + pert.pχ i + pert.pγ i)
    (2 * (2 + D.τ) * (1 + L)) D.τ (by positivity) hτ
    (fun i => add_nonneg (add_nonneg (add_nonneg (Θ.eY_nonneg Θ' _) (Θ.eZU_nonneg Θ' i))
      (pert.pχ_nonneg i)) (pert.pγ_nonneg i))
    (Θ.eX_nonneg Θ') (fun i => Θ.forward_step hΘ h' hL hLip i)
  have hsum : ∑ i : Fin N, 2 * (2 + D.τ) * (1 + L) * D.τ
        * ((Θ.eY Θ' i.castSucc + Θ.eZU Θ' i) + pert.pχ i + pert.pγ i)
      = CF D.τ L * (Θ.SY Θ' + Θ.SZU Θ' + pert.Pχγ) := by
    unfold SY SZU HVecPert.Pχγ CF
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at h
  have hbr : 0 ≤ Θ.eX Θ' 0 + CF D.τ L * (Θ.SY Θ' + Θ.SZU Θ' + pert.Pχγ) :=
    add_nonneg (Θ.eX_nonneg Θ' 0) (mul_nonneg hCF (add_nonneg (add_nonneg (Θ.SY_nonneg Θ')
      (Θ.SZU_nonneg Θ')) pert.Pχγ_nonneg))
  have h1 : Θ.Xmax Θ' ≤ KF * (Θ.eX Θ' 0 + CF D.τ L * (Θ.SY Θ' + Θ.SZU Θ' + pert.Pχγ)) :=
    h.trans (mul_le_mul_of_nonneg_right hKF hbr)
  have h2 : Θ.eX Θ' 0 + CF D.τ L * (Θ.SY Θ' + Θ.SZU Θ' + pert.Pχγ)
      ≤ Θ.dataSq Θ' pert + CF D.τ L * (Θ.SY Θ' + Θ.SZU Θ') + CF D.τ L * Θ.dataSq Θ' pert := by
    have e1 := mul_le_mul_of_nonneg_left (pert.Pχγ_le.trans (Θ.normSq_le_dataSq Θ' pert)) hCF
    have e2 := Θ.eX_zero_le_dataSq Θ' pert
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hKF0
  linarith

/-! ### The backward estimates -/

/-- The backward per-step coercive bound (A.7) in the vector model, with the degree-one split at
`θ`: `E|δYᵢ|² + (1 − θ) τ ∑_c E‖δZ_{c,i}‖² + ∑_c E|ΔδM_{c,i}|²
  ≤ E|δY_{i+1}|² + C_θ τ E|δYᵢ|² + θ τ E|δXᵢ|² + τ E|φᵢ|²`. -/
theorem backward_step (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) (hθ : 0 < θ) (i : Fin N) :
    Θ.eY Θ' i.castSucc + (1 - θ) * D.τ * Θ.eZU Θ' i
        + ∑ c, ‖(Θ.bwdTuple c).ddM (Θ'.bwdTuple c) i‖ ^ 2
      ≤ Θ.eY Θ' i.succ + ((L + 1) / θ + 1 + θ) * D.τ * Θ.eY Θ' i.castSucc
        + θ * D.τ * Θ.eX Θ' i.castSucc + D.τ * pert.pφ i := by
  have hτ := D.τ_nonneg
  have hL1 : 0 < L + 1 := by linarith
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
    HGridTuple.backward_step_bound_raw (hΘ.bwdTuple c) (h'.bwdTuple c) hL hθ i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hf : θ / (L + 1) * ∑ c, ‖(Θ.bwdTuple c).df (Θ'.bwdTuple c) i‖ ^ 2
      ≤ θ * Θ.errNode Θ' i := by
    have h2 := mul_le_mul_of_nonneg_left (hLip.f i) (div_pos hθ hL1).le
    have h3 : θ / (L + 1) * L ≤ θ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL1]; nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (Θ.errNode_nonneg Θ' i)
    have e : θ / (L + 1) * (L * Θ.errNode Θ' i) = θ / (L + 1) * L * Θ.errNode Θ' i := by ring
    linarith
  unfold errNode at hf
  unfold eX eY eZU HVecPert.pφ
  unfold eX eY eZU at hf
  have := mul_le_mul_of_nonneg_left hf hτ
  linarith

/-- The backward Grönwall bound (A.8) in the vector model, for `C_θ τ ≤ 1/2`:
`max E|δYₖ|² ≤ (1 + 2 C_θ τ)^N (E|δY_N|² + ∑ᵢ 2 C_θ τ (θ E|δXᵢ|² + E|φᵢ|²))`. -/
theorem backward_sup (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hsmall : ((L + 1) / θ + 1 + θ) * D.τ ≤ 1 / 2) :
    Θ.Ymax Θ' ≤ (1 + 2 * ((L + 1) / θ + 1 + θ) * D.τ) ^ N
      * (Θ.eY Θ' (Fin.last N)
        + ∑ i : Fin N, 2 * ((L + 1) / θ + 1 + θ) * D.τ
          * (θ * Θ.eX Θ' i.castSucc + pert.pφ i)) := by
  have hτ := D.τ_nonneg
  have hC1 : 1 ≤ (L + 1) / θ + 1 + θ := by
    have : 0 ≤ (L + 1) / θ := div_nonneg (by linarith) hθ.le
    linarith
  have hCτ : 0 ≤ ((L + 1) / θ + 1 + θ) * D.τ := mul_nonneg (by linarith) hτ
  refine backward_sup_stability_of_recursion (Θ.eY Θ')
    (fun i => θ * Θ.eX Θ' i.castSucc + pert.pφ i) (2 * ((L + 1) / θ + 1 + θ)) D.τ
    (by linarith) hτ (fun i => add_nonneg (mul_nonneg hθ.le (Θ.eX_nonneg Θ' _))
      (pert.pφ_nonneg i)) (Θ.eY_nonneg Θ') fun i => ?_
  have hstep := Θ.backward_step hΘ h' hL hLip hθ i
  have hZU : 0 ≤ (1 - θ) * D.τ * Θ.eZU Θ' i :=
    mul_nonneg (mul_nonneg (by linarith) hτ) (Θ.eZU_nonneg Θ' i)
  have hM : 0 ≤ ∑ c, ‖(Θ.bwdTuple c).ddM (Θ'.bwdTuple c) i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have himp : Θ.eY Θ' i.castSucc
      ≤ (Θ.eY Θ' i.succ + (θ * D.τ * Θ.eX Θ' i.castSucc + D.τ * pert.pφ i))
        + ((L + 1) / θ + 1 + θ) * D.τ * Θ.eY Θ' i.castSucc := by linarith
  have hexp := BackwardStep.implicit_to_explicit_step (Θ.eY Θ' i.castSucc)
    (Θ.eY Θ' i.succ) (θ * D.τ * Θ.eX Θ' i.castSucc + D.τ * pert.pφ i)
    ((L + 1) / θ + 1 + θ) D.τ (Θ.eY_nonneg Θ' _) hsmall hCτ himp
  have hdata : 0 ≤ θ * Θ.eX Θ' i.castSucc + pert.pφ i :=
    add_nonneg (mul_nonneg hθ.le (Θ.eX_nonneg Θ' _)) (pert.pφ_nonneg i)
  have hfac : (1 + 2 * (((L + 1) / θ + 1 + θ) * D.τ)) * D.τ
      ≤ 2 * ((L + 1) / θ + 1 + θ) * D.τ := by
    nlinarith
  have hkey : (1 + 2 * (((L + 1) / θ + 1 + θ) * D.τ))
        * (θ * D.τ * Θ.eX Θ' i.castSucc + D.τ * pert.pφ i)
      ≤ 2 * ((L + 1) / θ + 1 + θ) * D.τ * (θ * Θ.eX Θ' i.castSucc + pert.pφ i) := by
    have h := mul_le_mul_of_nonneg_right hfac hdata
    nlinarith [h]
  change Θ.eY Θ' i.castSucc ≤ (1 + 2 * ((L + 1) / θ + 1 + θ) * D.τ) * Θ.eY Θ' i.succ
    + 2 * ((L + 1) / θ + 1 + θ) * D.τ * (θ * Θ.eX Θ' i.castSucc + pert.pφ i)
  nlinarith [hexp, hkey]

omit [IsProbabilityMeasure μ] in
/-- The terminal error: `E|δY_N|² ≤ 2 L E|δX_N|² + 2 E|ζ|²`. -/
theorem eY_last_le (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert)
    (hLip : Θ.LipschitzDiff Θ' L) :
    Θ.eY Θ' (Fin.last N) ≤ 2 * L * Θ.eX Θ' (Fin.last N) + 2 * pert.pζ := by
  have h1 : Θ.eY Θ' (Fin.last N)
      ≤ ∑ c, 2 * (‖(Θ.bwdTuple c).dg (Θ'.bwdTuple c)‖ ^ 2 + ‖(pert.bwdPert c).ζv‖ ^ 2) := by
    unfold eY
    refine Finset.sum_le_sum fun c _ => ?_
    rw [HGridTuple.dY_last (hΘ.bwdTuple c) (h'.bwdTuple c)]
    exact norm_sub_sq_le_two _ _
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h1
  have h2 := hLip.g
  have h3 : ∑ c, ‖(pert.bwdPert c).ζv‖ ^ 2 = pert.pζ := rfl
  rw [h3] at h1
  linarith

/-- The backward Grönwall bound in closure form:
`max E|δYₖ|² ≤ K_B (2L + 2 C_θ θ T) max E|δXₖ|² + K_B (2 + 2 C_θ) d`. -/
theorem Ymax_le_closure (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hsmall : Cθ L θ * D.τ ≤ 1 / 2)
    {KB : ℝ} (hKB : (1 + 2 * Cθ L θ * D.τ) ^ N ≤ KB) :
    Θ.Ymax Θ' ≤ KB * (2 * L + 2 * Cθ L θ * θ * ((N : ℝ) * D.τ)) * Θ.Xmax Θ'
      + KB * (2 + 2 * Cθ L θ) * Θ.dataSq Θ' pert := by
  have hτ := D.τ_nonneg
  have hCθ := Cθ_nonneg hL hθ
  have hKB0 : 0 ≤ KB := le_trans (by positivity) hKB
  have h := Θ.backward_sup hΘ h' hL hLip hθ hθ1 hsmall
  have hsum : ∑ i : Fin N, 2 * ((L + 1) / θ + 1 + θ) * D.τ
        * (θ * Θ.eX Θ' i.castSucc + pert.pφ i)
      = 2 * Cθ L θ * (θ * Θ.SX Θ' + pert.Pφ) := by
    unfold SX HVecPert.Pφ Cθ
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at h
  have hbr : 0 ≤ Θ.eY Θ' (Fin.last N) + 2 * Cθ L θ * (θ * Θ.SX Θ' + pert.Pφ) :=
    add_nonneg (Θ.eY_nonneg Θ' _) (mul_nonneg (by linarith)
      (add_nonneg (mul_nonneg hθ.le (Θ.SX_nonneg Θ')) pert.Pφ_nonneg))
  have h1 : Θ.Ymax Θ' ≤ KB * (Θ.eY Θ' (Fin.last N) + 2 * Cθ L θ * (θ * Θ.SX Θ' + pert.Pφ)) :=
    h.trans (mul_le_mul_of_nonneg_right hKB hbr)
  have h2 : Θ.eY Θ' (Fin.last N) + 2 * Cθ L θ * (θ * Θ.SX Θ' + pert.Pφ)
      ≤ (2 * L + 2 * Cθ L θ * θ * ((N : ℝ) * D.τ)) * Θ.Xmax Θ'
        + (2 + 2 * Cθ L θ) * Θ.dataSq Θ' pert := by
    have e1 := Θ.eY_last_le hΘ h' hLip
    have e2 := mul_le_mul_of_nonneg_left (Θ.le_Xmax Θ' (Fin.last N))
      (by linarith : (0 : ℝ) ≤ 2 * L)
    have e3 := mul_le_mul_of_nonneg_left (Θ.SX_le Θ')
      (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * Cθ L θ) hθ.le)
    have e4 := mul_le_mul_of_nonneg_left (pert.Pφ_le.trans (Θ.normSq_le_dataSq Θ' pert))
      (by linarith : (0 : ℝ) ≤ 2 * Cθ L θ)
    have e5 := Θ.pζ_le_dataSq Θ' pert
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hKB0
  linarith

/-- The backward Grönwall bound in the closure form of the `(α, β₂)`-branch:
`max E|δYₖ|² ≤ K_B (2L E|δX_N|² + 2 C_θ θ ∑ τ E|δXᵢ|² + (2 + 2 C_θ) d)`. -/
theorem Ymax_le_closureB (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hsmall : Cθ L θ * D.τ ≤ 1 / 2)
    {KB : ℝ} (hKB : (1 + 2 * Cθ L θ * D.τ) ^ N ≤ KB) :
    Θ.Ymax Θ' ≤ KB * (2 * L * Θ.eX Θ' (Fin.last N) + 2 * Cθ L θ * θ * Θ.SX Θ'
      + (2 + 2 * Cθ L θ) * Θ.dataSq Θ' pert) := by
  have hτ := D.τ_nonneg
  have hCθ := Cθ_nonneg hL hθ
  have hKB0 : 0 ≤ KB := le_trans (by positivity) hKB
  have h := Θ.backward_sup hΘ h' hL hLip hθ hθ1 hsmall
  have hsum : ∑ i : Fin N, 2 * ((L + 1) / θ + 1 + θ) * D.τ
        * (θ * Θ.eX Θ' i.castSucc + pert.pφ i)
      = 2 * Cθ L θ * (θ * Θ.SX Θ' + pert.Pφ) := by
    unfold SX HVecPert.Pφ Cθ
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at h
  have hbr : 0 ≤ Θ.eY Θ' (Fin.last N) + 2 * Cθ L θ * (θ * Θ.SX Θ' + pert.Pφ) :=
    add_nonneg (Θ.eY_nonneg Θ' _) (mul_nonneg (by linarith)
      (add_nonneg (mul_nonneg hθ.le (Θ.SX_nonneg Θ')) pert.Pφ_nonneg))
  have h1 : Θ.Ymax Θ' ≤ KB * (Θ.eY Θ' (Fin.last N) + 2 * Cθ L θ * (θ * Θ.SX Θ' + pert.Pφ)) :=
    h.trans (mul_le_mul_of_nonneg_right hKB hbr)
  have h2 : Θ.eY Θ' (Fin.last N) + 2 * Cθ L θ * (θ * Θ.SX Θ' + pert.Pφ)
      ≤ 2 * L * Θ.eX Θ' (Fin.last N) + 2 * Cθ L θ * θ * Θ.SX Θ'
        + (2 + 2 * Cθ L θ) * Θ.dataSq Θ' pert := by
    have e1 := Θ.eY_last_le hΘ h' hLip
    have e4 := mul_le_mul_of_nonneg_left (pert.Pφ_le.trans (Θ.normSq_le_dataSq Θ' pert))
      (by linarith : (0 : ℝ) ≤ 2 * Cθ L θ)
    have e5 := Θ.pζ_le_dataSq Θ' pert
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hKB0
  linarith

/-! ### The integrand and martingale energies -/

/-- The summed coercive bound (A.7) in the vector model:
`(1 − θ) ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|²
  ≤ E|δY_N|² + ∑ᵢ (C_θ τ E|δYᵢ|² + θ τ E|δXᵢ|² + τ E|φᵢ|²)`. -/
theorem coercive_sum (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) (hθ : 0 < θ) :
    (1 - θ) * Θ.SZU Θ' + Θ.eMN Θ'
      ≤ Θ.eY Θ' (Fin.last N)
        + ∑ i : Fin N, (((L + 1) / θ + 1 + θ) * D.τ * Θ.eY Θ' i.castSucc
          + θ * D.τ * Θ.eX Θ' i.castSucc + D.τ * pert.pφ i) := by
  have hM : Θ.eMN Θ' = ∑ i : Fin N, ∑ c, ‖(Θ.bwdTuple c).ddM (Θ'.bwdTuple c) i‖ ^ 2 := by
    unfold eMN
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [HGridTuple.dM_eq_cum,
      (HGridTuple.isNodeMartingaleDifference_ddM _ _).norm_cum_sq D.mono, cum_last]
  have htel : ∑ i : Fin N, (Θ.eY Θ' i.succ - Θ.eY Θ' i.castSucc)
      = Θ.eY Θ' (Fin.last N) - Θ.eY Θ' 0 :=
    sum_succ_sub_castSucc (Θ.eY Θ')
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Θ.backward_step hΘ h' hL hLip hθ i
  have hY0 := Θ.eY_nonneg Θ' 0
  have hSZU : (1 - θ) * Θ.SZU Θ' = ∑ i : Fin N, (1 - θ) * D.τ * Θ.eZU Θ' i := by
    unfold SZU
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hSZU, hM]
  simp only [Finset.sum_add_distrib] at hsum ⊢
  rw [Finset.sum_sub_distrib] at htel
  linarith

/-- The martingale energy in closure form:
`E|δM_N|² ≤ (2L + θT) max E|δXₖ|² + C_θ T max E|δYₖ|² + 3 d`. -/
theorem eMN_le_closure (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    Θ.eMN Θ'
      ≤ (2 * L + θ * ((N : ℝ) * D.τ)) * Θ.Xmax Θ' + Cθ L θ * ((N : ℝ) * D.τ) * Θ.Ymax Θ'
        + 3 * Θ.dataSq Θ' pert := by
  have hCθ := Cθ_nonneg hL hθ
  have h := Θ.coercive_sum hΘ h' hL hLip hθ
  have hsum : ∑ i : Fin N, (((L + 1) / θ + 1 + θ) * D.τ * Θ.eY Θ' i.castSucc
        + θ * D.τ * Θ.eX Θ' i.castSucc + D.τ * pert.pφ i)
      = Cθ L θ * Θ.SY Θ' + θ * Θ.SX Θ' + pert.Pφ := by
    unfold SY SX HVecPert.Pφ Cθ
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at h
  have hZU : 0 ≤ (1 - θ) * Θ.SZU Θ' := mul_nonneg (by linarith) (Θ.SZU_nonneg Θ')
  have e1 := Θ.eY_last_le hΘ h' hLip
  have e2 := mul_le_mul_of_nonneg_left (Θ.le_Xmax Θ' (Fin.last N))
    (by linarith : (0 : ℝ) ≤ 2 * L)
  have e3 := mul_le_mul_of_nonneg_left (Θ.SY_le Θ') hCθ
  have e4 := mul_le_mul_of_nonneg_left (Θ.SX_le Θ') hθ.le
  have e5 := pert.Pφ_le.trans (Θ.normSq_le_dataSq Θ' pert)
  have e6 := Θ.pζ_le_dataSq Θ' pert
  linarith

/-- The summed coercive bound in the closure form of the `(α, β₂)`-branch:
`(1 − θ) ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|²
  ≤ 2L E|δX_N|² + θ ∑ τ E|δXᵢ|² + C_θ T max E|δYₖ|² + 3 d`. -/
theorem coercive_sum_closure (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) (hθ : 0 < θ) :
    (1 - θ) * Θ.SZU Θ' + Θ.eMN Θ'
      ≤ 2 * L * Θ.eX Θ' (Fin.last N) + θ * Θ.SX Θ'
        + Cθ L θ * ((N : ℝ) * D.τ) * Θ.Ymax Θ' + 3 * Θ.dataSq Θ' pert := by
  have hCθ := Cθ_nonneg hL hθ
  have h := Θ.coercive_sum hΘ h' hL hLip hθ
  have hsum : ∑ i : Fin N, (((L + 1) / θ + 1 + θ) * D.τ * Θ.eY Θ' i.castSucc
        + θ * D.τ * Θ.eX Θ' i.castSucc + D.τ * pert.pφ i)
      = Cθ L θ * Θ.SY Θ' + θ * Θ.SX Θ' + pert.Pφ := by
    unfold SY SX HVecPert.Pφ Cθ
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at h
  have e1 := Θ.eY_last_le hΘ h' hLip
  have e3 := mul_le_mul_of_nonneg_left (Θ.SY_le Θ') hCθ
  have e5 := pert.Pφ_le.trans (Θ.normSq_le_dataSq Θ' pert)
  have e6 := Θ.pζ_le_dataSq Θ' pert
  linarith

end HVecTuple

end APosteriori.CoupledFBSDEJ
