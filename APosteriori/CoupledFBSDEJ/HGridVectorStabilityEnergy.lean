/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridVectorStabilityMixing

/-!
# The mixed `G`-energy identity of the vector model with Hilbert-valued integrands

For an exact vector tuple `Θ` and a perturbed vector tuple `Θ'` with integrands in a real inner
product space `H`, the one-step identity of the mixed pairing
`⟨GδXᵢ, δYᵢ⟩ = ∑_c ⟨(GδXᵢ)_c, δY_{c,i}⟩` is the scalar one on each mixed tuple — the backward
coordinate `c` with the forward half `(G X)_c` and the forward defects `(G χ)_c, (G γ)_c` —
summed over `c`:
`E⟨GδX_{i+1}, δY_{i+1}⟩ − E⟨GδXᵢ, δYᵢ⟩ = τ Bᵢ − τ Πᵢ + Rᵢ`. Summing over the grid, the terminal
and interior `G`-monotonicity of Assumption 2.5 bound the `G`-weighted energy by the boundary
pairings, the perturbation pairings and the remainders (A.4). Young's inequality, the
operator-norm bound `∑_c ‖(Gv)_c‖² ≤ g² ∑ₐ ‖vₐ‖²` for any `g ≥ ‖G‖`, and the Lipschitz bounds on
the coefficient differences turn this into (A.5),

`E_G ≤ (g² + 1) ((ε + 2Lτ) S + τ P + ε (max E|δYₖ|² + max E|δXₖ|²) + (4ε)⁻¹ (E|δX₀|² + E|ζ|² + P))`,

with `S` the total error and `P` the perturbation norm; on the right-hand side the coupling
matrix enters only through the factor `g² + 1`.

## Main statements

* `HVecTuple.mixed_energy_sum` — the telescoped one-step identities, summed over the backward
  coordinates.
* `HVecTuple.energyG_le` — the energy bound (A.4).
* `HVecTuple.sum_abs_Ppert_le`, `HVecTuple.sum_abs_Rrem_le` — the perturbation pairings and the
  remainders at a node.
* `HVecTuple.energyG_le_young` — the energy bound after the Young estimates (A.5).
* `HVecTuple.energyG_le_closure` — (A.5) in the form entering the closure.
-/

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ} (Θ : HVecTuple D n m) {Θ' : HVecTuple D n m}
  {pert : HVecPert D n m} (G : Matrix (Fin m) (Fin n) ℝ)

/-! ### The mixed energy identity and (A.4) -/

section Energy

/-- The telescoped one-step expansions of the mixed energies, summed over the backward
coordinates: `E⟨GδX_N, δY_N⟩ − E⟨GδX₀, δY₀⟩ = ∑ᵢ τ Bᵢ − ∑ᵢ τ Πᵢ + ∑ᵢ Rᵢ`. -/
theorem mixed_energy_sum (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) :
    ∑ c, (inner ℝ ((Θ.mixTuple G c).dX (Θ'.mixTuple G c) (Fin.last N))
          ((Θ.mixTuple G c).dY (Θ'.mixTuple G c) (Fin.last N))
        - inner ℝ ((Θ.mixTuple G c).dX (Θ'.mixTuple G c) 0)
          ((Θ.mixTuple G c).dY (Θ'.mixTuple G c) 0))
      = ∑ i, D.τ * Θ.Bmono Θ' G i
        - ∑ i, D.τ * ∑ c, (Θ.mixTuple G c).Ppert (Θ'.mixTuple G c) (pert.mixPert G c) i
        + ∑ i, ∑ c, (Θ.mixTuple G c).Rrem (Θ'.mixTuple G c) (pert.mixPert G c) i := by
  have h := fun c => HGridTuple.mixed_energy_sum (hΘ.mixTuple G c) (h'.mixTuple G c)
  simp only [h]
  rw [Finset.sum_comm]
  unfold Bmono
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

/-- The energy bound (A.4) in the vector model:
`E_G ≤ E⟨GδX₀, δY₀⟩ + E⟨GδX_N, ζ⟩ + ∑ᵢ τ ∑_c |Π_{c,i}| + ∑ᵢ ∑_c |R_{c,i}|`. -/
theorem energyG_le (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) {α β₁ β₂ : ℝ}
    (hmono : Θ.MonotoneDiff Θ' G α β₁ β₂) :
    Θ.energyG Θ' G α β₁ β₂
      ≤ ∑ c, inner ℝ ((Θ.mixTuple G c).dX (Θ'.mixTuple G c) 0)
          ((Θ.mixTuple G c).dY (Θ'.mixTuple G c) 0)
        + ∑ c, inner ℝ ((Θ.mixTuple G c).dX (Θ'.mixTuple G c) (Fin.last N))
          ((pert.bwdPert c).ζv)
        + ∑ i, D.τ * ∑ c, |(Θ.mixTuple G c).Ppert (Θ'.mixTuple G c) (pert.mixPert G c) i|
        + ∑ i, ∑ c, |(Θ.mixTuple G c).Rrem (Θ'.mixTuple G c) (pert.mixPert G c) i| := by
  have hτ := D.τ_nonneg
  have hsum := Θ.mixed_energy_sum G hΘ h'
  have hterm : ∀ c, inner ℝ ((Θ.mixTuple G c).dX (Θ'.mixTuple G c) (Fin.last N))
        ((Θ.mixTuple G c).dY (Θ'.mixTuple G c) (Fin.last N))
      = inner ℝ ((Θ.mixTuple G c).dX (Θ'.mixTuple G c) (Fin.last N))
          ((Θ.mixTuple G c).dg (Θ'.mixTuple G c))
        - inner ℝ ((Θ.mixTuple G c).dX (Θ'.mixTuple G c) (Fin.last N))
          ((pert.bwdPert c).ζv) := fun c => by
    rw [HGridTuple.dY_last (hΘ.mixTuple G c) (h'.mixTuple G c), inner_sub_right]
    rfl
  simp only [hterm, Finset.sum_sub_distrib] at hsum
  have hint : ∑ i, D.τ * Θ.Bmono Θ' G i
      ≤ ∑ i, D.τ * (-(β₂ * Θ.eGX Θ' G i.castSucc)
        - β₁ * (Θ.eGtY Θ' G i.castSucc + Θ.eGtZU Θ' G i)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmono.interior i) hτ
  have hsplit : ∑ i, D.τ * (-(β₂ * Θ.eGX Θ' G i.castSucc)
        - β₁ * (Θ.eGtY Θ' G i.castSucc + Θ.eGtZU Θ' G i))
      = -(β₂ * ∑ i : Fin N, D.τ * Θ.eGX Θ' G i.castSucc)
        - β₁ * ∑ i : Fin N, D.τ * (Θ.eGtY Θ' G i.castSucc + Θ.eGtZU Θ' G i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hP : -(∑ i, D.τ * ∑ c, (Θ.mixTuple G c).Ppert (Θ'.mixTuple G c) (pert.mixPert G c) i)
      ≤ ∑ i, D.τ * ∑ c, |(Θ.mixTuple G c).Ppert (Θ'.mixTuple G c) (pert.mixPert G c) i| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => neg_le_abs _) hτ
  have hR : ∑ i, ∑ c, (Θ.mixTuple G c).Rrem (Θ'.mixTuple G c) (pert.mixPert G c) i
      ≤ ∑ i, ∑ c, |(Θ.mixTuple G c).Rrem (Θ'.mixTuple G c) (pert.mixPert G c) i| :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => le_abs_self _
  have hT := hmono.terminal
  unfold energyG
  linarith

end Energy

/-! ### The Young estimates (A.5) -/

section Young

variable {G} {g : ℝ} (hg : ‖GX G‖ ≤ g)

omit [IsProbabilityMeasure μ] in
/-- The error energies of the mixed tuples at a node sum to `E|GδXᵢ|² + E|δYᵢ|² + ∑_c E‖δZ_{c,i}‖²`.
-/
theorem sum_errNode_mixTuple (Θ' : HVecTuple D n m) (G : Matrix (Fin m) (Fin n) ℝ) (i : Fin N) :
    ∑ c, (Θ.mixTuple G c).errNode (Θ'.mixTuple G c) i
      = Θ.eGX Θ' G i.castSucc + Θ.eY Θ' i.castSucc + Θ.eZU Θ' i := by
  unfold HGridTuple.errNode eGX eY eZU
  simp only [Finset.sum_add_distrib]
  rfl

omit [IsProbabilityMeasure μ] in
/-- The perturbation energies of the mixed defects at a node. -/
theorem sum_node_mixPert (pert : HVecPert D n m) (G : Matrix (Fin m) (Fin n) ℝ) (i : Fin N) :
    ∑ c, (pert.mixPert G c).node i
      = ∑ c, ‖(pert.mixPert G c).χv i‖ ^ 2 + ∑ c, (pert.mixPert G c).eγ i + pert.pφ i := by
  unfold HPerturbation.node HVecPert.pφ
  simp only [Finset.sum_add_distrib]
  rfl

omit [IsProbabilityMeasure μ] in
/-- The initial pairing, Young-bounded: `E⟨GδX₀, δY₀⟩ ≤ ε E|δY₀|² + (4ε)⁻¹ E|GδX₀|²`. -/
theorem sum_inner_zero_le (Θ' : HVecTuple D n m) (G : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∑ c, inner ℝ ((Θ.mixTuple G c).dX (Θ'.mixTuple G c) 0)
        ((Θ.mixTuple G c).dY (Θ'.mixTuple G c) 0)
      ≤ ε * Θ.eY Θ' 0 + (4 * ε)⁻¹ * Θ.eGX Θ' G 0 := by
  unfold eY eGX
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [real_inner_comm, mixTuple_dY]
  exact (le_abs_self _).trans (abs_inner_le_young _ _ hε)

omit [IsProbabilityMeasure μ] in
/-- The terminal defect pairing, Young-bounded: `E⟨GδX_N, ζ⟩ ≤ ε E|GδX_N|² + (4ε)⁻¹ E|ζ|²`. -/
theorem sum_inner_last_le (Θ' : HVecTuple D n m) (pert : HVecPert D n m)
    (G : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∑ c, inner ℝ ((Θ.mixTuple G c).dX (Θ'.mixTuple G c) (Fin.last N)) ((pert.bwdPert c).ζv)
      ≤ ε * Θ.eGX Θ' G (Fin.last N) + (4 * ε)⁻¹ * pert.pζ := by
  unfold eGX HVecPert.pζ
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => (le_abs_self _).trans (abs_inner_le_young _ _ hε)

include hg

omit [IsProbabilityMeasure μ] in
/-- The perturbation pairings of the mixed tuples at a node, Young-bounded through the vector
energies with the factor `g² + 1`, `g ≥ ‖G‖`. -/
theorem sum_abs_Ppert_le (Θ' : HVecTuple D n m) (pert : HVecPert D n m) {ε : ℝ} (hε : 0 < ε)
    (i : Fin N) :
    ∑ c, |(Θ.mixTuple G c).Ppert (Θ'.mixTuple G c) (pert.mixPert G c) i|
      ≤ (g ^ 2 + 1) * (ε * Θ.errNode Θ' i + (4 * ε)⁻¹ * pert.pnode i) := by
  have h1 : ∑ c, |(Θ.mixTuple G c).Ppert (Θ'.mixTuple G c) (pert.mixPert G c) i|
      ≤ ∑ c, (ε * (Θ.mixTuple G c).errNode (Θ'.mixTuple G c) i
        + (4 * ε)⁻¹ * (pert.mixPert G c).node i) :=
    Finset.sum_le_sum fun c _ => HGridTuple.abs_Ppert_le hε i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_errNode_mixTuple,
    sum_node_mixPert] at h1
  have hg2 : 0 ≤ g ^ 2 := sq_nonneg g
  have hε4 : 0 ≤ (4 * ε)⁻¹ := by positivity
  have e1 := mul_le_mul_of_nonneg_left (Θ.eGX_le Θ' hg i.castSucc) hε.le
  have e2 := mul_le_mul_of_nonneg_left (pert.sum_norm_mixPert_χv_sq_le hg i) hε4
  have e3 := mul_le_mul_of_nonneg_left (pert.sum_mixPert_eγ_le hg i) hε4
  have p1 := mul_nonneg hε.le (Θ.eX_nonneg Θ' i.castSucc)
  have p2 := mul_nonneg hg2 (mul_nonneg hε.le (Θ.eY_nonneg Θ' i.castSucc))
  have p3 := mul_nonneg hg2 (mul_nonneg hε.le (Θ.eZU_nonneg Θ' i))
  have p4 := mul_nonneg hε4 (pert.pχ_nonneg i)
  have p5 := mul_nonneg hε4 (pert.pγ_nonneg i)
  have p6 := mul_nonneg hg2 (mul_nonneg hε4 (pert.pφ_nonneg i))
  unfold errNode HVecPert.pnode
  linarith

omit [IsProbabilityMeasure μ] in
/-- The remainders of the mixed tuples at a node, through the vector Lipschitz bounds and the
factor `g² + 1`, `g ≥ ‖G‖`. -/
theorem sum_abs_Rrem_le (Θ' : HVecTuple D n m) (pert : HVecPert D n m) {L : ℝ} (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) (i : Fin N) :
    ∑ c, |(Θ.mixTuple G c).Rrem (Θ'.mixTuple G c) (pert.mixPert G c) i|
      ≤ D.τ ^ 2 * ((g ^ 2 + 1) * (L * Θ.errNode Θ' i + pert.pnode i)) := by
  have h1 : ∑ c, |(Θ.mixTuple G c).Rrem (Θ'.mixTuple G c) (pert.mixPert G c) i|
      ≤ ∑ c, D.τ ^ 2 * (‖(Θ.mixTuple G c).db (Θ'.mixTuple G c) i‖ ^ 2
        + ‖(pert.mixPert G c).χv i‖ ^ 2 + ‖(Θ.mixTuple G c).df (Θ'.mixTuple G c) i‖ ^ 2
        + ‖(pert.mixPert G c).φv i‖ ^ 2) :=
    Finset.sum_le_sum fun c _ => HGridTuple.abs_Rrem_le_raw i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    at h1
  simp only [mixTuple_df, HVecPert.mixPert_φv] at h1
  have hpφ : ∑ c, ‖(pert.bwdPert c).φv i‖ ^ 2 = pert.pφ i := rfl
  rw [hpφ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hg2 : 0 ≤ g ^ 2 := sq_nonneg g
  have hn := Θ.errNode_nonneg Θ' i
  have e1 := Θ.sum_norm_mixTuple_db_sq_le Θ' hg i
  have e2 := mul_le_mul_of_nonneg_left (hLip.b i) hg2
  have e3 := pert.sum_norm_mixPert_χv_sq_le hg i
  have e4 := hLip.f i
  have p1 := mul_nonneg hL hn
  have p2 := pert.pχ_nonneg i
  have p3 := pert.pγ_nonneg i
  have p4 := mul_nonneg hg2 (pert.pγ_nonneg i)
  have p5 := mul_nonneg hg2 (pert.pφ_nonneg i)
  unfold HVecPert.pnode
  linarith

/-- The energy bound after the Young estimates (A.5), with the factor `g² + 1`, `g ≥ ‖G‖`:
`E_G ≤ (g² + 1) ((ε + 2Lτ) S + τ P + ε (max E|δYₖ|² + max E|δXₖ|²) + (4ε)⁻¹ d)` with
`d = E|δX₀|² + E|ζ|² + P`. -/
theorem energyG_le_young (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) {α β₁ β₂ : ℝ}
    (hmono : Θ.MonotoneDiff Θ' G α β₁ β₂) {L : ℝ} (hL : 0 ≤ L) (hLip : Θ.LipschitzDiff Θ' L)
    {ε : ℝ} (hε : 0 < ε) :
    Θ.energyG Θ' G α β₁ β₂
      ≤ (g ^ 2 + 1) * ((ε + 2 * L * D.τ) * Θ.errSum Θ' + D.τ * pert.normSq
        + ε * (Θ.Ymax Θ' + Θ.Xmax Θ') + (4 * ε)⁻¹ * Θ.dataSq Θ' pert) := by
  have hτ := D.τ_nonneg
  have hg2 : 0 ≤ g ^ 2 := sq_nonneg g
  have hε4 : 0 ≤ (4 * ε)⁻¹ := by positivity
  have h4 := Θ.energyG_le G hΘ h' hmono
  have hP : ∑ i : Fin N, D.τ
        * ∑ c, |(Θ.mixTuple G c).Ppert (Θ'.mixTuple G c) (pert.mixPert G c) i|
      ≤ (g ^ 2 + 1) * (ε * Θ.errSum Θ' + (4 * ε)⁻¹ * pert.normSq) := by
    have h1 : ∑ i : Fin N, D.τ
          * ∑ c, |(Θ.mixTuple G c).Ppert (Θ'.mixTuple G c) (pert.mixPert G c) i|
        ≤ ∑ i : Fin N, D.τ * ((g ^ 2 + 1)
          * (ε * Θ.errNode Θ' i + (4 * ε)⁻¹ * pert.pnode i)) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Θ.sum_abs_Ppert_le hg Θ' pert hε i) hτ
    refine h1.trans (le_of_eq ?_)
    unfold errSum HVecPert.normSq
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hR : ∑ i : Fin N, ∑ c, |(Θ.mixTuple G c).Rrem (Θ'.mixTuple G c) (pert.mixPert G c) i|
      ≤ (g ^ 2 + 1) * (L * D.τ * Θ.errSum Θ' + D.τ * pert.normSq) := by
    have h1 : ∑ i : Fin N, ∑ c, |(Θ.mixTuple G c).Rrem (Θ'.mixTuple G c) (pert.mixPert G c) i|
        ≤ ∑ i : Fin N, D.τ ^ 2 * ((g ^ 2 + 1) * (L * Θ.errNode Θ' i + pert.pnode i)) :=
      Finset.sum_le_sum fun i _ => Θ.sum_abs_Rrem_le hg Θ' pert hL hLip i
    refine h1.trans (le_of_eq ?_)
    unfold errSum HVecPert.normSq
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 := Θ.sum_inner_zero_le Θ' G hε
  have hN := Θ.sum_inner_last_le Θ' pert G hε
  have e1 := mul_le_mul_of_nonneg_left (Θ.eGX_le Θ' hg 0) hε4
  have e2 := mul_le_mul_of_nonneg_left (Θ.eGX_le Θ' hg (Fin.last N)) hε.le
  have e3 := mul_le_mul_of_nonneg_left (Θ.le_Ymax Θ' 0) hε.le
  have e4 := mul_le_mul_of_nonneg_left (Θ.le_Xmax Θ' (Fin.last N)) (mul_nonneg hε.le hg2)
  have p1 := mul_nonneg (mul_nonneg hg2 hε.le) (Θ.Ymax_nonneg Θ')
  have p2 := mul_nonneg hε.le (Θ.Xmax_nonneg Θ')
  have p3 := mul_nonneg hε4 (Θ.eX_nonneg Θ' 0)
  have p4 := mul_nonneg (mul_nonneg hg2 hε4) pert.pζ_nonneg
  have p5 := mul_nonneg (mul_nonneg (mul_nonneg hg2 hL) hτ) (Θ.errSum_nonneg Θ')
  have p6 := mul_nonneg (mul_nonneg hL hτ) (Θ.errSum_nonneg Θ')
  have hd : Θ.dataSq Θ' pert = Θ.eX Θ' 0 + pert.pζ + pert.normSq := rfl
  rw [hd]
  linarith

/-- The weighted energy in closure form, with the factor `g² + 1`, `g ≥ ‖G‖`:
`E_G ≤ (g² + 1) (c₁ X + c₂ (∑ τ E|δYᵢ|² + ∑ τ ∑_c E‖δZ_{c,i}‖²) + ε Y + c₄ d)` with
`X = max E|δXₖ|²`, `Y = max E|δYₖ|²`, `c₁ = (ε + 2Lτ) T + ε`, `c₂ = ε + 2Lτ`, `c₄ = τ + (4ε)⁻¹`. -/
theorem energyG_le_closure (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) {α β₁ β₂ : ℝ}
    (hmono : Θ.MonotoneDiff Θ' G α β₁ β₂) {L : ℝ} (hL : 0 ≤ L) (hLip : Θ.LipschitzDiff Θ' L)
    {ε : ℝ} (hε : 0 < ε) :
    Θ.energyG Θ' G α β₁ β₂
      ≤ (g ^ 2 + 1) * (stabc₁ D.τ ((N : ℝ) * D.τ) L ε * Θ.Xmax Θ'
        + stabc₂ D.τ L ε * (Θ.SY Θ' + Θ.SZU Θ') + ε * Θ.Ymax Θ'
        + stabc₄ D.τ ε * Θ.dataSq Θ' pert) := by
  have hτ := D.τ_nonneg
  have hg1 : 0 ≤ g ^ 2 + 1 := by positivity
  have h := Θ.energyG_le_young hg hΘ h' hmono hL hLip hε
  rw [Θ.errSum_eq Θ'] at h
  have hc : 0 ≤ ε + 2 * L * D.τ := by positivity
  have h1 : (ε + 2 * L * D.τ) * (Θ.SX Θ' + Θ.SY Θ' + Θ.SZU Θ')
      ≤ (ε + 2 * L * D.τ) * ((N : ℝ) * D.τ * Θ.Xmax Θ' + (Θ.SY Θ' + Θ.SZU Θ')) :=
    mul_le_mul_of_nonneg_left (by linarith [Θ.SX_le Θ']) hc
  have h4 := mul_le_mul_of_nonneg_left (Θ.normSq_le_dataSq Θ' pert) hτ
  have hQ : (ε + 2 * L * D.τ) * (Θ.SX Θ' + Θ.SY Θ' + Θ.SZU Θ') + D.τ * pert.normSq
        + ε * (Θ.Ymax Θ' + Θ.Xmax Θ') + (4 * ε)⁻¹ * Θ.dataSq Θ' pert
      ≤ stabc₁ D.τ ((N : ℝ) * D.τ) L ε * Θ.Xmax Θ'
        + stabc₂ D.τ L ε * (Θ.SY Θ' + Θ.SZU Θ') + ε * Θ.Ymax Θ'
        + stabc₄ D.τ ε * Θ.dataSq Θ' pert := by
    unfold stabc₁ stabc₂ stabc₄
    linarith
  exact h.trans (mul_le_mul_of_nonneg_left hQ hg1)

end Young

end HVecTuple

end APosteriori.CoupledFBSDEJ
