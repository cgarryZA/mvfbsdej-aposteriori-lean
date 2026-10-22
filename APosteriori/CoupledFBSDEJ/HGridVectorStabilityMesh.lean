/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridVectorStabilityClosure
import APosteriori.CoupledFBSDEJ.DecoupledCalibration

/-!
# Coefficient-perturbation stability below a mesh threshold

Proposition 3.5 with a mesh threshold: there are `τ_stab > 0` and a constant `C_stab`, depending
only on `L, T, ‖G‖, c_G, α, β₁, β₂` and the rank case, such that, under the Lipschitz and
monotonicity bounds on the coefficient differences along the two tuples, on every grid of horizon
`N τ ≤ T` and mesh `τ ≤ τ_stab` the stability estimate holds with constant `C_stab`.

The free parameters of the closure are fixed as functions of these quantities. The Young split
is `θ = 1/2`; for `τ ≤ 1` and `N τ ≤ T` the Grönwall amplifications are bounded by
`K_F = exp(6 (1 + L) T)` and `K_B = exp(2 C_{1/2} T)`, `C_{1/2} = 2 (L + 1) + 3/2`; the closure
quantity is at most `(ε + 2Lτ) M` for a constant `M = M(L, T)` (Case A) or `M = M(L, T, a, b)`
(Case B), so `ε = β / (4M)` and `τ ≤ β / (8 (L + 1) M)` make it at most `β/2`; and the stability
constant, monotone in `τ` and `N τ`, is bounded by its value at `τ = 1` and horizon `T`. On
Case A the effective coercivity is `β = β₁ / (c_G (g² + 1))`; on Case B the effective constants
are `a = c_G (g² + 1) α⁻¹` and `b = c_G (g² + 1) β₂⁻¹`, and `β = 1`; here `g ≥ ‖G‖`, and `g = ‖G‖`,
`c_G = s_min(G)⁻²` for `G` of full rank.

## Main definitions

* `stabKF`, `stabKB` — the Grönwall amplifications.
* `stabMκ`, `stabε`, `meshStab`, `constStab` — the constants of Case A.
* `stabMκB`, `stabεB`, `meshStabB`, `constStabB` — the constants of Case B.

## Main statements

* `stabConst_mono`, `stabConstB_mono` — the stability constants are monotone in the mesh and the
  horizon.
* `meshStab_pos`, `meshStabB_pos` — the mesh thresholds are positive.
* `HVecTuple.stability_mesh`, `HVecTuple.stabilityB_mesh` — Proposition 3.5 below the mesh
  threshold, on the two branches.
* `HVecTuple.stability_mesh_of_rank`, `HVecTuple.stabilityB_mesh_of_rank` — the two branches for
  `G` of full rank.
-/

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

/-! ### The Grönwall amplifications -/

section Gronwall

/-- The forward Grönwall amplification `K_F = exp(6 (1 + L) T)`. -/
noncomputable def stabKF (L T : ℝ) : ℝ := Real.exp (6 * (1 + L) * T)

/-- The backward Grönwall amplification `K_B = exp(2 C_{1/2} T)`. -/
noncomputable def stabKB (L T : ℝ) : ℝ := Real.exp (2 * Cθ L (1 / 2) * T)

variable {L T τ : ℝ} {N : ℕ}

theorem stabKF_nonneg : 0 ≤ stabKF L T := (Real.exp_pos _).le

theorem stabKB_nonneg : 0 ≤ stabKB L T := (Real.exp_pos _).le

/-- `(1 + C_F τ)^N ≤ K_F` for `τ ≤ 1` and `N τ ≤ T`. -/
theorem pow_le_stabKF (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hT : (N : ℝ) * τ ≤ T) :
    (1 + CF τ L * τ) ^ N ≤ stabKF L T := by
  have hCF : 0 ≤ CF τ L := by unfold CF; positivity
  have hCF6 : CF τ L ≤ 6 * (1 + L) := by unfold CF; nlinarith
  refine (pow_one_add_le_exp_mul (mul_nonneg hCF hτ) N).trans (Real.exp_le_exp.mpr ?_)
  have hNτ : 0 ≤ (N : ℝ) * τ := by positivity
  calc (N : ℝ) * (CF τ L * τ) = CF τ L * ((N : ℝ) * τ) := by ring
    _ ≤ 6 * (1 + L) * T := mul_le_mul hCF6 hT hNτ (by positivity)

/-- `(1 + 2 C_{1/2} τ)^N ≤ K_B` for `N τ ≤ T`. -/
theorem pow_le_stabKB (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hT : (N : ℝ) * τ ≤ T) :
    (1 + 2 * Cθ L (1 / 2) * τ) ^ N ≤ stabKB L T := by
  have hC : 0 ≤ Cθ L (1 / 2) := Cθ_nonneg hL (by norm_num)
  refine (pow_one_add_le_exp_mul (by positivity) N).trans (Real.exp_le_exp.mpr ?_)
  calc (N : ℝ) * (2 * Cθ L (1 / 2) * τ) = 2 * Cθ L (1 / 2) * ((N : ℝ) * τ) := by ring
    _ ≤ 2 * Cθ L (1 / 2) * T := mul_le_mul_of_nonneg_left hT (by positivity)

/-- The mesh smallness `C_{1/2} τ ≤ 1/2` for `τ ≤ 1 / (2 C_{1/2})`. -/
theorem Cθ_half_mul_le (hL : 0 ≤ L) (hτ : τ ≤ 1 / (2 * Cθ L (1 / 2))) :
    Cθ L (1 / 2) * τ ≤ 1 / 2 := by
  have hC : 0 < Cθ L (1 / 2) := by unfold Cθ; positivity
  rw [le_div_iff₀ (by positivity)] at hτ
  linarith

end Gronwall

/-! ### Monotonicity of the stability constants -/

section Mono

variable {τ τ' T T' L θ ε KF KB : ℝ}

/-- The stability constant of Case A is monotone in the mesh and the horizon. -/
theorem stabConst_mono {β : ℝ} (hτ : 0 ≤ τ) (hττ : τ ≤ τ') (hT : 0 ≤ T) (hTT : T ≤ T')
    (hL : 0 ≤ L) (hθ : 0 < θ) (hε : 0 < ε) (hKF : 0 ≤ KF) (hKB : 0 ≤ KB) (hβ : 0 < β) :
    stabConst τ T L θ ε KF KB β ≤ stabConst τ' T' L θ ε KF KB β := by
  have hτ' : 0 ≤ τ' := hτ.trans hττ
  have hT' : 0 ≤ T' := hT.trans hTT
  simp only [stabConst, stabcX, stabcY, stabCd, stabA₃, stabB₃, stabA₄, stabB₄, stabc₁, stabc₄,
    CF, Cθ]
  gcongr

/-- The stability constant of Case B is monotone in the mesh and the horizon. -/
theorem stabConstB_mono {a b : ℝ} (hτ : 0 ≤ τ) (hττ : τ ≤ τ') (hT : 0 ≤ T) (hTT : T ≤ T')
    (hL : 0 ≤ L) (hθ : 0 < θ) (hε : 0 < ε) (hKF : 0 ≤ KF) (hKB : 0 ≤ KB) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    stabConstB τ T L θ ε KF KB a b ≤ stabConstB τ' T' L θ ε KF KB a b := by
  have hτ' : 0 ≤ τ' := hτ.trans hττ
  have hT' : 0 ≤ T' := hT.trans hTT
  simp only [stabConstB, stabCdB, stabBaX, stabBaY, stabBaV, stabBaM, stabBaW, stabBbX, stabBbY,
    stabBbV, stabBbM, stabBbW, stabA₃, stabB₃, stabc₁, stabc₂, stabc₄, CF, Cθ]
  gcongr

end Mono

/-! ### The constants of Case A -/

section CaseA

/-- The closure constant of Case A, `M = (T + 1) A₃ + 1 + A₄ A₃` with `A₃ = K_F C_F` at `τ = 1`
and `A₄ = K_B (2L + C_{1/2} T)`. -/
noncomputable def stabMκ (L T : ℝ) : ℝ :=
  (T + 1) * stabA₃ 1 L (stabKF L T) + 1
    + stabA₄ T L (1 / 2) (stabKB L T) * stabA₃ 1 L (stabKF L T)

/-- The Young parameter of Case A, `ε = β / (4M)`. -/
noncomputable def stabε (L T β : ℝ) : ℝ := β / (4 * stabMκ L T)

/-- The mesh threshold of Case A, `τ_stab = min(1, 1 / (2 C_{1/2}), β / (8 (L + 1) M))`. -/
noncomputable def meshStab (L T β : ℝ) : ℝ :=
  min 1 (min (1 / (2 * Cθ L (1 / 2))) (β / (8 * (L + 1) * stabMκ L T)))

/-- The stability constant of Case A below the mesh threshold. -/
noncomputable def constStab (L T β : ℝ) : ℝ :=
  stabConst 1 T L (1 / 2) (stabε L T β) (stabKF L T) (stabKB L T) β

variable {L T β τ T' ε : ℝ}

theorem stabMκ_pos (hL : 0 ≤ L) (hT : 0 ≤ T) : 0 < stabMκ L T := by
  have h3 := stabA₃_nonneg (τ := 1) (by norm_num) hL (stabKF_nonneg (L := L) (T := T))
  have h4 : 0 ≤ stabA₄ T L (1 / 2) (stabKB L T) := by
    unfold stabA₄; have := Cθ_nonneg hL (by norm_num : (0 : ℝ) < 1 / 2)
    exact mul_nonneg stabKB_nonneg (by positivity)
  unfold stabMκ
  positivity

theorem stabε_pos (hL : 0 ≤ L) (hT : 0 ≤ T) (hβ : 0 < β) : 0 < stabε L T β := by
  have := stabMκ_pos hL hT; unfold stabε; positivity

/-- The stability threshold is positive. -/
theorem meshStab_pos (hL : 0 ≤ L) (hT : 0 ≤ T) (hβ : 0 < β) : 0 < meshStab L T β := by
  have hM := stabMκ_pos hL hT
  have hC : 0 < Cθ L (1 / 2) := by unfold Cθ; positivity
  unfold meshStab
  exact lt_min one_pos (lt_min (by positivity) (by positivity))

/-- The closure quantity of Case A is at most `(ε + 2Lτ) M` for `τ ≤ 1` and horizon `T' ≤ T`. -/
theorem stabκ_le (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hT' : 0 ≤ T') (hTT : T' ≤ T)
    (hε : 0 < ε) :
    stabκ τ T' L (1 / 2) ε (stabKF L T) (stabKB L T) ≤ (ε + 2 * L * τ) * stabMκ L T := by
  have hKF := stabKF_nonneg (L := L) (T := T)
  have hKB := stabKB_nonneg (L := L) (T := T)
  have hA3 : stabA₃ τ L (stabKF L T) ≤ stabA₃ 1 L (stabKF L T) := by
    unfold stabA₃ CF; gcongr
  have hA4 : stabA₄ T' L (1 / 2) (stabKB L T) ≤ stabA₄ T L (1 / 2) (stabKB L T) := by
    unfold stabA₄ Cθ; gcongr
  have hA3τ := stabA₃_nonneg hτ hL hKF
  have hA4T' : 0 ≤ stabA₄ T' L (1 / 2) (stabKB L T) := by
    unfold stabA₄ Cθ; positivity
  have hLτ : 0 ≤ 2 * L * τ := by positivity
  have hδ : 0 ≤ ε + 2 * L * τ := by positivity
  have t1 : (ε + 2 * L * τ) * T' + ε ≤ (ε + 2 * L * τ) * (T + 1) := by
    have := mul_le_mul_of_nonneg_left hTT hδ
    nlinarith
  have t2 := mul_le_mul t1 hA3 hA3τ (mul_nonneg hδ (by linarith))
  have t3 : ε * stabA₄ T' L (1 / 2) (stabKB L T) * stabA₃ τ L (stabKF L T)
      ≤ (ε + 2 * L * τ) * stabA₄ T L (1 / 2) (stabKB L T) * stabA₃ 1 L (stabKF L T) :=
    mul_le_mul (mul_le_mul (by linarith) hA4 hA4T' hδ) hA3 hA3τ
      (mul_nonneg hδ (hA4T'.trans hA4))
  unfold stabκ stabc₁ stabc₂ stabMκ
  nlinarith [t2, t3]

/-- The closure smallness of Case A below the mesh threshold. -/
theorem stabκ_le_of_mesh (hL : 0 ≤ L) (hT' : 0 ≤ T') (hTT : T' ≤ T) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hτs : τ ≤ meshStab L T β) :
    stabκ τ T' L (1 / 2) (stabε L T β) (stabKF L T) (stabKB L T) ≤ β / 2 := by
  have hT := hT'.trans hTT
  have hM := stabMκ_pos hL hT
  have hτ1 : τ ≤ 1 := hτs.trans (min_le_left _ _)
  have hτ3 : τ ≤ β / (8 * (L + 1) * stabMκ L T) :=
    hτs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h := stabκ_le hL hτ hτ1 hT' hTT (stabε_pos hL hT hβ)
  have e1 : stabε L T β * stabMκ L T = β / 4 := by unfold stabε; field_simp
  have e2 : τ * (8 * (L + 1) * stabMκ L T) ≤ β := by
    rwa [le_div_iff₀ (by positivity)] at hτ3
  have e3 : 0 ≤ τ * stabMκ L T := mul_nonneg hτ hM.le
  have e4 : 2 * L * τ * stabMκ L T ≤ β / 4 := by nlinarith
  nlinarith [e1, e4]

end CaseA

/-! ### The constants of Case B -/

section CaseB

/-- The closure constant of Case B, `M = (T + 1) a_X + a_W + a_Y + 1` at `τ = 1`, `θ = 1/2`. -/
noncomputable def stabMκB (L T a b : ℝ) : ℝ :=
  (T + 1) * stabBaX 1 T L (1 / 2) (stabKF L T) (stabKB L T) a b
    + stabBaW T L (1 / 2) (stabKB L T) a b + stabBaY L (1 / 2) (stabKB L T) a b + 1

/-- The Young parameter of Case B, `ε = 1 / (4M)`. -/
noncomputable def stabεB (L T a b : ℝ) : ℝ := 1 / (4 * stabMκB L T a b)

/-- The mesh threshold of Case B, `τ_stab = min(1, 1 / (2 C_{1/2}), 1 / (8 (L + 1) M))`. -/
noncomputable def meshStabB (L T a b : ℝ) : ℝ :=
  min 1 (min (1 / (2 * Cθ L (1 / 2))) (1 / (8 * (L + 1) * stabMκB L T a b)))

/-- The stability constant of Case B below the mesh threshold. -/
noncomputable def constStabB (L T a b : ℝ) : ℝ :=
  stabConstB 1 T L (1 / 2) (stabεB L T a b) (stabKF L T) (stabKB L T) a b

variable {L T a b τ T' ε : ℝ}

theorem stabMκB_pos (hL : 0 ≤ L) (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < stabMκB L T a b := by
  have hθ : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 := stabBaX_nonneg (τ := 1) (by norm_num) hT hL hθ (stabKF_nonneg (L := L) (T := T))
    (stabKB_nonneg (L := L) (T := T)) ha hb
  have h2 := stabBaW_nonneg hT hL hθ (stabKB_nonneg (L := L) (T := T)) ha hb
  have h3 := stabBaY_nonneg hL hθ (stabKB_nonneg (L := L) (T := T)) ha hb
  unfold stabMκB
  positivity

theorem stabεB_pos (hL : 0 ≤ L) (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < stabεB L T a b := by
  have := stabMκB_pos hL hT ha hb; unfold stabεB; positivity

/-- The stability threshold on the `(α, β₂)`-branch is positive. -/
theorem meshStabB_pos (hL : 0 ≤ L) (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < meshStabB L T a b := by
  have hM := stabMκB_pos hL hT ha hb
  have hC : 0 < Cθ L (1 / 2) := by unfold Cθ; positivity
  unfold meshStabB
  exact lt_min one_pos (lt_min (by positivity) (by positivity))

/-- The closure quantity of Case B is at most `(ε + 2Lτ) M` for `τ ≤ 1` and horizon `T' ≤ T`. -/
theorem stabκB_le (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hT' : 0 ≤ T') (hTT : T' ≤ T)
    (hε : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    stabκB τ T' L (1 / 2) ε (stabKF L T) (stabKB L T) a b ≤ (ε + 2 * L * τ) * stabMκB L T a b := by
  have hθ : (0 : ℝ) < 1 / 2 := by norm_num
  have hT := hT'.trans hTT
  have hKF := stabKF_nonneg (L := L) (T := T)
  have hKB := stabKB_nonneg (L := L) (T := T)
  have hX : stabBaX τ T' L (1 / 2) (stabKF L T) (stabKB L T) a b
      ≤ stabBaX 1 T L (1 / 2) (stabKF L T) (stabKB L T) a b := by
    simp only [stabBaX, stabBaW, stabBaV, stabBaY, stabA₃, CF, Cθ]; gcongr
  have hW : stabBaW T' L (1 / 2) (stabKB L T) a b ≤ stabBaW T L (1 / 2) (stabKB L T) a b := by
    simp only [stabBaW, stabBaV, stabBaY, Cθ]; gcongr
  have hX0 := stabBaX_nonneg hτ hT' hL hθ hKF hKB ha hb
  have hW0 := stabBaW_nonneg hT' hL hθ hKB ha hb
  have hY0 := stabBaY_nonneg hL hθ hKB ha hb
  have hLτ : 0 ≤ 2 * L * τ := by positivity
  have hδ : 0 ≤ ε + 2 * L * τ := by positivity
  have t1 : (ε + 2 * L * τ) * T' + ε ≤ (ε + 2 * L * τ) * (T + 1) := by
    have := mul_le_mul_of_nonneg_left hTT hδ
    nlinarith
  have t2 := mul_le_mul t1 hX hX0 (mul_nonneg hδ (by linarith))
  have t3 := mul_le_mul_of_nonneg_left hW hδ
  have t4 : ε * stabBaY L (1 / 2) (stabKB L T) a b
      ≤ (ε + 2 * L * τ) * stabBaY L (1 / 2) (stabKB L T) a b :=
    mul_le_mul_of_nonneg_right (by linarith) hY0
  unfold stabκB stabc₁ stabc₂ stabMκB
  nlinarith [t2, t3, t4]

/-- The closure smallness of Case B below the mesh threshold. -/
theorem stabκB_le_of_mesh (hL : 0 ≤ L) (hT' : 0 ≤ T') (hTT : T' ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hτ : 0 ≤ τ) (hτs : τ ≤ meshStabB L T a b) :
    stabκB τ T' L (1 / 2) (stabεB L T a b) (stabKF L T) (stabKB L T) a b ≤ 1 / 2 := by
  have hT := hT'.trans hTT
  have hM := stabMκB_pos hL hT ha hb
  have hτ1 : τ ≤ 1 := hτs.trans (min_le_left _ _)
  have hτ3 : τ ≤ 1 / (8 * (L + 1) * stabMκB L T a b) :=
    hτs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h := stabκB_le hL hτ hτ1 hT' hTT (stabεB_pos hL hT ha hb) ha hb
  have e1 : stabεB L T a b * stabMκB L T a b = 1 / 4 := by unfold stabεB; field_simp
  have e2 : τ * (8 * (L + 1) * stabMκB L T a b) ≤ 1 := by
    rwa [le_div_iff₀ (by positivity)] at hτ3
  have e3 : 0 ≤ τ * stabMκB L T a b := mul_nonneg hτ hM.le
  have e4 : 2 * L * τ * stabMκB L T a b ≤ 1 / 4 := by nlinarith
  nlinarith [e1, e4]

end CaseB

/-! ### Proposition 3.5 below the mesh threshold -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ} {Θ Θ' : HVecTuple D n m} {pert : HVecPert D n m}
  {G : Matrix (Fin m) (Fin n) ℝ}

/-- Coefficient-perturbation stability of the vector model with `H`-valued integrands below the
mesh threshold (Proposition 3.5, Case A: `n ≥ m`, `β₁ > 0`, `|v|² ≤ c_G |Gᵀv|²`): on a grid of
horizon `N τ ≤ T` and mesh `τ ≤ τ_stab(L, T, β)`, with `β = β₁ / (c_G (g² + 1))` and `g ≥ ‖G‖`,
`max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|²
  ≤ C_stab(L, T, β) (E|δX₀|² + E|ζ|² + P)`. -/
theorem stability_mesh (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) {L : ℝ} (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) {g : ℝ} (hg : ‖GX G‖ ≤ g) {cG : ℝ} (hcG : 0 < cG)
    (hA : VecTuple.RankA G cG) {α β₁ β₂ : ℝ} (hα : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (hmono : Θ.MonotoneDiff Θ' G α β₁ β₂) {T : ℝ} (hT : (N : ℝ) * D.τ ≤ T)
    (hτ : D.τ ≤ meshStab L T (β₁ / (cG * (g ^ 2 + 1)))) :
    Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
      ≤ constStab L T (β₁ / (cG * (g ^ 2 + 1))) * Θ.dataSq Θ' pert := by
  set β := β₁ / (cG * (g ^ 2 + 1)) with hβdef
  have hβ : 0 < β := by rw [hβdef]; positivity
  have hτ0 := D.τ_nonneg
  have hNτ : 0 ≤ (N : ℝ) * D.τ := by positivity
  have hT0 : 0 ≤ T := hNτ.trans hT
  have hτ1 : D.τ ≤ 1 := hτ.trans (min_le_left _ _)
  have hτ2 : D.τ ≤ 1 / (2 * Cθ L (1 / 2)) :=
    hτ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h := stability hΘ h' hL hLip hg hcG hA hα hβ₁ hβ₂ hmono (by norm_num) (by norm_num)
    (stabε_pos hL hT0 hβ) (pow_le_stabKF hL hτ0 hτ1 hT) (pow_le_stabKB hL hτ0 hT)
    (Cθ_half_mul_le hL hτ2) (stabκ_le_of_mesh hL hNτ hT hβ hτ0 hτ)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Θ.dataSq_nonneg Θ' pert))
  exact stabConst_mono hτ0 hτ1 hNτ hT hL (by norm_num) (stabε_pos hL hT0 hβ) stabKF_nonneg
    stabKB_nonneg hβ

/-- Coefficient-perturbation stability of the vector model with `H`-valued integrands below the
mesh threshold (Proposition 3.5, Case B: `m ≥ n`, `α, β₂ > 0`, `|x|² ≤ c_G |Gx|²`): on a grid of
horizon `N τ ≤ T` and mesh `τ ≤ τ_stab(L, T, a, b)`, with `a = c_G (g² + 1) α⁻¹`,
`b = c_G (g² + 1) β₂⁻¹` and `g ≥ ‖G‖`,
`max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|²
  ≤ C_stab(L, T, a, b) (E|δX₀|² + E|ζ|² + P)`. -/
theorem stabilityB_mesh (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) {L : ℝ}
    (hL : 0 ≤ L) (hLip : Θ.LipschitzDiff Θ' L) {g : ℝ} (hg : ‖GX G‖ ≤ g) {cG : ℝ}
    (hcG : 0 < cG) (hB : VecTuple.RankB G cG) {α β₁ β₂ : ℝ} (hα : 0 < α) (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 < β₂) (hmono : Θ.MonotoneDiff Θ' G α β₁ β₂) {T : ℝ} (hT : (N : ℝ) * D.τ ≤ T)
    (hτ : D.τ ≤ meshStabB L T (cG * (g ^ 2 + 1) * α⁻¹) (cG * (g ^ 2 + 1) * β₂⁻¹)) :
    Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
      ≤ constStabB L T (cG * (g ^ 2 + 1) * α⁻¹) (cG * (g ^ 2 + 1) * β₂⁻¹)
        * Θ.dataSq Θ' pert := by
  set a := cG * (g ^ 2 + 1) * α⁻¹ with hadef
  set b := cG * (g ^ 2 + 1) * β₂⁻¹ with hbdef
  have ha : 0 ≤ a := by rw [hadef]; positivity
  have hb : 0 ≤ b := by rw [hbdef]; positivity
  have hτ0 := D.τ_nonneg
  have hNτ : 0 ≤ (N : ℝ) * D.τ := by positivity
  have hT0 : 0 ≤ T := hNτ.trans hT
  have hτ1 : D.τ ≤ 1 := hτ.trans (min_le_left _ _)
  have hτ2 : D.τ ≤ 1 / (2 * Cθ L (1 / 2)) :=
    hτ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h := stabilityB hΘ h' hL hLip hg hcG hB hα hβ₁ hβ₂ hmono (by norm_num) le_rfl
    (stabεB_pos hL hT0 ha hb) (pow_le_stabKF hL hτ0 hτ1 hT) (pow_le_stabKB hL hτ0 hT)
    (Cθ_half_mul_le hL hτ2) (stabκB_le_of_mesh hL hNτ hT ha hb hτ0 hτ)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Θ.dataSq_nonneg Θ' pert))
  exact stabConstB_mono hτ0 hτ1 hNτ hT hL (by norm_num) (stabεB_pos hL hT0 ha hb) stabKF_nonneg
    stabKB_nonneg ha hb

/-- Proposition 3.5, Case A, below the mesh threshold for `G` of full rank with `1 ≤ m ≤ n`:
the threshold and the constant depend on `L`, `T`, `β₁`, the operator norm `‖G‖` and
`c_G = s_min(G)⁻²` only. -/
theorem stability_mesh_of_rank (hG : G.rank = min m n) (hmn : m ≤ n) (hm : m ≠ 0)
    (hn : n ≠ 0) (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) {L : ℝ} (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) {α β₁ β₂ : ℝ} (hα : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (hmono : Θ.MonotoneDiff Θ' G α β₁ β₂) {T : ℝ} (hT : (N : ℝ) * D.τ ≤ T)
    (hτ : D.τ ≤ meshStab L T (β₁ / ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1)))) :
    Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
      ≤ constStab L T (β₁ / ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1))) * Θ.dataSq Θ' pert :=
  stability_mesh hΘ h' hL hLip le_rfl (inv_pos.mpr (pow_pos (sMin_pos G hG hn hm) 2))
    (rankA_of_rank G hG hmn) hα hβ₁ hβ₂ hmono hT hτ

/-- Proposition 3.5, Case B, below the mesh threshold for `G` of full rank with `1 ≤ n ≤ m`:
the threshold and the constant depend on `L`, `T`, `α`, `β₂`, the operator norm `‖G‖` and
`c_G = s_min(G)⁻²` only. -/
theorem stabilityB_mesh_of_rank (hG : G.rank = min m n) (hnm : n ≤ m) (hm : m ≠ 0)
    (hn : n ≠ 0) (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) {L : ℝ} (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) {α β₁ β₂ : ℝ} (hα : 0 < α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂)
    (hmono : Θ.MonotoneDiff Θ' G α β₁ β₂) {T : ℝ} (hT : (N : ℝ) * D.τ ≤ T)
    (hτ : D.τ ≤ meshStabB L T ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1) * α⁻¹)
      ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1) * β₂⁻¹)) :
    Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
      ≤ constStabB L T ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1) * α⁻¹)
        ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1) * β₂⁻¹) * Θ.dataSq Θ' pert :=
  stabilityB_mesh hΘ h' hL hLip le_rfl (inv_pos.mpr (pow_pos (sMin_pos G hG hn hm) 2))
    (rankB_of_rank G hG hnm) hα hβ₁ hβ₂ hmono hT hτ

end HVecTuple

end APosteriori.CoupledFBSDEJ
