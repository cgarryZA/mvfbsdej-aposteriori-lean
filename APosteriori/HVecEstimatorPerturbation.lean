/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare

/-!
# The vector estimator under a change of the coefficient values

A vector tuple carries its coefficient values as data, so its state can be read again with other
coefficient values (`HVecTuple.withCoeff`). With a number `r ≥ 0` in place of the initial residual
energy, the estimator of a vector tuple is

`E(r) = r + ∑_c E|rʸ_{T,c}|² + maxᵢ ∑ₐ E|Cˣ_{a,i}|² + maxᵢ ∑_c E|Cʸ_{c,i}|²`.

Under a change of the coefficient values the terminal residuals move by the terminal-value
differences, the cumulative forward residuals by the cumulative drift differences and the
cumulative increments of the forward-integrand differences, and the cumulative backward residuals
by the cumulative driver differences. If at every node `j`

`∑ₐ E|δb_{a,j}|² ≤ A_b²`,   `∑ₐ E‖δs_{a,j}‖² ≤ A_s²`,   `∑_c E|δf_{c,j}|² ≤ A_f²`,

and `∑_c E|δg_c|² ≤ A_g²`, then Minkowski's inequality in `L²(Ω)ⁿ`, the Cauchy–Schwarz
inequality over the steps and the orthogonality of the node increments give, with `T = N τ`,

`|√E(r)(new values) − √E(r)| ≤ A_g + (T A_b + √T A_s) + T A_f`.

The square root of `E(r)` is the Euclidean length of the vector formed by `√r`, the terminal
residual and the two maxima over the nodes of the cumulative residuals, each measured in
`L²(Ω)^k`, and the bound is the reverse triangle inequality for that length.

## Main definitions

* `HVecTuple.EpiWith` — the estimator of a vector tuple with a given initial residual energy.

## Main statements

* `sqrt_sum_norm_add_sq_le`, `abs_sqrt_sum_norm_sq_sub_le` — Minkowski's inequality and the
  reverse triangle inequality for finitely many vectors.
* `HVecTuple.rYT_withCoeff_sub`, `HVecTuple.CX_withCoeff_sub`, `HVecTuple.CY_withCoeff_sub` —
  the residual differences under a change of the coefficient values.
* `HVecTuple.abs_sqrt_EpiWith_withCoeff_sub_le` — the comparison of the two estimators in the
  square-root scale.
-/

open MeasureTheory ProbabilityTheory APosteriori.OneStep

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### Euclidean lengths of finite families -/

section Euclid

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]

/-- The Euclidean length of a finite family of vectors is the norm of the family in `PiLp 2`. -/
theorem sqrt_sum_norm_sq_eq_norm (u : ι → V) :
    Real.sqrt (∑ i, ‖u i‖ ^ 2) = ‖(WithLp.toLp 2 u : PiLp 2 fun _ : ι => V)‖ := by
  rw [PiLp.norm_eq_of_L2]

/-- **Minkowski's inequality for finitely many vectors**:
`√(∑ᵢ ‖uᵢ + vᵢ‖²) ≤ √(∑ᵢ ‖uᵢ‖²) + √(∑ᵢ ‖vᵢ‖²)`. -/
theorem sqrt_sum_norm_add_sq_le (u v : ι → V) :
    Real.sqrt (∑ i, ‖u i + v i‖ ^ 2)
      ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) + Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  rw [sqrt_sum_norm_sq_eq_norm, sqrt_sum_norm_sq_eq_norm, sqrt_sum_norm_sq_eq_norm]
  exact norm_add_le (WithLp.toLp 2 u : PiLp 2 fun _ : ι => V) (WithLp.toLp 2 v)

/-- **The reverse triangle inequality for finitely many vectors**:
`|√(∑ᵢ ‖uᵢ‖²) − √(∑ᵢ ‖vᵢ‖²)| ≤ √(∑ᵢ ‖uᵢ − vᵢ‖²)`. -/
theorem abs_sqrt_sum_norm_sq_sub_le (u v : ι → V) :
    |Real.sqrt (∑ i, ‖u i‖ ^ 2) - Real.sqrt (∑ i, ‖v i‖ ^ 2)|
      ≤ Real.sqrt (∑ i, ‖u i - v i‖ ^ 2) := by
  rw [sqrt_sum_norm_sq_eq_norm, sqrt_sum_norm_sq_eq_norm, sqrt_sum_norm_sq_eq_norm]
  exact abs_norm_sub_norm_le (WithLp.toLp 2 u : PiLp 2 fun _ : ι => V) (WithLp.toLp 2 v)

end Euclid

/-! ### Maxima over the nodes and four-component lengths -/

section Real

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The square root of a maximum of nonnegative numbers is the maximum of the square roots. -/
theorem sqrt_sup'_eq (f : ι → ℝ) :
    Real.sqrt (Finset.univ.sup' Finset.univ_nonempty f)
      = Finset.univ.sup' Finset.univ_nonempty fun i => Real.sqrt (f i) :=
  Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty Real.sqrt fun x y =>
    Monotone.map_sup (fun _ _ h => Real.sqrt_le_sqrt h) x y

/-- Two families within `κ` of one another have maxima within `κ`. -/
theorem abs_sup'_sub_sup'_le_of_abs_sub_le (f g : ι → ℝ) {κ : ℝ} (h : ∀ i, |f i - g i| ≤ κ) :
    |Finset.univ.sup' Finset.univ_nonempty f - Finset.univ.sup' Finset.univ_nonempty g| ≤ κ := by
  have h1 : Finset.univ.sup' Finset.univ_nonempty f
      ≤ Finset.univ.sup' Finset.univ_nonempty g + κ :=
    Finset.sup'_le _ _ fun i _ => by
      have := Finset.le_sup' g (Finset.mem_univ i)
      linarith [(abs_sub_le_iff.mp (h i)).1]
  have h2 : Finset.univ.sup' Finset.univ_nonempty g
      ≤ Finset.univ.sup' Finset.univ_nonempty f + κ :=
    Finset.sup'_le _ _ fun i _ => by
      have := Finset.le_sup' f (Finset.mem_univ i)
      linarith [(abs_sub_le_iff.mp (h i)).2]
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- The Euclidean length of `(√r, b, c, e)` moves by at most the sum of the moves of the last three
components: `|√(r + b'² + c'² + e'²) − √(r + b² + c² + e²)| ≤ β + γ + δ` whenever
`|b' − b| ≤ β`, `|c' − c| ≤ γ` and `|e' − e| ≤ δ`. -/
theorem abs_sqrt_add_sq_sub_le {r b c e b' c' e' β γ δ : ℝ} (hr : 0 ≤ r) (hbb : |b' - b| ≤ β)
    (hcc : |c' - c| ≤ γ) (hee : |e' - e| ≤ δ) :
    |Real.sqrt (r + b' ^ 2 + c' ^ 2 + e' ^ 2) - Real.sqrt (r + b ^ 2 + c ^ 2 + e ^ 2)|
      ≤ β + γ + δ := by
  have key := abs_sqrt_sum_norm_sq_sub_le (V := ℝ) ![Real.sqrt r, b', c', e']
    ![Real.sqrt r, b, c, e]
  have hsq : ∀ x : ℝ, ‖x‖ ^ 2 = x ^ 2 := fun x => by rw [Real.norm_eq_abs, sq_abs]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hsq, Real.sq_sqrt hr, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at key
  refine key.trans ?_
  have hβ : 0 ≤ β := (abs_nonneg _).trans hbb
  have hγ : 0 ≤ γ := (abs_nonneg _).trans hcc
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hee
  rw [Real.sqrt_le_left (by positivity)]
  have e1 : (b' - b) ^ 2 ≤ β ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbb 2
  have e2 : (c' - c) ^ 2 ≤ γ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcc 2
  have e3 : (e' - e) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hee 2
  nlinarith [mul_nonneg hβ hγ, mul_nonneg hβ hδ, mul_nonneg hγ hδ]

end Real

/-! ### The estimator with a given initial residual energy -/

namespace HVecTuple
open MVFBSDEJ APosteriori

section General

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {N n m : ℕ} {D : HGridDrivers μ N H}

/-- The estimator of a vector tuple with the initial residual energy `r`:
`r + ∑_c E|rʸ_{T,c}|² + maxᵢ ∑ₐ E|Cˣ_{a,i}|² + maxᵢ ∑_c E|Cʸ_{c,i}|²`. -/
noncomputable def EpiWith [NeZero N] (Θ : HVecTuple D n m) (r : ℝ) : ℝ :=
  r + ∑ c, ‖(Θ.bwdTuple c).rYT‖ ^ 2
    + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ‖(Θ.fwdTuple a).CX i‖ ^ 2)
    + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ‖(Θ.bwdTuple c).CY i‖ ^ 2)

end General

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {E : Type*} [MeasurableSpace E]
  {ν : Measure E} {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}

/-! ### The residuals under a change of the coefficient values -/

section Residuals

variable (Θ : HVecTuple D n m) (cd : HVecCoeffData D n m)

/-- The terminal residual read with other coefficient values differs by the terminal-value
difference. -/
theorem rYT_withCoeff_sub (c : Fin m) :
    ((Θ.withCoeff cd).bwdTuple c).rYT - (Θ.bwdTuple c).rYT
      = (Θ.bwdTuple c).dg ((Θ.withCoeff cd).bwdTuple c) := by
  change ((Θ.bwdTuple c).Yv (Fin.last N) - ((Θ.withCoeff cd).bwdTuple c).gv)
      - ((Θ.bwdTuple c).Yv (Fin.last N) - (Θ.bwdTuple c).gv) = _
  simp only [HGridTuple.dg]
  abel

/-- The cumulative forward residual read with other coefficient values differs by the cumulative
drift differences and the cumulative forward-increment differences. -/
theorem CX_withCoeff_sub (a : Fin n) (i : Fin N) :
    ((Θ.withCoeff cd).fwdTuple a).CX i - (Θ.fwdTuple a).CX i
      = cum (fun j => D.τ • (Θ.fwdTuple a).db ((Θ.withCoeff cd).fwdTuple a) j) i.succ
        + cum ((Θ.fwdTuple a).dsIncr ((Θ.withCoeff cd).fwdTuple a)) i.succ := by
  rw [HGridTuple.CX, HGridTuple.CX, ← cum_sub, ← cum_add]
  congr 1
  funext j
  change ((Θ.fwdTuple a).Xv j.succ - (Θ.fwdTuple a).Xv j.castSucc
      - D.τ • ((Θ.withCoeff cd).fwdTuple a).bv j - ((Θ.withCoeff cd).fwdTuple a).sIncr j)
      - ((Θ.fwdTuple a).Xv j.succ - (Θ.fwdTuple a).Xv j.castSucc - D.τ • (Θ.fwdTuple a).bv j
        - (Θ.fwdTuple a).sIncr j) = _
  simp only [HGridTuple.db, HGridTuple.dsIncr, smul_sub]
  abel

/-- The cumulative backward residual read with other coefficient values differs by the
cumulative driver differences. -/
theorem CY_withCoeff_sub (c : Fin m) (i : Fin N) :
    ((Θ.withCoeff cd).bwdTuple c).CY i - (Θ.bwdTuple c).CY i
      = cum (fun j => D.τ • ((Θ.withCoeff cd).bwdTuple c).df (Θ.bwdTuple c) j) i.succ := by
  rw [HGridTuple.CY, HGridTuple.CY, ← cum_sub]
  congr 1
  funext j
  change ((Θ.bwdTuple c).Yv j.succ - (Θ.bwdTuple c).Yv j.castSucc
      + D.τ • ((Θ.withCoeff cd).bwdTuple c).fv j - (Θ.bwdTuple c).zIncr j
      - (Θ.bwdTuple c).dMv j)
      - ((Θ.bwdTuple c).Yv j.succ - (Θ.bwdTuple c).Yv j.castSucc + D.τ • (Θ.bwdTuple c).fv j
        - (Θ.bwdTuple c).zIncr j - (Θ.bwdTuple c).dMv j) = _
  simp only [HGridTuple.df, smul_sub]
  abel

end Residuals

/-! ### The estimator under a change of the coefficient values -/

section Perturbation

variable {Θ : HVecTuple D n m} {cd : HVecCoeffData D n m}

/-- The cumulative drift differences over the forward coordinates: if
`∑ₐ E|δb_{a,j}|² ≤ A²` at every node, then `√(∑ₐ ‖∑_{j<k} τ δb_{a,j}‖²) ≤ N τ A`. -/
theorem sqrt_sum_norm_cum_smul_sq_le {ι : Type*} [Fintype ι] (v : ι → Fin N → Lp ℝ 2 μ)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ j, ∑ a, ‖v a j‖ ^ 2 ≤ A ^ 2) (k : Fin (N + 1)) :
    Real.sqrt (∑ a, ‖cum (fun j => D.τ • v a j) k‖ ^ 2) ≤ (N : ℝ) * D.τ * A := by
  have hT : 0 ≤ (N : ℝ) * D.τ := mul_nonneg (Nat.cast_nonneg _) D.τ_nonneg
  rw [Real.sqrt_le_left (mul_nonneg hT hA)]
  calc ∑ a, ‖cum (fun j => D.τ • v a j) k‖ ^ 2
      ≤ ∑ a, (N : ℝ) * D.τ * ∑ j, D.τ * ‖v a j‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => HGridTuple.norm_cum_smul_sq_le (D := D) (v a) k
    _ = (N : ℝ) * D.τ * ∑ j, D.τ * ∑ a, ‖v a j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ (N : ℝ) * D.τ * ((N : ℝ) * D.τ * A ^ 2) := by
        gcongr
        exact HGridTuple.sum_mul_le_of_le (D := D) _ h
    _ = ((N : ℝ) * D.τ * A) ^ 2 := by ring

/-- The cumulative forward-increment differences over the forward coordinates: if
`∑ₐ E‖δs_{a,j}‖² ≤ A²` at every node, then `√(∑ₐ ‖∑_{j<k} Iⱼ δs_{a,j}‖²) ≤ √(N τ) A`. -/
theorem sqrt_sum_norm_cum_dsIncr_sq_le {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ j, ∑ a, (Θ.fwdTuple a).eδs ((Θ.withCoeff cd).fwdTuple a) j ≤ A ^ 2)
    (k : Fin (N + 1)) :
    Real.sqrt (∑ a, ‖cum ((Θ.fwdTuple a).dsIncr ((Θ.withCoeff cd).fwdTuple a)) k‖ ^ 2)
      ≤ Real.sqrt ((N : ℝ) * D.τ) * A := by
  have hT : 0 ≤ (N : ℝ) * D.τ := mul_nonneg (Nat.cast_nonneg _) D.τ_nonneg
  rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) hA), mul_pow, Real.sq_sqrt hT]
  calc ∑ a, ‖cum ((Θ.fwdTuple a).dsIncr ((Θ.withCoeff cd).fwdTuple a)) k‖ ^ 2
      ≤ ∑ a, ∑ j, D.τ * (Θ.fwdTuple a).eδs ((Θ.withCoeff cd).fwdTuple a) j :=
        Finset.sum_le_sum fun a _ => HGridTuple.norm_cum_dsIncr_sq_le _ _ k
    _ = ∑ j, D.τ * ∑ a, (Θ.fwdTuple a).eδs ((Θ.withCoeff cd).fwdTuple a) j := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ (N : ℝ) * D.τ * A ^ 2 := HGridTuple.sum_mul_le_of_le (D := D) _ h

/-- The terminal-residual component: `|√(∑_c ‖rʸ_{T,c}‖²)(new) − √(∑_c ‖rʸ_{T,c}‖²)| ≤ A_g`. -/
theorem abs_sqrt_sum_rYT_withCoeff_sub_le {A : ℝ} (hA : 0 ≤ A)
    (hg : ∑ c, ‖(Θ.bwdTuple c).dg ((Θ.withCoeff cd).bwdTuple c)‖ ^ 2 ≤ A ^ 2) :
    |Real.sqrt (∑ c, ‖((Θ.withCoeff cd).bwdTuple c).rYT‖ ^ 2)
      - Real.sqrt (∑ c, ‖(Θ.bwdTuple c).rYT‖ ^ 2)| ≤ A := by
  refine (abs_sqrt_sum_norm_sq_sub_le _ _).trans ?_
  simp only [rYT_withCoeff_sub]
  exact Real.sqrt_le_left hA |>.mpr hg

/-- The cumulative forward-residual component at the node `i`:
`|√(∑ₐ ‖Cˣ_{a,i}‖²)(new) − √(∑ₐ ‖Cˣ_{a,i}‖²)| ≤ N τ A_b + √(N τ) A_s`. -/
theorem abs_sqrt_sum_CX_withCoeff_sub_le {Ab As : ℝ} (hAb : 0 ≤ Ab) (hAs : 0 ≤ As)
    (hb : ∀ j, ∑ a, ‖(Θ.fwdTuple a).db ((Θ.withCoeff cd).fwdTuple a) j‖ ^ 2 ≤ Ab ^ 2)
    (hs : ∀ j, ∑ a, (Θ.fwdTuple a).eδs ((Θ.withCoeff cd).fwdTuple a) j ≤ As ^ 2) (i : Fin N) :
    |Real.sqrt (∑ a, ‖((Θ.withCoeff cd).fwdTuple a).CX i‖ ^ 2)
      - Real.sqrt (∑ a, ‖(Θ.fwdTuple a).CX i‖ ^ 2)|
      ≤ (N : ℝ) * D.τ * Ab + Real.sqrt ((N : ℝ) * D.τ) * As := by
  refine (abs_sqrt_sum_norm_sq_sub_le _ _).trans ?_
  simp only [CX_withCoeff_sub]
  refine (sqrt_sum_norm_add_sq_le _ _).trans (add_le_add ?_ ?_)
  · exact sqrt_sum_norm_cum_smul_sq_le
      (fun a j => (Θ.fwdTuple a).db ((Θ.withCoeff cd).fwdTuple a) j) hAb hb i.succ
  · exact sqrt_sum_norm_cum_dsIncr_sq_le hAs hs i.succ

/-- The cumulative backward-residual component at the node `i`:
`|√(∑_c ‖Cʸ_{c,i}‖²)(new) − √(∑_c ‖Cʸ_{c,i}‖²)| ≤ N τ A_f`. -/
theorem abs_sqrt_sum_CY_withCoeff_sub_le {Af : ℝ} (hAf : 0 ≤ Af)
    (hf : ∀ j, ∑ c, ‖((Θ.withCoeff cd).bwdTuple c).df (Θ.bwdTuple c) j‖ ^ 2 ≤ Af ^ 2)
    (i : Fin N) :
    |Real.sqrt (∑ c, ‖((Θ.withCoeff cd).bwdTuple c).CY i‖ ^ 2)
      - Real.sqrt (∑ c, ‖(Θ.bwdTuple c).CY i‖ ^ 2)| ≤ (N : ℝ) * D.τ * Af := by
  refine (abs_sqrt_sum_norm_sq_sub_le _ _).trans ?_
  simp only [CY_withCoeff_sub]
  exact sqrt_sum_norm_cum_smul_sq_le
    (fun c j => ((Θ.withCoeff cd).bwdTuple c).df (Θ.bwdTuple c) j) hAf hf i.succ

/-- **The vector estimator under a change of the coefficient values**: if at every node
`∑ₐ E|δb_{a,j}|² ≤ A_b²`, `∑ₐ E‖δs_{a,j}‖² ≤ A_s²`, `∑_c E|δf_{c,j}|² ≤ A_f²` and
`∑_c E|δg_c|² ≤ A_g²`, then for every `r ≥ 0`
`|√E(r)(new values) − √E(r)| ≤ A_g + (N τ A_b + √(N τ) A_s) + N τ A_f`. -/
theorem abs_sqrt_EpiWith_withCoeff_sub_le [NeZero N] {r Ab As Af Ag : ℝ} (hr : 0 ≤ r)
    (hAb : 0 ≤ Ab) (hAs : 0 ≤ As) (hAf : 0 ≤ Af) (hAg : 0 ≤ Ag)
    (hb : ∀ j, ∑ a, ‖(Θ.fwdTuple a).db ((Θ.withCoeff cd).fwdTuple a) j‖ ^ 2 ≤ Ab ^ 2)
    (hs : ∀ j, ∑ a, (Θ.fwdTuple a).eδs ((Θ.withCoeff cd).fwdTuple a) j ≤ As ^ 2)
    (hf : ∀ j, ∑ c, ‖((Θ.withCoeff cd).bwdTuple c).df (Θ.bwdTuple c) j‖ ^ 2 ≤ Af ^ 2)
    (hg : ∑ c, ‖(Θ.bwdTuple c).dg ((Θ.withCoeff cd).bwdTuple c)‖ ^ 2 ≤ Ag ^ 2) :
    |Real.sqrt ((Θ.withCoeff cd).EpiWith r) - Real.sqrt (Θ.EpiWith r)|
      ≤ Ag + ((N : ℝ) * D.τ * Ab + Real.sqrt ((N : ℝ) * D.τ) * As) + (N : ℝ) * D.τ * Af := by
  have hsum : ∀ (ι : Type) [Fintype ι] (F : ι → ℝ), (∀ i, 0 ≤ F i) →
      Real.sqrt (∑ i, F i) ^ 2 = ∑ i, F i := fun ι _ F hF =>
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => hF i)
  have hsup : ∀ F : Fin N → ℝ, (∀ i, 0 ≤ F i) →
      Finset.univ.sup' Finset.univ_nonempty F
        = (Finset.univ.sup' Finset.univ_nonempty fun i => Real.sqrt (F i)) ^ 2 := by
    intro F hF
    rw [← sqrt_sup'_eq, Real.sq_sqrt]
    exact Finset.le_sup'_of_le F (Finset.mem_univ ⟨0, NeZero.pos N⟩) (hF _)
  have hE : ∀ Ψ : HVecTuple D n m, Ψ.EpiWith r
      = r + Real.sqrt (∑ c, ‖(Ψ.bwdTuple c).rYT‖ ^ 2) ^ 2
        + (Finset.univ.sup' Finset.univ_nonempty
            fun i => Real.sqrt (∑ a, ‖(Ψ.fwdTuple a).CX i‖ ^ 2)) ^ 2
        + (Finset.univ.sup' Finset.univ_nonempty
            fun i => Real.sqrt (∑ c, ‖(Ψ.bwdTuple c).CY i‖ ^ 2)) ^ 2 := by
    intro Ψ
    rw [EpiWith, hsum _ _ fun c => sq_nonneg _,
      ← hsup _ fun i => Finset.sum_nonneg fun a _ => sq_nonneg _,
      ← hsup _ fun i => Finset.sum_nonneg fun c _ => sq_nonneg _]
  rw [hE, hE]
  exact abs_sqrt_add_sq_sub_le hr (abs_sqrt_sum_rYT_withCoeff_sub_le hAg hg)
    (abs_sup'_sub_sup'_le_of_abs_sub_le _ _ fun i =>
      abs_sqrt_sum_CX_withCoeff_sub_le hAb hAs hb hs i)
    (abs_sup'_sub_sup'_le_of_abs_sub_le _ _ fun i => abs_sqrt_sum_CY_withCoeff_sub_le hAf hf i)

end Perturbation

end HVecTuple

end APosteriori.CoupledFBSDEJ
