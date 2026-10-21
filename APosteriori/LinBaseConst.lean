/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecRiccati

/-!
# The constant of the linear base case

With `K = riccatiConst g β₁ β₂ T` the bound on the Riccati coefficients along the eigen-directions,
the constant of the bound of the linear base case (step (ii) of Appendix A.3) is

`C_lin = c_x + c_y + c_z + c_kw`,

`c_p = 2 + 4 T (K² + 1)`,   `c_kw = 1 + T c_p + 2 (K² + 1)`,   `c_z = 2 K² + 2 c_kw`,
`c_x = exp((1 + 8 β₁² g² K²) T) (7 + 8 β₁² g² T c_p + 2 β₁² g² c_z)`,   `c_y = 2 K² c_x + 2 c_p`,

a function of `g = ‖G‖, β₁, β₂, T` only. The bounds (a)–(d) of the linear base case combine into
`maxᵢ E|Xᵢ|² + maxᵢ E|Yᵢ|² + ∑ᵢ τ E‖Zᵢ‖² + E|M_N|² ≤ C_lin (E|ξ₀|² + E|ζ|² + P)`.

## Main definitions

* `linBaseConst` — the constant `C_lin`.

## Main statements

* `le_linBaseConst_mul_of_bounds` — the scalar assembly of the bounds (a)–(d).
-/

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-- The constant of the bound of the linear base case at `g = ‖G‖`, `β₁, β₂` and horizon `T`:
with `K = riccatiConst g β₁ β₂ T`, `c_p = 2 + 4 T (K² + 1)`, `c_kw = 1 + T c_p + 2 (K² + 1)`,
`c_z = 2 K² + 2 c_kw`, `c_x = exp((1 + 8 β₁² g² K²) T) (7 + 8 β₁² g² T c_p + 2 β₁² g² c_z)` and
`c_y = 2 K² c_x + 2 c_p`, `C_lin = c_x + c_y + c_z + c_kw`. -/
noncomputable def linBaseConst (g β₁ β₂ T : ℝ) : ℝ :=
  let K := riccatiConst g β₁ β₂ T
  let cp := 2 + 4 * T * (K ^ 2 + 1)
  let ckw := 1 + T * cp + 2 * (K ^ 2 + 1)
  let cz := 2 * K ^ 2 + 2 * ckw
  let cx := Real.exp ((1 + 8 * β₁ ^ 2 * g ^ 2 * K ^ 2) * T)
    * (7 + 8 * β₁ ^ 2 * g ^ 2 * T * cp + 2 * β₁ ^ 2 * g ^ 2 * cz)
  let cy := 2 * K ^ 2 * cx + 2 * cp
  cx + cy + cz + ckw

/-- The scalar assembly of the bounds (a)–(d) of the linear base case: if the offsets `pᵢ`, the
martingale parts `(Z̃, R)`, the integrands `Zⱼ`, the martingale `M_N` and the forward and backward
values `Xᵢ, Yᵢ` satisfy the bounds (a)–(d) with `K = riccatiConst g β₁ β₂ T` on a grid of horizon
`N τ ≤ T`, then
`maxᵢ Xᵢ + maxᵢ Yᵢ + ∑ⱼ τ Zⱼ + M_N ≤ linBaseConst g β₁ β₂ T (ξ + ζ + ∑ⱼ τ (χⱼ + γⱼ + φⱼ))`. -/
theorem le_linBaseConst_mul_of_bounds {N m : ℕ} {τ T g β₁ β₂ K Dξ Zζ eM : ℝ}
    (χ γ φ Zs : Fin N → ℝ) (pI eX eY : Fin (N + 1) → ℝ) (Zt Rt : Fin m → Fin N → ℝ)
    (hKd : riccatiConst g β₁ β₂ T = K) (hτ : 0 ≤ τ) (hNT : (N : ℝ) * τ ≤ T)
    (hDξ : 0 ≤ Dξ) (hZζ : 0 ≤ Zζ) (hχ : ∀ j, 0 ≤ χ j) (hγ : ∀ j, 0 ≤ γ j)
    (hφ : ∀ j, 0 ≤ φ j) (hZt : ∀ k j, 0 ≤ Zt k j) (hRt : ∀ k j, 0 ≤ Rt k j)
    (hp : ∀ i, pI i ≤ 2 * Zζ + 2 * ((N : ℝ) * τ) * ∑ j, τ * (2 * K ^ 2 * χ j + 2 * φ j))
    (hkw : ∑ k, ∑ j, (τ * Zt k j + Rt k j)
      ≤ Zζ + ∑ j : Fin N, τ * pI j.castSucc + ∑ j, τ * (2 * K ^ 2 * χ j + 2 * φ j))
    (hZ : ∀ j, Zs j ≤ 2 * K ^ 2 * γ j + 2 * ∑ k, Zt k j)
    (hM : eM = ∑ k, ∑ j, Rt k j)
    (hX : ∀ i, eX i ≤ Real.exp ((1 + 8 * β₁ ^ 2 * g ^ 2 * K ^ 2) * T)
      * (Dξ + ∑ j : Fin N, τ * (8 * β₁ ^ 2 * g ^ 2 * pI j.castSucc + 4 * χ j
        + 2 * β₁ ^ 2 * g ^ 2 * Zs j + 2 * γ j)))
    (hY : ∀ i, eY i ≤ 2 * K ^ 2 * eX i + 2 * pI i) :
    Finset.univ.sup' Finset.univ_nonempty eX + Finset.univ.sup' Finset.univ_nonempty eY
      + ∑ j, τ * Zs j + eM
      ≤ linBaseConst g β₁ β₂ T * (Dξ + Zζ + ∑ j, τ * (χ j + γ j + φ j)) := by
  have hT : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg _) hτ).trans hNT
  have hK0 : 0 ≤ K ^ 2 := sq_nonneg K
  obtain ⟨Sχ, hSχd⟩ : ∃ x, ∑ j, τ * χ j = x := ⟨_, rfl⟩
  obtain ⟨Sγ, hSγd⟩ : ∃ x, ∑ j, τ * γ j = x := ⟨_, rfl⟩
  obtain ⟨Sφ, hSφd⟩ : ∃ x, ∑ j, τ * φ j = x := ⟨_, rfl⟩
  have hSχ : 0 ≤ Sχ := hSχd ▸ Finset.sum_nonneg fun j _ => mul_nonneg hτ (hχ j)
  have hSγ : 0 ≤ Sγ := hSγd ▸ Finset.sum_nonneg fun j _ => mul_nonneg hτ (hγ j)
  have hSφ : 0 ≤ Sφ := hSφd ▸ Finset.sum_nonneg fun j _ => mul_nonneg hτ (hφ j)
  have hPn : ∑ j, τ * (χ j + γ j + φ j) = Sχ + Sγ + Sφ := by
    rw [← hSχd, ← hSγd, ← hSφd, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsrc : ∑ j, τ * (2 * K ^ 2 * χ j + 2 * φ j) = 2 * K ^ 2 * Sχ + 2 * Sφ := by
    rw [← hSχd, ← hSφd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hPn]
  obtain ⟨Dall, hDall⟩ : ∃ x, Dξ + Zζ + (Sχ + Sγ + Sφ) = x := ⟨_, rfl⟩
  rw [hDall]
  have hD0 : 0 ≤ Dall := by rw [← hDall]; positivity
  obtain ⟨cp, hcp⟩ : ∃ x, 2 + 4 * T * (K ^ 2 + 1) = x := ⟨_, rfl⟩
  obtain ⟨ckw, hckw⟩ : ∃ x, 1 + T * cp + 2 * (K ^ 2 + 1) = x := ⟨_, rfl⟩
  obtain ⟨cz, hcz⟩ : ∃ x, 2 * K ^ 2 + 2 * ckw = x := ⟨_, rfl⟩
  obtain ⟨cx, hcx⟩ : ∃ x, Real.exp ((1 + 8 * β₁ ^ 2 * g ^ 2 * K ^ 2) * T)
      * (7 + 8 * β₁ ^ 2 * g ^ 2 * T * cp + 2 * β₁ ^ 2 * g ^ 2 * cz) = x := ⟨_, rfl⟩
  obtain ⟨cy, hcy⟩ : ∃ x, 2 * K ^ 2 * cx + 2 * cp = x := ⟨_, rfl⟩
  have hC : linBaseConst g β₁ β₂ T = cx + cy + cz + ckw := by
    subst hKd hcp hckw hcz hcx hcy
    rfl
  rw [hC]
  have hcp0 : 0 ≤ cp := by rw [← hcp]; positivity
  have hSD : Sχ + Sγ + Sφ ≤ Dall := by rw [← hDall]; linarith
  -- (a)
  have hPp : ∀ i, pI i ≤ cp * Dall := fun i => by
    have h := hp i
    rw [hsrc] at h
    have h1 : 2 * ((N : ℝ) * τ) * (2 * K ^ 2 * Sχ + 2 * Sφ)
        ≤ 2 * T * (2 * K ^ 2 * Sχ + 2 * Sφ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 * T * (2 * K ^ 2 * Sχ + 2 * Sφ) ≤ 4 * T * (K ^ 2 + 1) * (Sχ + Sγ + Sφ) := by
      nlinarith [mul_nonneg hT (mul_nonneg hK0 hSφ), mul_nonneg hT (mul_nonneg hK0 hSγ),
        mul_nonneg hT hSχ, mul_nonneg hT hSγ]
    have h3 : 4 * T * (K ^ 2 + 1) * (Sχ + Sγ + Sφ) ≤ 4 * T * (K ^ 2 + 1) * Dall :=
      mul_le_mul_of_nonneg_left hSD (by positivity)
    have h4 : cp * Dall = 2 * Dall + 4 * T * (K ^ 2 + 1) * Dall := by rw [← hcp]; ring
    have h5 : Zζ ≤ Dall := by rw [← hDall]; linarith
    linarith
  have hSP : ∑ j : Fin N, τ * pI j.castSucc ≤ T * (cp * Dall) := by
    calc _ ≤ ∑ _j : Fin N, τ * (cp * Dall) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hPp _) hτ
      _ = ((N : ℝ) * τ) * (cp * Dall) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ T * (cp * Dall) := mul_le_mul_of_nonneg_right hNT (mul_nonneg hcp0 hD0)
  -- (b)
  obtain ⟨KW, hKWd⟩ : ∃ x, ∑ k, ∑ j, (τ * Zt k j + Rt k j) = x := ⟨_, rfl⟩
  have hKW : KW ≤ ckw * Dall := by
    have h := hkw
    rw [hKWd, hsrc] at h
    have h5 : 2 * K ^ 2 * Sχ + 2 * Sφ ≤ 2 * (K ^ 2 + 1) * (Sχ + Sγ + Sφ) := by
      nlinarith [mul_nonneg hK0 hSγ, mul_nonneg hK0 hSφ]
    have h6 : 2 * (K ^ 2 + 1) * (Sχ + Sγ + Sφ) ≤ 2 * (K ^ 2 + 1) * Dall :=
      mul_le_mul_of_nonneg_left hSD (by positivity)
    have h7 : Zζ ≤ Dall := by rw [← hDall]; linarith
    have h8 : ckw * Dall = Dall + T * (cp * Dall) + 2 * (K ^ 2 + 1) * Dall := by
      rw [← hckw]; ring
    linarith
  -- (c)
  have hZsum : ∑ j, τ * Zs j ≤ 2 * K ^ 2 * Sγ + 2 * KW := by
    have h1 : ∀ j, τ * Zs j ≤ 2 * K ^ 2 * (τ * γ j) + 2 * (τ * ∑ k, Zt k j) := fun j => by
      have := mul_le_mul_of_nonneg_left (hZ j) hτ
      linarith
    have e2 : ∑ j, τ * ∑ k, Zt k j = ∑ k, ∑ j, τ * Zt k j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    have h3 : ∑ k, ∑ j, τ * Zt k j ≤ KW := by
      rw [← hKWd]
      exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => by linarith [hRt k j]
    calc ∑ j, τ * Zs j ≤ ∑ j, (2 * K ^ 2 * (τ * γ j) + 2 * (τ * ∑ k, Zt k j)) :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = 2 * K ^ 2 * Sγ + 2 * ∑ j, τ * ∑ k, Zt k j := by
          rw [← hSγd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ 2 * K ^ 2 * Sγ + 2 * KW := by rw [e2]; linarith
  have hSZ : ∑ j, τ * Zs j ≤ cz * Dall := by
    have h1 : 2 * K ^ 2 * Sγ ≤ 2 * K ^ 2 * Dall :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : cz * Dall = 2 * K ^ 2 * Dall + 2 * (ckw * Dall) := by rw [← hcz]; ring
    linarith
  have hM' : eM ≤ ckw * Dall := by
    refine le_trans ?_ hKW
    rw [hM, ← hKWd]
    exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => by
      linarith [mul_nonneg hτ (hZt k j)]
  -- (d)
  have hX' : ∀ i, eX i ≤ cx * Dall := fun i => by
    have e3 : ∑ j : Fin N, τ * (8 * β₁ ^ 2 * g ^ 2 * pI j.castSucc + 4 * χ j
          + 2 * β₁ ^ 2 * g ^ 2 * Zs j + 2 * γ j)
        = 8 * β₁ ^ 2 * g ^ 2 * ∑ j : Fin N, τ * pI j.castSucc + 4 * Sχ
          + 2 * β₁ ^ 2 * g ^ 2 * ∑ j, τ * Zs j + 2 * Sγ := by
      rw [← hSχd, ← hSγd]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hβg : 0 ≤ β₁ ^ 2 * g ^ 2 := by positivity
    have t1 := mul_le_mul_of_nonneg_left hSP (by positivity : (0 : ℝ) ≤ 8 * β₁ ^ 2 * g ^ 2)
    have t2 := mul_le_mul_of_nonneg_left hSZ (by positivity : (0 : ℝ) ≤ 2 * β₁ ^ 2 * g ^ 2)
    have t3 : Sχ ≤ Dall := by linarith
    have t4 : Sγ ≤ Dall := by linarith
    have t5 : Dξ ≤ Dall := by rw [← hDall]; linarith
    have hb : Dξ + ∑ j : Fin N, τ * (8 * β₁ ^ 2 * g ^ 2 * pI j.castSucc + 4 * χ j
          + 2 * β₁ ^ 2 * g ^ 2 * Zs j + 2 * γ j)
        ≤ (7 + 8 * β₁ ^ 2 * g ^ 2 * T * cp + 2 * β₁ ^ 2 * g ^ 2 * cz) * Dall := by
      rw [e3]
      linarith
    calc eX i ≤ _ := hX i
      _ ≤ Real.exp ((1 + 8 * β₁ ^ 2 * g ^ 2 * K ^ 2) * T)
          * ((7 + 8 * β₁ ^ 2 * g ^ 2 * T * cp + 2 * β₁ ^ 2 * g ^ 2 * cz) * Dall) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = cx * Dall := by rw [← hcx]; ring
  have hY' : ∀ i, eY i ≤ cy * Dall := fun i => by
    have t1 := mul_le_mul_of_nonneg_left (hX' i) (by positivity : (0 : ℝ) ≤ 2 * K ^ 2)
    have h2 : cy * Dall = 2 * K ^ 2 * (cx * Dall) + 2 * (cp * Dall) := by rw [← hcy]; ring
    linarith [hY i, hPp i]
  have hXs : Finset.univ.sup' Finset.univ_nonempty eX ≤ cx * Dall :=
    Finset.sup'_le _ _ fun k _ => hX' k
  have hYs : Finset.univ.sup' Finset.univ_nonempty eY ≤ cy * Dall :=
    Finset.sup'_le _ _ fun k _ => hY' k
  have e4 : (cx + cy + cz + ckw) * Dall = cx * Dall + cy * Dall + cz * Dall + ckw * Dall := by
    ring
  linarith

end APosteriori.CoupledFBSDEJ
