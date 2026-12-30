/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.SlopeChain.Candidate
import APosteriori.SlopeChain.Energy

/-!
# The energy of the residual terms of the rotated chain

Over one step of the rotated chain the residuals of the candidate are sums of terms

`ζ_j α_j + V_j(ζ_j) β_j + a_j(ζ_j) ΔW_j + b_j m_j`

with `α_j`, `β_j` of the order `τ²`, `a_j` of the order `τ` and `b_j` bounded. The first two terms
sum to `O(τ)` and the others are martingale increments of variance `O(τ²)`, so the energy of
the sums is of the order `τ`.

## Main definitions

* `stateConst` — the bound of the second moments of the chain.
* `residConst` — the constant of the residual energies, independent of the grid.

## Main statements

* `abs_cosh_step_le`, `abs_sinh_step_le` — the increments of `cosh` and `sinh` over a step.
* `RotatedChain.integral_ζ_sq_le` — the second moments of the chain.
* `RotatedChain.integral_residual_sq_le` — the energy of the sums.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

universe u v w

namespace APosteriori.SlopeChain

open MVFBSDEJ LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ APosteriori.Slope
  MVFBSDEJ.WellPosedness.Enlarged

/-! ### Increments of the hyperbolic functions -/

section Hyperbolic

variable {T h τ : ℝ}

theorem abs_sinh_le_cosh {x : ℝ} (hx : |x| ≤ T) : |Real.sinh x| ≤ Real.cosh T := by
  have h1 : Real.cosh x ≤ Real.cosh T :=
    Real.cosh_le_cosh.2 (hx.trans (le_abs_self T))
  refine (abs_le_of_sq_le_sq ?_ (Real.cosh_pos x).le).trans h1
  rw [Real.cosh_sq]
  linarith

theorem abs_cosh_le_cosh {x : ℝ} (hx : |x| ≤ T) : |Real.cosh x| ≤ Real.cosh T := by
  rw [abs_of_pos (Real.cosh_pos x)]
  exact Real.cosh_le_cosh.2 (hx.trans (le_abs_self T))

variable (h0 : 0 ≤ h - τ) (hτ : 0 ≤ τ) (hT : h ≤ T)
include h0 hτ hT

/-- The first and second order increments of `cosh` and `sinh` over a step. -/
theorem abs_hyperbolic_le (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f x) x) (h1 : ∀ x, |x| ≤ T → |f x| ≤ Real.cosh T)
    (h2 : ∀ x, |x| ≤ T → |f' x| ≤ Real.cosh T) :
    |f (h - τ) - f h| ≤ τ * Real.cosh T ∧
      |f (h - τ) - f h + τ * f' h| ≤ τ ^ 2 * Real.cosh T := by
  have hx : ∀ t ∈ Icc 0 τ, |h - t| ≤ T := fun t ht => by
    rw [abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  have key : ∀ (F F' : ℝ → ℝ), (∀ x, HasDerivAt F (F' x) x) →
      (∀ x, |x| ≤ T → |F' x| ≤ Real.cosh T) → ∀ t ∈ Icc 0 τ,
      |F (h - t) - F h| ≤ Real.cosh T * t := fun F F' hF hF' t ht => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 τ)
      (f := fun t => F (h - t)) (f' := fun t => -F' (h - t)) (C := Real.cosh T)
      (fun u _ => ((hF (h - u)).comp_const_sub h u).hasDerivWithinAt)
      (fun u hu => by rw [norm_neg]; exact hF' _ (hx u hu)) (convex_Icc 0 τ)
      (left_mem_Icc.2 hτ) ht
    simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using this
  refine ⟨by rw [mul_comm]; exact key f f' hf h2 τ (right_mem_Icc.2 hτ), ?_⟩
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 τ)
    (f := fun t => f (h - t) + t * f' h) (f' := fun t => -f' (h - t) + 1 * f' h)
    (C := Real.cosh T * τ)
    (fun u _ => (((hf (h - u)).comp_const_sub h u).add
      ((hasDerivAt_id u).mul_const (f' h))).hasDerivWithinAt)
    (fun u hu => by
      have h3 := key f' f hf' h1 u hu
      rw [Real.norm_eq_abs, one_mul, neg_add_eq_sub, abs_sub_comm]
      exact h3.trans (mul_le_mul_of_nonneg_left hu.2 (Real.cosh_pos T).le))
    (convex_Icc 0 τ) (left_mem_Icc.2 hτ) (right_mem_Icc.2 hτ)
  simp only [Real.norm_eq_abs, sub_zero, zero_mul, add_zero, abs_of_nonneg hτ] at this
  calc _ = |f (h - τ) + τ * f' h - f h| := by ring_nf
    _ ≤ _ := this
    _ = _ := by ring

theorem abs_cosh_step_le : |Real.cosh (h - τ) - Real.cosh h| ≤ τ * Real.cosh T ∧
    |Real.cosh (h - τ) - Real.cosh h + τ * Real.sinh h| ≤ τ ^ 2 * Real.cosh T :=
  abs_hyperbolic_le h0 hτ hT _ _ Real.hasDerivAt_cosh Real.hasDerivAt_sinh
    (fun _ => abs_cosh_le_cosh) fun _ => abs_sinh_le_cosh

theorem abs_sinh_step_le : |Real.sinh (h - τ) - Real.sinh h| ≤ τ * Real.cosh T ∧
    |Real.sinh (h - τ) - Real.sinh h + τ * Real.cosh h| ≤ τ ^ 2 * Real.cosh T :=
  abs_hyperbolic_le h0 hτ hT _ _ Real.hasDerivAt_sinh Real.hasDerivAt_cosh
    (fun _ => abs_sinh_le_cosh) fun _ => abs_cosh_le_cosh

end Hyperbolic

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {S : SlopeCoeff T}
  {N : ℕ} {g : ℝ → ℝ} {B : ℝ}

/-- The bound `2 M + 2 ((|a| + T B) cosh T)² + T` of the second moments of the chain, for an initial
datum of second moment `M` and a terminal field with value `a` at `0`. -/
noncomputable def stateConst (T B a M : ℝ) : ℝ :=
  2 * M + 2 * ((|a| + T * B) * Real.cosh T) ^ 2 + T

/-- The constant of the residual energies: it depends on the coefficients, the bound `B` of the
scheme, the value `a` of the terminal field at `0` and the second moment `M` of the initial
datum, not on the grid. -/
noncomputable def residConst (S : SlopeCoeff T) (B a M : ℝ) : ℝ :=
  Real.cosh T ^ 2 * (2 * T ^ 3 * (8 * stateConst T B a M + 2 * (|a| + T * B) ^ 2)
    + 2 * T * (8 * T + 16 * SlopeScheme.slopeLip S B ^ 2))

namespace RotatedChain

variable {𝒮 : SlopeScheme S N g B} {D : LevyDriver.{u, v, w} P 1 (0 : Measure E)} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {hτ : 0 < T / N} {ξ₀ : Ω → ℝ}
  (Γ : RotatedChain 𝒮 D h𝒢₀ hind₀ hτ ξ₀) (hξ : MemLp ξ₀ 2 P)
  (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀)

theorem integral_noise_sq (i : Fin N) :
    ∫ ω, cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω ^ 2 ∂P = T / N := by
  have h := integral_map (f := fun w : ℝ => w ^ 2)
    (memLp_cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i).1.aemeasurable
    (by fun_prop : Measurable fun w : ℝ => w ^ 2).aestronglyMeasurable
  rw [← h, map_cellNoise₁, LevyStochCalc.Brownian.Martingale.gaussianReal_second_moment,
    Real.coe_toNNReal _ hτ.le]

include hξ hξm

/-- A bounded multiple of the noise is centred given the past. -/
theorem condExp_mul_noise {a : ℝ → ℝ} (ha : Continuous a) {K : ℝ} (hK : ∀ y, |a y| ≤ K)
    (i : Fin N) :
    P[fun ω => a (Γ.ζ i.castSucc ω) * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i ω
      | (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] =ᵐ[P] 0 := by
  have h1 := ha.comp_stronglyMeasurable (Γ.stronglyMeasurable_ζ hξ hξm i.castSucc)
  refine (Γ.condExp_comp hξ hξm i (φ := fun q => a q.1 * q.2)
    ((ha.comp continuous_fst).mul continuous_snd).measurable
    ((memLp_mul_noise h1 fun ω => hK _).integrable one_le_two)).trans (ae_of_all _ fun ω => ?_)
  change ∫ n, a (Γ.ζ i.castSucc ω) * n ∂gaussianReal 0 (T / N).toNNReal = 0
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

/-- The second moments of the chain are bounded uniformly in the grid. -/
theorem integral_ζ_sq_le (j : Fin (N + 1)) :
    ∫ ω, Γ.ζ j ω ^ 2 ∂P ≤ stateConst T B (g 0) (∫ ω, ξ₀ ω ^ 2 ∂P) := by
  have hT := horizon_nonneg hτ
  set 𝒟 := levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N
  have hv : ∀ i : Fin N, StronglyMeasurable[𝒟.ℱ i.castSucc] fun ω => 𝒮.vol i (Γ.ζ i.castSucc ω) :=
    fun i => (𝒮.continuous_vol hT i.isLt).comp_stronglyMeasurable (Γ.stronglyMeasurable_ζ hξ hξm _)
  have h := (martingale_energy (P := P) 𝒟.le_ambient 𝒟.mono (Γ.memLp_ζ hξ hξm 0)
    (Γ.stronglyMeasurable_ζ hξ hξm 0) Γ.ζ_succ (q := T / N)
    (fun i => memLp_mul_noise (hv i) fun ω => 𝒮.abs_vol_le hT i.isLt _)
    (fun i => ((hv i).mono (𝒟.mono (Fin.castSucc_lt_succ (i := i)).le)).mul
      (stronglyMeasurable_cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i))
    (fun i => Γ.condExp_mul_noise hξ hξm (𝒮.continuous_vol hT i.isLt)
      (𝒮.abs_vol_le hT i.isLt) i)
    (fun i => by
      refine le_of_le_of_eq ?_ (integral_noise_sq (𝒢₀ := 𝒢₀) (D := D) (h𝒢₀ := h𝒢₀)
        (hind₀ := hind₀) (hτ := hτ) i)
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (memLp_cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ i).integrable_sq (ae_of_all _ fun ω => ?_)
      change (_ * _) ^ 2 ≤ _
      rw [mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (𝒮.abs_vol_le hT i.isLt _)) j).2.2
  have h1 := Γ.integral_ζ_zero_sq_le hξ
  have h2 : (j : ℕ) * (T / N) ≤ T := by
    have hj : ((j : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.lt_succ_iff.1 j.isLt)
    have hN : (N : ℝ) ≠ 0 := fun h => by simp [h] at hτ
    calc (j : ℕ) * (T / N) ≤ N * (T / N) := mul_le_mul_of_nonneg_right hj hτ.le
      _ = T := mul_div_cancel₀ T hN
  unfold stateConst
  linarith

/-- **The energy of sums of residual terms** `ζ_j α_j + V_j(ζ_j) β_j + a_j(ζ_j) ΔW_j + b_j m_j` with
`|α_j|, |β_j| ≤ τ² cosh T`, `|a_j| ≤ 2 τ cosh T` and `|b_j| ≤ cosh T`. -/
theorem integral_residual_sq_le {α β b : Fin N → ℝ} {a : Fin N → ℝ → ℝ}
    (hα : ∀ j, |α j| ≤ (T / N) ^ 2 * Real.cosh T) (hβ : ∀ j, |β j| ≤ (T / N) ^ 2 * Real.cosh T)
    (hb : ∀ j, |b j| ≤ Real.cosh T) (hac : ∀ j, Continuous (a j))
    (ha : ∀ j y, |a j y| ≤ 2 * (T / N) * Real.cosh T) (k : Fin (N + 1)) :
    ∫ ω, cum (fun j : Fin N => (Γ.ζ j.castSucc ω * α j + 𝒮.V j (Γ.ζ j.castSucc ω) * β j)
        + (a j (Γ.ζ j.castSucc ω) * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j ω + b j * Γ.dM j ω)) k ^ 2 ∂P
      ≤ residConst S B (g 0) (∫ ω, ξ₀ ω ^ 2 ∂P) * (T / N) := by
  have hT := horizon_nonneg hτ
  have hB := 𝒮.B_nonneg
  set 𝒟 := levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N
  set κ := Real.cosh T with hκ
  have hκ0 : 0 < κ := Real.cosh_pos T
  set M := stateConst T B (g 0) (∫ ω, ξ₀ ω ^ 2 ∂P) with hM
  set R := |g 0| + T * B with hR
  have hR0 : 0 ≤ R := by positivity
  set L := SlopeScheme.slopeLip S B with hL
  have hN : (N : ℝ) ≠ 0 := fun h => by simp [h] at hτ
  have hNτ : (N : ℝ) * (T / N) = T := mul_div_cancel₀ T hN
  have hτT := step_le hT N
  set τ := T / N with hτd
  have hM0 : 0 ≤ M := (integral_nonneg fun _ => sq_nonneg _).trans (Γ.integral_ζ_sq_le hξ hξm 0)
  have hζ := Γ.memLp_ζ hξ hξm
  have hV := Γ.memLp_V hξ hξm
  have ham : ∀ j : Fin N, StronglyMeasurable[𝒟.ℱ j.castSucc] fun ω => a j (Γ.ζ j.castSucc ω) :=
    fun j => (hac j).comp_stronglyMeasurable (Γ.stronglyMeasurable_ζ hξ hξm _)
  have hdW := fun j : Fin N => memLp_cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j
  have hadW : ∀ j : Fin N, MemLp (fun ω => a j (Γ.ζ j.castSucc ω)
      * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j ω) 2 P := fun j =>
    memLp_mul_noise (ham j) fun ω => ha j _
  have hbM : ∀ j : Fin N, MemLp (fun ω => b j * Γ.dM j ω) 2 P := fun j =>
    (Γ.memLp_dM hξ hξm j).const_mul _
  refine (integral_cum_add_sq_le (P := P) 𝒟.le_ambient 𝒟.mono
    (d := fun j ω => Γ.ζ j.castSucc ω * α j + 𝒮.V j (Γ.ζ j.castSucc ω) * β j)
    (m := fun j ω => a j (Γ.ζ j.castSucc ω) * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j ω + b j * Γ.dM j ω)
    (δ := τ ^ 4 * κ ^ 2 * (8 * M + 2 * R ^ 2)) (q := τ ^ 2 * κ ^ 2 * (8 * T + 16 * L ^ 2))
    (fun j => ((hζ j.castSucc).mul_const _).add ((hV j.castSucc).mul_const _)) (fun j => ?_)
    (fun j => (hadW j).add (hbM j)) (fun j => ?_) (fun j => ?_) (fun j => ?_) (by positivity)
    k).trans ?_
  · have h1 : ∀ ω, (Γ.ζ j.castSucc ω * α j + 𝒮.V j (Γ.ζ j.castSucc ω) * β j) ^ 2
        ≤ τ ^ 4 * κ ^ 2 * (8 * Γ.ζ j.castSucc ω ^ 2 + 2 * R ^ 2) := fun ω => by
      set y := Γ.ζ j.castSucc ω
      have h2 := 𝒮.abs_V_le hT j.isLt.le y
      have h3 : |y * α j + 𝒮.V j y * β j| ≤ τ ^ 2 * κ * (2 * |y| + R) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h4 := mul_le_mul_of_nonneg_left (hα j) (abs_nonneg y)
        have h5 := mul_le_mul h2 (hβ j) (abs_nonneg _) (by positivity)
        linarith
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans ?_
      have h6 : (2 * |y| + R) ^ 2 ≤ 8 * y ^ 2 + 2 * R ^ 2 := by
        nlinarith [sq_nonneg (2 * |y| - R), sq_abs y]
      calc (τ ^ 2 * κ * (2 * |y| + R)) ^ 2 = τ ^ 4 * κ ^ 2 * (2 * |y| + R) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
    have hz := (hζ j.castSucc).integrable_sq
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (((hz.const_mul 8).add (integrable_const (2 * R ^ 2))).const_mul _)
      (ae_of_all _ h1)).trans ?_
    change ∫ ω, τ ^ 4 * κ ^ 2 * (8 * Γ.ζ j.castSucc ω ^ 2 + 2 * R ^ 2) ∂P ≤ _
    rw [integral_const_mul, integral_add (hz.const_mul 8) (integrable_const _),
      integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := Γ.integral_ζ_sq_le hξ hξm j.castSucc
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  · exact (((ham j).mono (𝒟.mono (Fin.castSucc_lt_succ (i := j)).le)).mul
      (stronglyMeasurable_cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j)).add
        ((Γ.stronglyMeasurable_dM hξ hξm j).const_mul _)
  · have h1 := condExp_add ((hadW j).integrable one_le_two) ((hbM j).integrable one_le_two)
      (𝒟.ℱ j.castSucc)
    have h2 : P[fun ω => b j * Γ.dM j ω | 𝒟.ℱ j.castSucc]
        =ᵐ[P] b j • P[Γ.dM j | 𝒟.ℱ j.castSucc] := condExp_smul (b j) (Γ.dM j) _
    refine h1.trans ?_
    filter_upwards [Γ.condExp_mul_noise hξ hξm (hac j) (ha j) j, h2, Γ.condExp_dM hξ hξm j]
      with ω e1 e2 e3
    rw [Pi.add_apply, e1, e2, Pi.smul_apply, e3]
    simp
  · have h1 : ∀ ω, (a j (Γ.ζ j.castSucc ω) * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j ω
        + b j * Γ.dM j ω) ^ 2 ≤ 8 * τ ^ 2 * κ ^ 2 * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j ω ^ 2
          + 2 * κ ^ 2 * Γ.dM j ω ^ 2 := fun ω => by
      set y := Γ.ζ j.castSucc ω
      set n := cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j ω
      set μ := Γ.dM j ω
      have h2 : a j y ^ 2 ≤ (2 * τ * κ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha j y) 2
      have h3 : b j ^ 2 ≤ κ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb j) 2
      nlinarith [sq_nonneg (a j y * n - b j * μ), mul_le_mul_of_nonneg_right h2 (sq_nonneg n),
        mul_le_mul_of_nonneg_right h3 (sq_nonneg μ)]
    have i1 := (hdW j).integrable_sq
    have i2 := (Γ.memLp_dM hξ hξm j).integrable_sq
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((i1.const_mul _).add (i2.const_mul _)) (ae_of_all _ h1)).trans ?_
    change ∫ ω, (8 * τ ^ 2 * κ ^ 2 * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j ω ^ 2
          + 2 * κ ^ 2 * Γ.dM j ω ^ 2) ∂P ≤ _
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_noise_sq]
    have h4 := mul_le_mul_of_nonneg_left (Γ.integral_dM_sq_le hξ hξm j)
      (by positivity : 0 ≤ 2 * κ ^ 2)
    have h5 := mul_le_mul_of_nonneg_left hτT (by positivity : 0 ≤ 8 * τ ^ 2 * κ ^ 2)
    calc _ ≤ 8 * τ ^ 2 * κ ^ 2 * T + 2 * κ ^ 2 * (8 * L ^ 2 * τ ^ 2) := add_le_add h5 h4
      _ = _ := by ring
  · have e1 : (N : ℝ) ^ 2 * (τ ^ 4 * κ ^ 2 * (8 * M + 2 * R ^ 2))
        = T ^ 2 * τ * κ ^ 2 * (8 * M + 2 * R ^ 2) * τ := by
      rw [← hNτ]; ring
    have e2 : (N : ℝ) * (τ ^ 2 * κ ^ 2 * (8 * T + 16 * L ^ 2))
        = T * τ * κ ^ 2 * (8 * T + 16 * L ^ 2) := by
      conv_rhs => rw [show T * τ = (N : ℝ) * τ * τ by rw [hNτ]]
      ring
    have h1 := mul_le_mul_of_nonneg_left hτT
      (by positivity : 0 ≤ T ^ 2 * τ * κ ^ 2 * (8 * M + 2 * R ^ 2))
    rw [e1, e2]
    have e3 : residConst S B (g 0) (∫ ω, ξ₀ ω ^ 2 ∂P) * τ
        = 2 * (T ^ 2 * τ * κ ^ 2 * (8 * M + 2 * R ^ 2) * T)
          + 2 * (T * τ * κ ^ 2 * (8 * T + 16 * L ^ 2)) := by
      simp only [residConst, ← hκ, ← hM, ← hR, ← hL]
      ring
    rw [e3]
    linarith

end RotatedChain

end APosteriori.SlopeChain
