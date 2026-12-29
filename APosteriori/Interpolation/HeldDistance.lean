/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Interpolation.HeldStability

/-!
# The distance of a held interpolation to a solution

Under Assumptions 2.2–2.5 and 5.4, the distance in `𝒮` between a solution and a held interpolation
with error `e` on the uniform grid with step `τ` is at most `K (τ + ω(τ)² + e)` for small `τ`, with
`ω` the time modulus of the coefficients and `K` independent of the grid and of the interpolation.

## Main statements

* `IsHeldInterp.supSize_sub_le` — the distance by the step, the modulus, the error and itself.
* `exists_supSize_sub_held_le` — the distance by the step, the modulus and the error.
-/

open MeasureTheory ProbabilityTheory Filter Topology WithLp
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver MVFBSDEJ.WellPosedness.System
  APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
  MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.Law MVFBSDEJ.WellPosedness.BrownianPoisson
  MVFBSDEJ.WellPosedness

universe u v w

section Absorption

/-- The sum of the residual bounds over the cells, with `t` the step, `ω²` the squared modulus
`o`, and `W = ∑_i t ε_i`. -/
theorem sum_residual_bound_le {N : ℕ} {t o l κ B e TT : ℝ≥0∞} {ε : ℕ → ℝ≥0∞}
    (hTT : ∑ _i ∈ Finset.range N, t = TT) :
    ∑ i ∈ Finset.range N, t * (l * (2 * (κ * t * ((l + 1) * ε i + 2 * B)) + 2 * e)
        + 24 * o * (1 + 2 * ε i))
      ≤ (t + o) * ((2 * l * κ * (l + 1) + 48) * ∑ i ∈ Finset.range N, t * ε i
          + (4 * l * κ * B * TT + 24 * TT)) + 2 * l * TT * e := by
  have h1 : ∀ i, t * (l * (2 * (κ * t * ((l + 1) * ε i + 2 * B)) + 2 * e)
        + 24 * o * (1 + 2 * ε i))
      = (t * (2 * l * κ * (l + 1)) + o * 48) * (t * ε i)
        + (t * (4 * l * κ * B) + o * 24 + 2 * l * e) * t := fun i => by ring
  simp_rw [h1]
  have h2 : ∑ _i ∈ Finset.range N, (t * (4 * l * κ * B) + o * 24 + 2 * l * e) * t
      = (t * (4 * l * κ * B) + o * 24 + 2 * l * e) * TT := by rw [← Finset.mul_sum, hTT]
  rw [Finset.sum_add_distrib, h2, ← Finset.mul_sum (f := fun i => t * ε i)]
  set W := ∑ i ∈ Finset.range N, t * ε i
  calc _ = t * (2 * l * κ * (l + 1) * W + 4 * l * κ * B * TT) + o * (48 * W + 24 * TT)
        + 2 * l * TT * e := by ring
    _ ≤ (t + o) * (2 * l * κ * (l + 1) * W + 4 * l * κ * B * TT) + (t + o) * (48 * W + 24 * TT)
        + 2 * l * TT * e := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = _ := by ring

/-- **The absorption of the distance**: if `S ≤ A (2 e + ρ (p W + q) + r e)` is finite with
`W ≤ w (2 M + 2 S) + 2 τ₁ e`, `τ₁ ≤ w` and `A p w ρ ≤ 1/4`, then
`S ≤ 2 [(A (2 + r) + 1) e + A (2 p w M + q) ρ]`. -/
theorem absorb_distance {S A e ρ p W q r w M τ₁ : ℝ≥0∞} (hS : S ≠ ⊤)
    (h : S ≤ A * (2 * e + (ρ * (p * W + q) + r * e))) (hW : W ≤ w * (2 * M + 2 * S) + 2 * τ₁ * e)
    (hτ : τ₁ ≤ w) (hsmall : A * p * w * ρ ≤ 1 / 4) :
    S ≤ 2 * ((A * (2 + r) + 1) * e + A * (2 * p * w * M + q) * ρ) := by
  refine le_two_mul_of_le_add_half hS ?_
  have h2 : (2 : ℝ≥0∞) * (1 / 4) = 1 / 2 := by
    rw [mul_one_div, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, one_div,
      ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by norm_num) (by norm_num), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  calc S ≤ A * (2 * e + (ρ * (p * (w * (2 * M + 2 * S) + 2 * w * e) + q) + r * e)) := by
        refine h.trans ?_
        gcongr
        exact hW.trans (by gcongr)
    _ = (A * (2 + r)) * e + A * (2 * p * w * M + q) * ρ + 2 * (A * p * w * ρ) * S
          + 2 * (A * p * w * ρ) * e := by ring
    _ ≤ (A * (2 + r)) * e + A * (2 * p * w * M + q) * ρ + 2 * (1 / 4) * S + 2 * (1 / 4) * e := by
        gcongr
    _ = (A * (2 + r)) * e + A * (2 * p * w * M + q) * ρ + 1 / 2 * S + 1 / 2 * e := by rw [h2]
    _ ≤ (A * (2 + r)) * e + A * (2 * p * w * M + q) * ρ + 1 / 2 * S + 1 * e := by
        gcongr
        exact ENNReal.half_le_self
    _ = _ := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one]
        ring

end Absorption

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] {P : Measure Ω} [IsProbabilityMeasure P] {n m d : ℕ}
  {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T L : ℝ} {N : ℕ}
  [MeasurableSpace.CountablyGenerated E] {C : Coeffs ν n m d}
  {θ : ℕ → Ω → TupleH ν n m d} {e : ℝ≥0∞} {x₀ : Fin n → Ω → ℝ} {b : Fin n → Ω → ℝ → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {σ : Fin n → ℝ → Ω → Fin d → ℝ} {η : Fin n → ℝ → Ω → E → ℝ}
  {y₀ : Fin m → Ω → ℝ} {φ : Fin m → Ω → ℝ → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}
  {ξ₀ : Fin n → Ω → ℝ} {X' : Fin n → ℝ → Ω → ℝ} {Y' : Fin m → ℝ → Ω → ℝ}
  {Z' : Fin m → ℝ → Ω → Fin d → ℝ} {U' : Fin m → ℝ → Ω → E → ℝ} {γ' : Fin n → ℝ → Ω → E → ℝ}
  {cG α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}

/-- **The distance of a held interpolation to a solution by the size of the nodal tuples**: with
`A` the stability constant, `λ = 20 L²`, `κ = 3 (T + d + 1)`, `ρ = τ + ω(τ)²` and
`W = ∑_i τ 𝔼|θ_i|²_H`, the distance is finite and at most
`A [2 e + ρ ((2 λ κ (λ + 1) + 48) W + 4 λ κ B T + 24 T) + 2 λ T e]`. -/
theorem IsHeldInterp.supSize_sub_le (hS : Solves D ℱ hℱW hℱN T C ξ₀ X' Y' Z' U' γ')
    (h : IsHeldInterp D ℱ hℱW hℱN T N C θ e x₀ b X σ η y₀ φ Y Z U)
    (hx : ∫⁻ ω, esq (fun a => ξ₀ a ω - x₀ a ω) ∂P ≤ e) (𝒲 : D.CrossWitness ℱ)
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    (hN : 0 < N) (hC : CoeffBorel T C) (hg : ∀ ρ, Measurable fun x => C.g x ρ)
    (horig : CoeffOrigin T C) (hL : DiagonalLipschitzH ℱ P T L C)
    (hLn : ∀ i < N, APosteriori.DiagonalLipschitzHAt ℱ P (gridPt T N i) L C) {B : ℝ≥0∞}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, originSq C t ≤ B) (hLT : TerminalLipschitz ℱ P T L C.g)
    (hcG : 0 ≤ cG) (hGf : n ≤ m → GCoerciveForward (GX G) cG)
    (hGb : m ≤ n → GCoerciveBackward (GX G) cG) (hconst : Constants n m α β₁ β₂)
    (hM : DiagonalMonotone ℱ P T G β₁ β₂ C) (hMT : TerminalMonotone ℱ P T G α C.g) :
    supSize P ν T (fun a t ω => X' a t ω - X a t ω) (fun c t ω => Y' c t ω - Y c t ω)
        (fun c t ω j => Z' c t ω j - Z c t ω j) (fun c t ω x => U' c t ω x - U c t ω x) ≠ ⊤
    ∧ supSize P ν T (fun a t ω => X' a t ω - X a t ω) (fun c t ω => Y' c t ω - Y c t ω)
        (fun c t ω j => Z' c t ω j - Z c t ω j) (fun c t ω x => U' c t ω x - U c t ω x)
      ≤ ENNReal.ofReal (aprioriConst T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖ cG α β₁ β₂ 1)
        * (2 * e + ((ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2)
          * ((2 * ENNReal.ofReal (20 * L ^ 2) * (3 * (ENNReal.ofReal T + d + 1))
              * (ENNReal.ofReal (20 * L ^ 2) + 1) + 48)
            * (∑ i ∈ Finset.range N,
                ENNReal.ofReal (T / N) * ∫⁻ ω, ENNReal.ofReal (channelSq (θ i ω)) ∂P)
            + (4 * ENNReal.ofReal (20 * L ^ 2) * (3 * (ENNReal.ofReal T + d + 1)) * B
              * ENNReal.ofReal T + 24 * ENNReal.ofReal T))
          + 2 * ENNReal.ofReal (20 * L ^ 2) * ENNReal.ofReal T * e)) := by
  have hY := h.linearBSDEJ hT
  have hΘ := h.progTuple hT
  obtain ⟨hXe, hYe⟩ := h.energy_ne_top 𝒲 hℱ0 hnull hT
  have hL2 := hL.diagonalLipschitz
  have hF := hΘ.forcing_coeff hXe hYe (fun a => (h.fwd a).memLp ⟨hT.le, le_rfl⟩)
    (hC.crossEval hΘ) horig hL2 hLT.two_mul hg
  have hζ : ∀ c, MemLp (fun ω => Y c T ω - terminalVal P T C X c ω) 2 P := fun c =>
    ((h.bwd c).memLp ⟨hT.le, le_rfl⟩).sub (hF.qg_sq c)
  have hO := (lintegral_originSq_lt_top horig).ne
  refine ⟨(hS.supSize_sub_lt_top (solvesForced_of_linear h.fwd hY hC hg 𝒲 hℱ0 hnull hT hL2 hO
    (fun c => ((h.bwd c).X_adapted T).stronglyMeasurable) hζ) 𝒲 hℱ0 hnull hT).ne, ?_⟩
  refine (hS.supSize_sub_linear_le h.fwd hY hC hg 𝒲 hℱ0 hnull hT hL2 hO
    (fun c => ((h.bwd c).X_adapted T).stronglyMeasurable) hζ hLT.two_mul hcG hGf hGb hconst hM
    hMT).trans (mul_le_mul_right ?_ _)
  have hres := (h.sum_residual_le 𝒲 hℱ0 hnull hT hN hC hL hLn hB).trans
    (sum_residual_bound_le (sum_ofReal_step T hN))
  have ht : ∫⁻ ω, esq (fun c => terminalVal P T C X c ω - Y c T ω) ∂P ≤ e := by
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h.Y_term
    unfold esq
    exact Finset.sum_congr rfl fun c _ => by rw [← nnnorm_neg, neg_sub]
  unfold dataSize
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add hx ht) hres) |>.trans
    (le_of_eq (by rw [two_mul e]))
  ring

/-- **The distance of a held interpolation to a solution.** Let `Θ'` solve the system under
Assumptions 2.2–2.5 and 5.4, with Assumption 2.3 at every node. There are `K < ∞` and `τ₀ > 0` such
that on every uniform grid with step `τ < τ₀` and for every held interpolation `Θ` with error `e`
whose initial value is within `e` of that of `Θ'`, the distance in `𝒮` of `Θ` to `Θ'` is at most
`K (τ + ω(τ)² + e)`. -/
theorem exists_supSize_sub_held_le (hS : Solves D ℱ hℱW hℱN T C ξ₀ X' Y' Z' U' γ')
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    (hC : CoeffBorel T C) (hg : ∀ ρ, Measurable fun x => C.g x ρ) (horig : CoeffOrigin T C)
    (hL : DiagonalLipschitzH ℱ P T L C)
    (hLn : ∀ N : ℕ, ∀ i < N, APosteriori.DiagonalLipschitzHAt ℱ P (gridPt T N i) L C)
    (hreg : CoeffTimeRegular T C) (hLT : TerminalLipschitz ℱ P T L C.g) (hcG : 0 ≤ cG)
    (hGf : n ≤ m → GCoerciveForward (GX G) cG) (hGb : m ≤ n → GCoerciveBackward (GX G) cG)
    (hconst : Constants n m α β₁ β₂) (hM : DiagonalMonotone ℱ P T G β₁ β₂ C)
    (hMT : TerminalMonotone ℱ P T G α C.g) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ N : ℕ, 0 < N → T / N < τ₀ →
      ∀ (θ : ℕ → Ω → TupleH ν n m d) (e : ℝ≥0∞) (x₀ : Fin n → Ω → ℝ) (b : Fin n → Ω → ℝ → ℝ)
        (X : Fin n → ℝ → Ω → ℝ) (σ : Fin n → ℝ → Ω → Fin d → ℝ) (η : Fin n → ℝ → Ω → E → ℝ)
        (y₀ : Fin m → Ω → ℝ) (φ : Fin m → Ω → ℝ → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
        (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
        IsHeldInterp D ℱ hℱW hℱN T N C θ e x₀ b X σ η y₀ φ Y Z U →
        ∫⁻ ω, esq (fun a => ξ₀ a ω - x₀ a ω) ∂P ≤ e →
        supSize P ν T (fun a t ω => X' a t ω - X a t ω) (fun c t ω => Y' c t ω - Y c t ω)
            (fun c t ω j => Z' c t ω j - Z c t ω j) (fun c t ω x => U' c t ω x - U c t ω x)
          ≤ K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2 + e) := by
  obtain ⟨B, hBt, hB⟩ := hreg.exists_originSq_le
  set A := ENNReal.ofReal
    (aprioriConst T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖ cG α β₁ β₂ 1)
  set l := ENNReal.ofReal (20 * L ^ 2) with hl
  set TT := ENNReal.ofReal T with hTT
  set κ : ℝ≥0∞ := 3 * (TT + d + 1) with hκ
  set p := 2 * l * κ * (l + 1) + 48 with hp
  set q := 4 * l * κ * B * TT + 24 * TT with hq
  set M := supSize P ν T X' Y' Z' U' with hMdef
  have hMt : M ≠ ⊤ := (supSize_lt_top_of_linear hS.fwd hS.bwd 𝒲 hℱ0 hnull hT).ne
  have hlt : l ≠ ⊤ := ENNReal.ofReal_ne_top
  have hTt : TT ≠ ⊤ := ENNReal.ofReal_ne_top
  have hAt : A ≠ ⊤ := ENNReal.ofReal_ne_top
  have hκt : κ ≠ ⊤ := by finiteness
  have hpt : p ≠ ⊤ := by finiteness
  have hqt : q ≠ ⊤ := by finiteness
  have hAw : A * p * (2 * TT + 1) ≠ ⊤ := by finiteness
  -- the small steps
  have hlim : Tendsto (fun τ => A * p * (2 * TT + 1) * (ENNReal.ofReal τ + timeModulus T C τ ^ 2))
      (𝓝[>] 0) (𝓝 (A * p * (2 * TT + 1) * (ENNReal.ofReal 0 + 0 ^ 2))) := by
    refine ENNReal.Tendsto.const_mul (Tendsto.add ?_ ?_) (Or.inr hAw)
    · exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact ENNReal.Tendsto.pow hreg
  rw [ENNReal.ofReal_zero, zero_pow two_ne_zero, add_zero, mul_zero] at hlim
  obtain ⟨τ₀, hτ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hlim (Iio_mem_nhds (show (0 : ℝ≥0∞) < 1 / 4 by simp)))
  set K := 2 * (A * (2 + 2 * l * TT) + 1 + A * (2 * p * (2 * TT + 1) * M + q)) with hK
  refine ⟨K, by finiteness, τ₀, hτ₀, ?_⟩
  intro N hN hNτ θ e x₀ b X σ η y₀ φ Y Z U h hx
  have hτ0 : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  have hsm : A * p * (2 * TT + 1) * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2)
      ≤ 1 / 4 := le_of_lt (Set.mem_preimage.mp (hsub ⟨hτ0, hNτ⟩))
  obtain ⟨hSt, hle⟩ := h.supSize_sub_le hS hx 𝒲 hℱ0 hnull hT hN hC hg horig hL (hLn N) hB hLT hcG
    hGf hGb hconst hM hMT
  have hW := h.sum_node_le hT hN hS.progTuple
  refine (absorb_distance hSt hle hW ?_ hsm).trans ?_
  · rw [two_mul]
    exact le_self_add.trans le_self_add
  · set ρ := ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2
    calc _ ≤ 2 * ((A * (2 + 2 * l * TT) + 1) * (ρ + e)
          + A * (2 * p * (2 * TT + 1) * M + q) * (ρ + e)) := by
          gcongr
          · exact le_add_self
          · exact le_self_add
      _ = K * (ρ + e) := by rw [hK]; ring

end APosteriori
