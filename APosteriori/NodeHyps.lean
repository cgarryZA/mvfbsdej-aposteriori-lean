/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.System.DiagonalLipschitzH
import APosteriori.Grid
import APosteriori.WellPosedness.System.Tuple

/-!
# The structural hypotheses at the grid nodes

Assumptions 2.3 and 2.5 of the a-posteriori paper, those of the well-posedness paper, impose their
interior conditions for almost every `t ∈ [0, T]`. The Euler scheme evaluates the coefficients at
the nodes `t_i = i T / N` of the uniform grid, a Lebesgue-null set, and Convention 3.1 imposes the
interior conditions at the nodes themselves. The two interior conditions at a fixed time `t` are:

* `DiagonalLipschitzHAt ℱ P t L C` — for any two strongly `ℱ_t`-measurable square-integrable
  tuples `Θ, Θ'` with laws `μ, μ'`, almost surely
  `|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)} + W₂(μ, μ'))`,
  with `W₂` the 2-Wasserstein distance of the Hilbert norm of `H`;
* `DiagonalMonotoneAt ℱ P t G β₁ β₂ C` — for any two such tuples, the interior inequality of
  Assumption 2.5 `𝔼[⟨δb, Gᵀ δY⟩ + ⟨δσ, Gᵀ δZ⟩_F − ⟨δf, G δX⟩ + ∫_E ⟨δh(e), Gᵀ δU(e)⟩ ν(de)]
    ≤ −β₁ 𝔼[|Gᵀ δY|² + |Gᵀ δZ|²_F + ‖Gᵀ δU‖²_{L²(ν)}] − β₂ 𝔼|G δX|²`.

`DiagonalLipschitzH` and `DiagonalMonotone` are these conditions for almost every `t ∈ [0, T]`.
`NodeHyps` bundles, for the uniform grid with `N` steps, the two conditions at every node `t_i`,
`i < N`, at which the scheme evaluates the interior coefficients, together with the terminal
conditions: the terminal half of Assumption 2.3 and the terminal half of Assumption 2.5.

## Main definitions

* `DiagonalLipschitzHAt` — Assumption 2.3, interior, at a fixed time.
* `DiagonalMonotoneAt` — Assumption 2.5, interior, at a fixed time.
* `NodeHyps` — Convention 3.1: the interior conditions at the grid nodes, and the terminal ones.

## Main statements

* `diagonalLipschitzH_iff_ae_at`, `diagonalMonotone_iff_ae_at` — the a.e.-`t` conditions are the
  fixed-time conditions for almost every `t ∈ [0, T]`.
* `DiagonalLipschitzHAt.mono` — the fixed-time Lipschitz condition is monotone in its constant.
* `gridPt_mem_Ico` — the nodes `t_i`, `i < N`, lie in `[0, T)`.
* `NodeHyps.of_forall_Ico` — the fixed-time conditions at every `t ∈ [0, T)` give `NodeHyps` for
  every grid.
-/

open MeasureTheory Filter MVFBSDEJ.Law MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **Assumption 2.3, interior, at the time `t`**: for any two strongly `ℱ_t`-measurable
square-integrable tuples `Θ, Θ'` with laws `μ, μ'`, almost surely
`|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)} + W₂(μ, μ'))`,
the coefficients evaluated at `t` and `W₂` the 2-Wasserstein distance of the Hilbert norm of
`H`. -/
def DiagonalLipschitzHAt (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (P : Measure Ω)
    [IsProbabilityMeasure P] (t L : ℝ) (C : Coeffs ν n m d) : Prop :=
  ∀ Θ Θ' : Ω → TupleH ν n m d,
    StronglyMeasurable[ℱ t] Θ → StronglyMeasurable[ℱ t] Θ' → MemLp Θ 2 P → MemLp Θ' 2 P →
    ∀ᵐ ω ∂P, ‖C.b t (Θ ω) (lawP2 P Θ) - C.b t (Θ' ω) (lawP2 P Θ')‖
        + ‖C.σ t (Θ ω) (lawP2 P Θ) - C.σ t (Θ' ω) (lawP2 P Θ')‖
        + ‖C.h t (Θ ω) (lawP2 P Θ) - C.h t (Θ' ω) (lawP2 P Θ')‖
        + ‖C.f t (Θ ω) (lawP2 P Θ) - C.f t (Θ' ω) (lawP2 P Θ')‖
      ≤ L * (tupleNorm (Θ ω - Θ' ω) + w2H (lawP2 P Θ) (lawP2 P Θ'))

/-- **Assumption 2.5, interior, at the time `t`**: for any two strongly `ℱ_t`-measurable
square-integrable tuples with laws `μ, μ'`, the coefficients evaluated at `t`,
`𝔼[⟨δb, Gᵀ δY⟩ + ⟨δσ, Gᵀ δZ⟩_F − ⟨δf, G δX⟩ + ∫_E ⟨δh(e), Gᵀ δU(e)⟩ ν(de)]
  ≤ −β₁ 𝔼[|Gᵀ δY|² + |Gᵀ δZ|²_F + ‖Gᵀ δU‖²_{L²(ν)}] − β₂ 𝔼|G δX|²`. -/
def DiagonalMonotoneAt (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (P : Measure Ω)
    [IsProbabilityMeasure P] (t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ)
    (C : Coeffs ν n m d) : Prop :=
  ∀ Θ Θ' : Ω → TupleH ν n m d,
    StronglyMeasurable[ℱ t] Θ → StronglyMeasurable[ℱ t] Θ' → MemLp Θ 2 P → MemLp Θ' 2 P →
    ∫ ω, interiorPairing (GX G) (GZ G) (GU G ν)
        (diagDiff C t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) ∂P
      ≤ ∫ ω, dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
        (diagDiff C t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) ∂P

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
  {T L α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}

/-- **Assumption 2.3, interior, is the fixed-time condition for almost every time**:
`DiagonalLipschitzH` holds if and only if `DiagonalLipschitzHAt` holds for almost every
`t ∈ [0, T]`. -/
theorem diagonalLipschitzH_iff_ae_at :
    DiagonalLipschitzH ℱ P T L C
      ↔ ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), DiagonalLipschitzHAt ℱ P t L C :=
  Iff.rfl

/-- **Assumption 2.5, interior, is the fixed-time condition for almost every time**:
`DiagonalMonotone` holds if and only if `DiagonalMonotoneAt` holds for almost every
`t ∈ [0, T]`. -/
theorem diagonalMonotone_iff_ae_at :
    DiagonalMonotone ℱ P T G β₁ β₂ C
      ↔ ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), DiagonalMonotoneAt ℱ P t G β₁ β₂ C :=
  Iff.rfl

/-- The fixed-time Lipschitz condition at `L` gives it at every `L' ≥ L`. -/
theorem DiagonalLipschitzHAt.mono {t L' : ℝ} (h : DiagonalLipschitzHAt ℱ P t L C)
    (hLL' : L ≤ L') : DiagonalLipschitzHAt ℱ P t L' C := by
  intro Θ Θ' hΘ hΘ' hΘ2 hΘ2'
  filter_upwards [h Θ Θ' hΘ hΘ' hΘ2 hΘ2'] with ω hω
  have h0 : 0 ≤ tupleNorm (Θ ω - Θ' ω) + w2H (lawP2 P Θ) (lawP2 P Θ') := by
    have := w2H_nonneg (lawP2 P Θ) (lawP2 P Θ')
    unfold tupleNorm
    positivity
  exact hω.trans (mul_le_mul_of_nonneg_right hLL' h0)

/-- The nodes `t_i`, `i < N`, of the uniform grid on a horizon `T > 0` lie in `[0, T)`. -/
theorem gridPt_mem_Ico (hT : 0 < T) {N i : ℕ} (hi : i < N) : gridPt T N i ∈ Set.Ico (0 : ℝ) T := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  refine ⟨gridPt_nonneg hT.le N i, ?_⟩
  calc gridPt T N i = i * (T / N) := rfl
    _ < N * (T / N) := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hi) (div_pos hT hN)
    _ = T := by field_simp

/-- **Convention 3.1, the structural hypotheses at the grid nodes**: on the uniform grid
`t_i = i T / N`, Assumption 2.3, interior, with constant `L` and Assumption 2.5, interior, with
coupling matrix `G` and constants `β₁, β₂` hold at every node `t_i`, `i < N`, at which the scheme
evaluates the interior coefficients; and the terminal halves hold: the terminal bound of Assumption
2.3 with constant `L` and `𝔼⟨δg_T, G δX_T⟩ ≥ α 𝔼|G δX_T|²`. -/
structure NodeHyps (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℝ) (N : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) (L α β₁ β₂ : ℝ)
    (C : Coeffs ν n m d) : Prop where
  /-- Assumption 2.3, interior, at every node `t_i`, `i < N`. -/
  lipschitz : ∀ i < N, DiagonalLipschitzHAt ℱ P (gridPt T N i) L C
  /-- Assumption 2.5, interior, at every node `t_i`, `i < N`. -/
  monotone : ∀ i < N, DiagonalMonotoneAt ℱ P (gridPt T N i) G β₁ β₂ C
  /-- Assumption 2.3, terminal bound. -/
  terminalLipschitz : TerminalLipschitz ℱ P T L C.g
  /-- Assumption 2.5, terminal. -/
  terminalMonotone : TerminalMonotone ℱ P T G α C.g

/-- **The fixed-time conditions at every `t ∈ [0, T)` give the node hypotheses on every grid**:
for `T > 0`, if Assumptions 2.3 and 2.5, interior, hold at every `t ∈ [0, T)` and the terminal
halves hold, then `NodeHyps` holds for the uniform grid with any number `N` of steps. -/
theorem NodeHyps.of_forall_Ico (hT : 0 < T)
    (hL : ∀ t ∈ Set.Ico (0 : ℝ) T, DiagonalLipschitzHAt ℱ P t L C)
    (hM : ∀ t ∈ Set.Ico (0 : ℝ) T, DiagonalMonotoneAt ℱ P t G β₁ β₂ C)
    (hLT : TerminalLipschitz ℱ P T L C.g) (hMT : TerminalMonotone ℱ P T G α C.g) (N : ℕ) :
    NodeHyps ℱ P T N G L α β₁ β₂ C where
  lipschitz _ hi := hL _ (gridPt_mem_Ico hT hi)
  monotone _ hi := hM _ (gridPt_mem_Ico hT hi)
  terminalLipschitz := hLT
  terminalMonotone := hMT

end APosteriori
