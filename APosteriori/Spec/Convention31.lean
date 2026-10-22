/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.WellPosedness.Spec.Bridge25
import APosteriori.NodeHyps

/-!
# Convention 3.1 of the a-posteriori paper, as printed

The a-posteriori paper takes the model of the well-posedness paper verbatim: its Assumptions
2.2–2.5 and the joint Borel measurability of the coefficients are `Assumption22`, `Assumption23`,
the full rank of `G`, `Assumption25` and `JointBorel`. Convention 3.1 reads: the discrete scheme
uses fixed pointwise Borel representatives of `b, σ, h, f` at the grid nodes `t_i`, chosen so that
the Lipschitz and monotonicity inequalities hold at every grid node with grid-independent
constants, which is needed because Assumptions 2.3 and 2.5 hold only `dt`-a.e.

`Convention31 ℱ P T N G L β₁ β₂ C` imposes, on the uniform grid `t_i = i T / N`, the interior
bound of Assumption 2.3 with a constant `L`, `LipInteriorAt`, and the interior inequality of
Assumption 2.5 with a coupling matrix `G` and constants `β₁, β₂`, `Mono27At`, at the nodes `t_i`,
`i < N`.

* **The nodes.** The scheme evaluates the interior coefficients at `t_0, …, t_{N−1}` only, and
  by Remark 3.2 the endpoint `T` does not arise. "Every grid node" read as `t_0, …, t_N` would add
  the interior conditions at `T`, which no discrete result uses.
* **The constants.** The node constants are parameters of `Convention31`, not tied to those of
  Assumptions 2.3 and 2.5: Remark 3.2, second paragraph, enlarges `L` for the representative on
  the exceptional null set. They are grid-independent in that every statement using the convention
  quantifies them before the number of steps `N`.
* **The expectations.** As in Assumption 2.5, the expectation of the pairing of the interior
  inequality of Assumption 2.5 is required to exist.

The discrete layer consumes the node conditions as `DiagonalLipschitzHAt` and
`DiagonalMonotoneAt`, bundled with the terminal halves of Assumptions 2.3 and 2.5 in `NodeHyps`.
At a fixed time the Lipschitz forms are equivalent with the same constant. The printed
interior inequality of Assumption 2.5 gives `DiagonalMonotoneAt` with the same constants; conversely
`DiagonalMonotoneAt` together with the Lipschitz bound at a time `t ∈ [0, T]` and the joint Borel
measurability of §2.2 gives the interior inequality of Assumption 2.5 with its expectation existing,
through the integrability of the pairing.

## Main definitions

* `Convention31` — Convention 3.1: the interior conditions at the nodes `t_i`, `i < N`.

## Main statements

* `lipInteriorAt_iff_diagonalLipschitzHAt` — the fixed-time Lipschitz forms, same constant.
* `Mono27At.diagonalMonotoneAt` — the interior inequality of Assumption 2.5 at a fixed time gives
  `DiagonalMonotoneAt`.
* `Mono27At.of_diagonalMonotoneAt`, `Mono27At.of_lipInteriorAt` — the converse with the
  integrability of the pairing; under the joint Borel measurability of §2.2 and the Lipschitz bound
  at `t ∈ [0, T]`.
* `lipInteriorAt_congr`, `mono27At_congr` — the fixed-time conditions depend only on the
  interior coefficients at that time.
* `convention31_iff` — under the joint Borel measurability of §2.2 and `T ≥ 0`, `Convention31` is
  the interior half of `NodeHyps`, with the same constants.
* `Convention31.nodeHyps`, `NodeHyps.convention31` — `NodeHyps` is `Convention31` with the terminal
  bound of Assumption 2.3 and the terminal inequality of Assumption 2.5.
* `convention31_of_forall_Ico` — the fixed-time conditions at every `t ∈ [0, T)` give
  `Convention31` on every grid.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law Matrix

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
        APosteriori.WellPosedness.Spec

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}

/-- **Convention 3.1** on the uniform grid `t_i = i T / N`: the interior bound of Assumption 2.3
with the constant `L` and the interior inequality of Assumption 2.5 with the coupling matrix `G` and
the constants `β₁, β₂` hold at every node `t_i`, `i < N`, at which the scheme evaluates the interior
coefficients. -/
structure Convention31 (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℝ) (N : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) (L β₁ β₂ : ℝ)
    (C : Coeffs ν n m d) : Prop where
  /-- The interior bound of Assumption 2.3 at every node `t_i`, `i < N`. -/
  lipschitz : ∀ i < N, LipInteriorAt ℱ P (gridPt T N i) L C
  /-- The interior inequality of Assumption 2.5 at every node `t_i`, `i < N`. -/
  monotone : ∀ i < N, Mono27At ℱ P (gridPt T N i) G β₁ β₂ C

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
  {T L α β₁ β₂ t : ℝ} {N : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}

/-! ### The conditions at a fixed time -/

/-- **The fixed-time Lipschitz forms agree**: the interior bound of Assumption 2.3 at `t` over
`𝒟_t` is `DiagonalLipschitzHAt`, with the same constant. -/
theorem lipInteriorAt_iff_diagonalLipschitzHAt :
    LipInteriorAt ℱ P t L C ↔ APosteriori.DiagonalLipschitzHAt ℱ P t L C := by
  refine ⟨fun h Θ Θ' hΘ hΘ' hΘ2 hΘ2' => h (Θ, lawP2 P Θ) (mk_mem_diagonalInputs hΘ hΘ2)
    (Θ', lawP2 P Θ') (mk_mem_diagonalInputs hΘ' hΘ2'), fun h p hp p' hp' => ?_⟩
  obtain ⟨hs, h2, he⟩ := hp
  obtain ⟨hs', h2', he'⟩ := hp'
  rw [he, he']
  exact h _ _ hs hs' h2 h2'

/-- **The interior inequality of Assumption 2.5 at a fixed time gives `DiagonalMonotoneAt`**, with
the same `G, β₁, β₂`. -/
theorem _root_.MVFBSDEJ.WellPosedness.Spec.Mono27At.diagonalMonotoneAt
    (h : Mono27At ℱ P t G β₁ β₂ C) :
    APosteriori.DiagonalMonotoneAt ℱ P t G β₁ β₂ C := by
  intro Θ Θ' hΘ hΘ' hΘ2 hΘ2'
  have key := (h (Θ, lawP2 P Θ) (mk_mem_diagonalInputs hΘ hΘ2) (Θ', lawP2 P Θ')
    (mk_mem_diagonalInputs hΘ' hΘ2')).2
  rw [integral_dissipation_eq hΘ2 hΘ2']
  simpa only [pairing27_eq] using key

/-- **`DiagonalMonotoneAt` with the integrability of the pairing gives the interior inequality of
Assumption 2.5 at a fixed time**, with the same `G, β₁, β₂`. -/
theorem _root_.MVFBSDEJ.WellPosedness.Spec.Mono27At.of_diagonalMonotoneAt
    (h : APosteriori.DiagonalMonotoneAt ℱ P t G β₁ β₂ C)
    (hint : ∀ Θ Θ' : Ω → TupleH ν n m d, StronglyMeasurable[ℱ t] Θ →
      StronglyMeasurable[ℱ t] Θ' → MemLp Θ 2 P → MemLp Θ' 2 P →
      Integrable (fun ω => interiorPairing (GX G) (GZ G) (GU G ν)
        (diagDiff C t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ'))) P) :
    Mono27At ℱ P t G β₁ β₂ C := by
  intro p hp p' hp'
  obtain ⟨hs, h2, he⟩ := hp
  obtain ⟨hs', h2', he'⟩ := hp'
  rw [he, he']
  refine ⟨by simpa only [pairing27_eq] using hint p.1 p'.1 hs hs' h2 h2', ?_⟩
  rw [← integral_dissipation_eq h2 h2']
  simpa only [pairing27_eq] using h p.1 p'.1 hs hs' h2 h2'

/-- **Under the joint Borel measurability of §2.2 and the Lipschitz bound at a time `t ∈ [0, T]`,
`DiagonalMonotoneAt` gives the interior inequality of Assumption 2.5 at `t`**, with the same
`G, β₁, β₂`: the pairing is integrable. -/
theorem _root_.MVFBSDEJ.WellPosedness.Spec.Mono27At.of_lipInteriorAt
    (hJ : JointBorel T C) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hL : LipInteriorAt ℱ P t L C) (h : APosteriori.DiagonalMonotoneAt ℱ P t G β₁ β₂ C) :
    Mono27At ℱ P t G β₁ β₂ C :=
  Mono27At.of_diagonalMonotoneAt h fun _ _ hs hs' h2 h2' =>
    APosteriori.integrable_interiorPairing_of_diagonalLipschitzHAt (G := G)
      (jointBorel_iff.mp hJ).1 ht (lipInteriorAt_iff_diagonalLipschitzHAt.mp hL) hs hs' h2 h2'

/-- **The fixed-time Lipschitz bound depends only on the interior coefficients at that time.** -/
theorem lipInteriorAt_congr {C' : Coeffs ν n m d} (hb : ∀ θ μ, C.b t θ μ = C'.b t θ μ)
    (hσ : ∀ θ μ, C.σ t θ μ = C'.σ t θ μ) (hh : ∀ θ μ, C.h t θ μ = C'.h t θ μ)
    (hf : ∀ θ μ, C.f t θ μ = C'.f t θ μ) :
    LipInteriorAt ℱ P t L C ↔ LipInteriorAt ℱ P t L C' := by
  simp only [LipInteriorAt, hb, hσ, hh, hf]

/-- **The fixed-time interior inequality of Assumption 2.5 depends only on the interior coefficients
at that time.** -/
theorem mono27At_congr {C' : Coeffs ν n m d} (hb : ∀ θ μ, C.b t θ μ = C'.b t θ μ)
    (hσ : ∀ θ μ, C.σ t θ μ = C'.σ t θ μ) (hh : ∀ θ μ, C.h t θ μ = C'.h t θ μ)
    (hf : ∀ θ μ, C.f t θ μ = C'.f t θ μ) :
    Mono27At ℱ P t G β₁ β₂ C ↔ Mono27At ℱ P t G β₁ β₂ C' := by
  simp only [Mono27At, pairing27, hb, hσ, hh, hf]

/-! ### Convention 3.1 and the node hypotheses -/

/-- **Under the joint Borel measurability of §2.2 and `T ≥ 0`, Convention 3.1 is the interior half
of `NodeHyps`**: the Lipschitz bound in the form `DiagonalLipschitzHAt` and the monotonicity in the
form `DiagonalMonotoneAt` at every node `t_i`, `i < N`, with the same constants. -/
theorem convention31_iff (hT : 0 ≤ T) (hJ : JointBorel T C) :
    Convention31 ℱ P T N G L β₁ β₂ C
      ↔ (∀ i < N, APosteriori.DiagonalLipschitzHAt ℱ P (gridPt T N i) L C)
        ∧ ∀ i < N, APosteriori.DiagonalMonotoneAt ℱ P (gridPt T N i) G β₁ β₂ C :=
  ⟨fun h => ⟨fun i hi => lipInteriorAt_iff_diagonalLipschitzHAt.mp (h.lipschitz i hi),
      fun i hi => (h.monotone i hi).diagonalMonotoneAt⟩,
    fun h => ⟨fun i hi => lipInteriorAt_iff_diagonalLipschitzHAt.mpr (h.1 i hi),
      fun i hi => Mono27At.of_lipInteriorAt hJ ⟨gridPt_nonneg hT N i, gridPt_le hT hi.le⟩
        (lipInteriorAt_iff_diagonalLipschitzHAt.mpr (h.1 i hi)) (h.2 i hi)⟩⟩

/-- **Convention 3.1 with the terminal bound of Assumption 2.3 and the terminal inequality of
Assumption 2.5 gives `NodeHyps`**, with the same constants. -/
theorem Convention31.nodeHyps (h : Convention31 ℱ P T N G L β₁ β₂ C)
    (hLT : LipTerminal ℱ P T L C.g) (hMT : TerminalMonotone ℱ P T G α C.g) :
    APosteriori.NodeHyps ℱ P T N G L α β₁ β₂ C where
  lipschitz i hi := lipInteriorAt_iff_diagonalLipschitzHAt.mp (h.lipschitz i hi)
  monotone i hi := (h.monotone i hi).diagonalMonotoneAt
  terminalLipschitz := lipTerminal_iff_terminalLipschitz.mp hLT
  terminalMonotone := hMT

/-- **Under the joint Borel measurability of §2.2 and `T ≥ 0`, `NodeHyps` gives Convention 3.1**,
with the same constants. -/
theorem _root_.APosteriori.NodeHyps.convention31 (hT : 0 ≤ T) (hJ : JointBorel T C)
    (h : APosteriori.NodeHyps ℱ P T N G L α β₁ β₂ C) : Convention31 ℱ P T N G L β₁ β₂ C :=
  (convention31_iff hT hJ).mpr ⟨h.lipschitz, h.monotone⟩

/-- **The fixed-time conditions at every `t ∈ [0, T)` give Convention 3.1 on every grid**, for
`T > 0`, with the same constants. -/
theorem convention31_of_forall_Ico (hT : 0 < T)
    (hL : ∀ t ∈ Set.Ico (0 : ℝ) T, LipInteriorAt ℱ P t L C)
    (hM : ∀ t ∈ Set.Ico (0 : ℝ) T, Mono27At ℱ P t G β₁ β₂ C) (N : ℕ) :
    Convention31 ℱ P T N G L β₁ β₂ C :=
  ⟨fun _ hi => hL _ (APosteriori.gridPt_mem_Ico hT hi),
    fun _ hi => hM _ (APosteriori.gridPt_mem_Ico hT hi)⟩

end APosteriori.Spec
