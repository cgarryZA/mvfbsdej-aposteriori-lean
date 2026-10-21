/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec2StateLaw
import APosteriori.StateLawTransfer

/-!
# State-law specialisation: monotonicity

Statement numbers refer to the a-posteriori paper at `9d76681b`. Restricting the interior law
argument to `Law(X)` recovers the state-law case, and every subsequent result holds with
Wasserstein terms on `P₂(ℝⁿ)`. `sec2_state_law_transfer` lifts the Lipschitz, measurability and
regularity hypotheses; this file states the lift of the monotonicity hypotheses: the interior
inequality of Assumption 2.5 at a time, Assumption 2.5, and the interior inequality of Assumption
2.5 at the grid nodes of Convention 3.1.

## Main definitions

* `APosteriori.PaperSpec.stateLawPairing` — the pairing of the interior inequality of Assumption
  2.5 in the state-law case.
* `APosteriori.PaperSpec.StateLawMono27At` — the interior inequality of Assumption 2.5 at a time
  in the state-law case.
* `APosteriori.PaperSpec.StateLawAssumption25` — Assumption 2.5 in the state-law case.
* `APosteriori.PaperSpec.sec2_state_law_mono` — the lift of the monotonicity hypotheses.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori MVFBSDEJ.PaperSpec APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec APosteriori APosteriori.Spec MVFBSDEJ.Law APosteriori.Law

universe u v

section StateLaw

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}

/-- The pairing of the interior inequality of Assumption 2.5 in the state-law case: with the
coupling matrix `G`, at the time `t`, the points `θ, θ'` of `H` and laws `ρ, ρ'` on `ℝⁿ`,
`⟨δb̃, Gᵀ δy⟩ + ⟨δσ̃, Gᵀ δz⟩_F + ⟨−δf̃, G δx⟩ + ∫_E ⟨δh̃(e), Gᵀ δu(e)⟩ ν(de)`,
each coefficient `ψ̃` evaluated at `(t, θ, ρ)` and `(t, θ', ρ')`. -/
noncomputable def stateLawPairing (G : Matrix (Fin m) (Fin n) ℝ)
    (b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d))
    (h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m))
    (t : ℝ) (θ θ' : TupleH ν n m d) (ρ ρ' : P2 (EuclideanSpace ℝ (Fin n))) : ℝ :=
  inner ℝ (b t θ ρ - b t θ' ρ') (GX Gᵀ (θ.2.1 - θ'.2.1))
    + inner ℝ (σ t θ ρ - σ t θ' ρ') (GZ Gᵀ (θ.2.2.1 - θ'.2.2.1))
    + inner ℝ (-(f t θ ρ - f t θ' ρ')) (GX G (θ.1 - θ'.1))
    + ∫ e, inner ℝ (h t θ ρ e - h t θ' ρ' e) (GX Gᵀ (θ.2.2.2 e - θ'.2.2.2 e)) ∂ν

/-- **The interior inequality of Assumption 2.5 at the time `t` in the state-law case**: for all
`(Θ, μ), (Θ', μ') ∈ 𝒟_t`, with forward components `X, X'`, the expectation of the state-law
pairing at `(Θ, Law X)`, `(Θ', Law X')` exists and is at most
`−β₁ 𝔼[|Gᵀ δY|² + |Gᵀ δZ|²_F + ‖Gᵀ δU‖²_{L²(ν)}] − β₂ 𝔼|G δX|²`. -/
def StateLawMono27At (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (P : Measure Ω)
    [IsProbabilityMeasure P] (t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ)
    (b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d))
    (h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)) :
    Prop :=
  ∀ p ∈ diagonalInputs ν n m d ℱ P t, ∀ p' ∈ diagonalInputs ν n m d ℱ P t,
    Integrable (fun ω => stateLawPairing G b σ h f t (p.1 ω) (p'.1 ω)
      (lawP2 P fun ω => (p.1 ω).1) (lawP2 P fun ω => (p'.1 ω).1)) P
    ∧ ∫ ω, stateLawPairing G b σ h f t (p.1 ω) (p'.1 ω)
        (lawP2 P fun ω => (p.1 ω).1) (lawP2 P fun ω => (p'.1 ω).1) ∂P
      ≤ -β₁ * ∫ ω, (‖GX Gᵀ ((p.1 ω).2.1 - (p'.1 ω).2.1)‖ ^ 2
          + ‖GZ Gᵀ ((p.1 ω).2.2.1 - (p'.1 ω).2.2.1)‖ ^ 2
          + ‖GU Gᵀ ν ((p.1 ω).2.2.2 - (p'.1 ω).2.2.2)‖ ^ 2) ∂P
        - β₂ * ∫ ω, ‖GX G ((p.1 ω).1 - (p'.1 ω).1)‖ ^ 2 ∂P

/-- **Assumption 2.5 in the state-law case**: the terminal inequality for `g` (which is already of
state-law form), the interior inequality of Assumption 2.5 in the state-law case for almost every
`t ∈ [0, T]`, and the admissible constants. -/
structure StateLawAssumption25 (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ : ℝ)
    (b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d))
    (h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)) :
    Prop where
  /-- The terminal inequality. -/
  terminal : ∀ XT XT' : Ω → EuclideanSpace ℝ (Fin n), StronglyMeasurable[ℱ T] XT →
    StronglyMeasurable[ℱ T] XT' → MemLp XT 2 P → MemLp XT' 2 P →
    Integrable (fun ω => inner ℝ (g (XT ω) (lawP2 P XT) - g (XT' ω) (lawP2 P XT'))
        (GX G (XT ω - XT' ω))) P
      ∧ ∫ ω, inner ℝ (g (XT ω) (lawP2 P XT) - g (XT' ω) (lawP2 P XT'))
          (GX G (XT ω - XT' ω)) ∂P
        ≥ α * ∫ ω, ‖GX G (XT ω - XT' ω)‖ ^ 2 ∂P
  /-- The interior inequality of Assumption 2.5 in the state-law case. -/
  interior : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), StateLawMono27At ℱ P t G β₁ β₂ b σ h f
  /-- The constants are admissible. -/
  constants : MVFBSDEJ.WellPosedness.Constants n m α β₁ β₂

end StateLaw

/-- §2, monotonicity in the state-law case. On every filtered probability space: for every time
`t`, the interior inequality of Assumption 2.5 for the lifted coefficients
`ψ(t, θ, μ) = ψ̃(t, θ, μ^X)` is the interior inequality of Assumption 2.5 in the state-law case with
the same `G, β₁, β₂`; Assumption 2.5 for the lifted system is Assumption 2.5 in the state-law case
with the same `G, α, β₁, β₂`; and the state-law Lipschitz bound and the interior inequality of
Assumption 2.5 at every node `t_i`, `i < N`, with `L ≥ 0`, give Convention 3.1 for the lifted system
with the same `L, G, β₁, β₂`. -/
def sec2_state_law_mono : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (T : ℝ) (N : ℕ) (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d))
    (h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)),
    (∀ t, Mono27At ℱ P t G β₁ β₂ (ofStateLaw b σ h f g)
      ↔ StateLawMono27At ℱ P t G β₁ β₂ b σ h f)
    ∧ (Assumption25 ℱ P T G α β₁ β₂ (ofStateLaw b σ h f g)
      ↔ StateLawAssumption25 ℱ P T G α β₁ β₂ b σ h f g)
    ∧ (0 ≤ L → (∀ i < N, StateLawLipschitzAt ℱ P (gridPt T N i) L b σ h f
        ∧ StateLawMono27At ℱ P (gridPt T N i) G β₁ β₂ b σ h f)
      → Convention31 ℱ P T N G L β₁ β₂ (ofStateLaw b σ h f g))

end APosteriori.PaperSpec
