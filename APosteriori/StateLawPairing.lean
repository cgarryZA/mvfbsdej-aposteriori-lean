/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec2StateLawMono

/-!
# The interior pairing in the state-law case

For coefficients that read the law only through the laws of the forward components, lifted to the
tuple law, the pairing of the interior inequality of Assumption 2.5 along square-integrable tuples
is the state-law pairing at the laws of the forward components, so the inequality at a time for
the lifted coefficients is the inequality in the state-law case.

## Main statements

* `pairing27_ofStateLaw` — the pairing of the lifted coefficients is the state-law pairing.
* `mono27At_ofStateLaw_iff` — the interior inequality for the lifted coefficients is the state-law
  inequality.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec APosteriori.Spec MVFBSDEJ.Law APosteriori.Law

/-- The pairing of the interior inequality of Assumption 2.5 for the lifted coefficients along
square-integrable tuples is the state-law pairing at the laws of the forward components. -/
theorem pairing27_ofStateLaw {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (G : Matrix (Fin m) (Fin n) ℝ)
    (b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d))
    (h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m))
    (t : ℝ) {Θ Θ' : Ω → TupleH ν n m d} (hΘ : MemLp Θ 2 P) (hΘ' : MemLp Θ' 2 P) (ω : Ω) :
    pairing27 G (ofStateLaw b σ h f g) t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')
      = APosteriori.PaperSpec.stateLawPairing G b σ h f t (Θ ω) (Θ' ω) (lawP2 P fun ω => (Θ ω).1)
          (lawP2 P fun ω => (Θ' ω).1) := by
  simp only
      [pairing27, APosteriori.PaperSpec.stateLawPairing, ofStateLaw, margX_lawP2 hΘ, margX_lawP2
          hΘ']

/-- The interior inequality of Assumption 2.5 at a time for the lifted coefficients is the interior
inequality of Assumption 2.5 at that time in the state-law case. -/
theorem mono27At_ofStateLaw_iff {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P] {t β₁ β₂ : ℝ}
    {G : Matrix (Fin m) (Fin n) ℝ}
    {b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d)}
    {h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
    {f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)} :
    Mono27At ℱ P t G β₁ β₂ (ofStateLaw b σ h f g)
      ↔ APosteriori.PaperSpec.StateLawMono27At ℱ P t G β₁ β₂ b σ h f := by
  refine forall₂_congr fun p hp => forall₂_congr fun p' hp' => ?_
  obtain ⟨-, h2, he⟩ := hp
  obtain ⟨-, h2', he'⟩ := hp'
  have e : (fun ω => pairing27 G (ofStateLaw b σ h f g) t (p.1 ω) (p'.1 ω) p.2 p'.2)
      = fun ω => APosteriori.PaperSpec.stateLawPairing G b σ h f t (p.1 ω) (p'.1 ω)
          (lawP2 P fun ω => (p.1 ω).1) (lawP2 P fun ω => (p'.1 ω).1) := by
    funext ω
    rw [he, he']
    exact pairing27_ofStateLaw G b σ h f g t h2 h2' ω
  rw [e]

end APosteriori
