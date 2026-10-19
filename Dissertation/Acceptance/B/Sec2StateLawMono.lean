/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec2StateLawMono

/-!
# State-law specialisation: monotonicity, proofs

## Main statements

* `Dissertation.Acceptance.B.mono27At_ofStateLaw_iff` — (2.7) at a time for the lifted
  coefficients is (2.7) in the state-law case, by the marginal identity `(Law Θ)^X = Law X`.
* `Dissertation.Acceptance.B.sec2_state_law_mono` — the lift of (2.7), Assumption 2.5 and the
  node conditions of Convention 3.1.
* `Dissertation.Acceptance.B.sec2_state_law_mono_hypotheses` — the zero state-law coefficients
  meet the node hypotheses.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix

namespace Dissertation.Acceptance.B

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec
  Dissertation.Aposteriori Dissertation.Aposteriori.Spec Dissertation.Law

universe u v

/-- The pairing of (2.7) for the lifted coefficients along square-integrable tuples is the
state-law pairing at the laws of the forward components. -/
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
      = PaperSpec.B.stateLawPairing G b σ h f t (Θ ω) (Θ' ω) (lawP2 P fun ω => (Θ ω).1)
          (lawP2 P fun ω => (Θ' ω).1) := by
  simp only [pairing27, PaperSpec.B.stateLawPairing, ofStateLaw, margX_lawP2 hΘ, margX_lawP2 hΘ']

/-- (2.7) at a time for the lifted coefficients is (2.7) at that time in the state-law case. -/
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
      ↔ PaperSpec.B.StateLawMono27At ℱ P t G β₁ β₂ b σ h f := by
  refine forall₂_congr fun p hp => forall₂_congr fun p' hp' => ?_
  obtain ⟨-, h2, he⟩ := hp
  obtain ⟨-, h2', he'⟩ := hp'
  have e : (fun ω => pairing27 G (ofStateLaw b σ h f g) t (p.1 ω) (p'.1 ω) p.2 p'.2)
      = fun ω => PaperSpec.B.stateLawPairing G b σ h f t (p.1 ω) (p'.1 ω)
          (lawP2 P fun ω => (p.1 ω).1) (lawP2 P fun ω => (p'.1 ω).1) := by
    funext ω
    rw [he, he']
    exact pairing27_ofStateLaw G b σ h f g t h2 h2' ω
  rw [e]

/-- §2, monotonicity in the state-law case. -/
theorem sec2_state_law_mono : PaperSpec.B.sec2_state_law_mono.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ n m d T N L α β₁ β₂ G b σ h f g
  refine ⟨fun t => mono27At_ofStateLaw_iff, ⟨fun hA => ⟨hA.terminal, ?_, hA.constants⟩,
    fun hS => ⟨hS.terminal, ?_, hS.constants⟩⟩, fun hL hN => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
  · exact hA.interior.mono fun t ht => mono27At_ofStateLaw_iff.mp ht
  · exact hS.interior.mono fun t ht => mono27At_ofStateLaw_iff.mpr ht
  · exact (hN i hi).1.lipInteriorAt hL
  · exact mono27At_ofStateLaw_iff.mpr (hN i hi).2

/-- **The node hypotheses of the state-law monotonicity transfer can be met**: on every filtered
probability space, for the state-law coefficients `b̃ = σ̃ = h̃ = f̃ = 0`, the state-law Lipschitz
bound holds with `L = 0` and (2.7) in the state-law case holds with `G = 1` and `β₁ = β₂ = 0`, at
every time. -/
theorem sec2_state_law_mono_hypotheses {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (P : Measure Ω) [IsProbabilityMeasure P] (t : ℝ) :
    StateLawLipschitzAt ℱ P t 0
        (fun _ _ _ => (0 : EuclideanSpace ℝ (Fin 1)))
        (fun _ _ _ => (0 : EuclideanSpace ℝ (Fin 1 × Fin 1)))
        (fun _ _ _ => (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac (0 : ℝ))))
        (fun _ _ _ => (0 : EuclideanSpace ℝ (Fin 1)))
      ∧ PaperSpec.B.StateLawMono27At ℱ P t (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
        (fun _ _ _ => (0 : EuclideanSpace ℝ (Fin 1)))
        (fun _ _ _ => (0 : EuclideanSpace ℝ (Fin 1 × Fin 1)))
        (fun _ _ _ => (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac (0 : ℝ))))
        (fun _ _ _ => (0 : EuclideanSpace ℝ (Fin 1))) := by
  refine ⟨fun Θ Θ' _ _ _ _ => Eventually.of_forall fun ω => by simp, fun p _ p' _ => ?_⟩
  simp [PaperSpec.B.stateLawPairing]

end Dissertation.Acceptance.B
