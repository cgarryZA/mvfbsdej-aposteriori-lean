/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8SplitC1
import APosteriori.LinearGrowthC1
import APosteriori.Acceptance.Sec8Split

/-!
# §6.2 of the a-posteriori paper: the solver tuple under the paper's hypotheses, proof

## Main statements

* `APosteriori.Acceptance.sec8_split_rollout_c1` — the solver tuple is a candidate under
  Assumption 2.3 at the nodes and Assumption C.1.
* `APosteriori.Acceptance.sec8_split_rollout_c1_hypotheses` — the linear benchmark meets the
  hypotheses.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.Law APosteriori.Law
  APosteriori APosteriori.Spec LevyStochCalc.Driver

universe u v w

/-- §6.2, the solver tuple is a candidate under Assumption 2.3 at the nodes and Assumption C.1,
with the growth constant `max K 0 + 6 L + 2 L_μ + ∑ᵢ (‖b₀ᵢ‖ + ‖σ₀ᵢ‖ + ‖h₀ᵢ‖ + L_μ W₂(ϱᵢ, δ₀))`. -/
theorem sec8_split_rollout_c1 : APosteriori.PaperSpec.sec8_split_rollout_c1.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n m C ϱ y zu ξ₀ K L Lμ hT hJ hL0 hLμ hLip
    hC1 hy hzu hyK hzuK hξ hξm
  set a : Fin N → ℝ := fun i => ‖C.b (gridPt T N i) 0 (P2.dirac 0)‖
    + ‖C.σ (gridPt T N i) 0 (P2.dirac 0)‖ + ‖C.h (gridPt T N i) 0 (P2.dirac 0)‖
    + Lμ * w2H (ϱ i) (P2.dirac 0) with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => by
    have := w2H_nonneg (ϱ i) (P2.dirac 0)
    simp only [ha]
    positivity
  set A : ℝ := ∑ i, a i
  have hA : ∀ i, a i ≤ A := fun i =>
    Finset.single_le_sum (fun j _ => ha0 j) (Finset.mem_univ i)
  set K' : ℝ := max K 0 + (6 * L + 2 * Lμ) + A
  have hK0 : 0 ≤ max K 0 := le_max_right K 0
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => ha0 j
  have hKK : K ≤ K' := by
    have := le_max_left K 0
    have : 0 ≤ 6 * L + 2 * Lμ := by positivity
    linarith
  have hfin : ∀ (i : Fin N) (θ : TupleH ν n m d) {r : ℝ}, 0 ≤ r → r ≤ a i →
      ∀ x : ℝ, x ≤ r + (6 * L + 2 * Lμ) * ‖θ‖ → x ≤ K' * (1 + ‖θ‖) := by
    intro i θ r hr hra x hx
    have h1 := hA i
    have h2 : 0 ≤ ‖θ‖ := norm_nonneg θ
    have h3 : 0 ≤ 6 * L + 2 * Lμ := by positivity
    nlinarith
  have hgrow : ∀ (i : Fin N) (θ : TupleH ν n m d),
      ‖C.b (gridPt T N i) θ (ϱ i)‖ ≤ K' * (1 + ‖θ‖)
      ∧ ‖C.σ (gridPt T N i) θ (ϱ i)‖ ≤ K' * (1 + ‖θ‖)
      ∧ ‖C.h (gridPt T N i) θ (ϱ i)‖ ≤ K' * (1 + ‖θ‖) := by
    intro i θ
    obtain ⟨hb, hσ, hh, -⟩ := norm_le_of_lipInteriorAt_offDiagonal
      (gridPt_mem_Icc_of_le hτ i.isLt.le) (hLip i) hC1.interior hL0 hLμ θ (ϱ i)
    have hw := w2H_nonneg (ϱ i) (P2.dirac 0)
    have hb0 := norm_nonneg (C.b (gridPt T N i) 0 (P2.dirac 0))
    have hσ0 := norm_nonneg (C.σ (gridPt T N i) 0 (P2.dirac 0))
    have hh0 := norm_nonneg (C.h (gridPt T N i) 0 (P2.dirac 0))
    have hμw : 0 ≤ Lμ * w2H (ϱ i) (P2.dirac 0) := mul_nonneg hLμ hw
    refine ⟨hfin i θ (r := ‖C.b (gridPt T N i) 0 (P2.dirac 0)‖ + Lμ * w2H (ϱ i) (P2.dirac 0))
        (by positivity) (by simp only [ha]; linarith) _ (by linarith),
      hfin i θ (r := ‖C.σ (gridPt T N i) 0 (P2.dirac 0)‖ + Lμ * w2H (ϱ i) (P2.dirac 0))
        (by positivity) (by simp only [ha]; linarith) _ (by linarith),
      hfin i θ (r := ‖C.h (gridPt T N i) 0 (P2.dirac 0)‖ + Lμ * w2H (ϱ i) (P2.dirac 0))
        (by positivity) (by simp only [ha]; linarith) _ (by linarith)⟩
  exact sec8_split_rollout 𝒢₀ ν P D h𝒢₀ hind₀ T N hτ C ϱ y zu ξ₀ K' hT hJ hy hzu
    (fun k x => (hyK k x).trans (mul_le_mul_of_nonneg_right hKK (by positivity)))
    (fun i x => (hzuK i x).trans (mul_le_mul_of_nonneg_right hKK (by positivity)))
    (fun i θ => (hgrow i θ).1) (fun i θ => (hgrow i θ).2.1) (fun i θ => (hgrow i θ).2.2) hξ hξm

local notation "bench" => benchCoeffs (d := 1) (Measure.dirac (0 : ℝ))
  (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) 1) 0

/-- **The hypotheses of `sec8_split_rollout_c1` hold for the linear benchmark.** At `n = m = d = 1`,
`ν = δ₀`, `G = 1`, `ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = e₁₁`, `h₀ = 0`, `T = 1`: the joint
Borel measurability of §2.2 holds, the interior bound of Assumption 2.3 holds at every time on every
filtered probability space with the printed constant `L`, Assumption C.1 holds with `L_μ = L`, the
fields `y(x) = x` and `(z, u) = 0` are continuous with linear growth, and over a probability space
carrying a Lévy driver the initial datum `1` is square integrable and measurable. -/
theorem sec8_split_rollout_c1_hypotheses :
    ∃ L Lμ K : ℝ, 0 ≤ L ∧ 0 ≤ Lμ ∧ JointBorel 1 bench
      ∧ (∀ (Ω : Type) [MeasurableSpace Ω] (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (P : Measure Ω)
          [IsProbabilityMeasure P] (t : ℝ), LipInteriorAt ℱ P t L bench)
      ∧ AssumptionC1 1 Lμ bench
      ∧ Continuous (fun x : EuclideanSpace ℝ (Fin 1) => x)
      ∧ (∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ≤ K * (1 + ‖x‖))
      ∧ (∀ x : EuclideanSpace ℝ (Fin 1), ‖(0 : WithLp 2 (EuclideanSpace ℝ (Fin 1 × Fin 1)
          × Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac (0 : ℝ))))‖ ≤ K * (1 + ‖x‖))
      ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (_ : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))),
        MemLp (fun _ : Ω => (1 : ℝ)) 2 P ∧ StronglyMeasurable[⊥] (fun _ : Ω => (1 : ℝ)) := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P), Nonempty (LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) :=
    LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  set L := benchLipPrinted (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1
  refine ⟨L, L, 1, benchLipPrinted_nonneg, benchLipPrinted_nonneg, Spec.jointBorel_bench 1,
    fun Ω _ ℱ P _ t p _ p' _ => Filter.Eventually.of_forall fun ω => ?_,
    assumptionC1_bench_printed 1, continuous_id, fun x => by nlinarith [norm_nonneg x],
    fun x => by simp only [norm_zero, one_mul]; positivity, Ω, inferInstance, P, inferInstance, D,
    memLp_const 1,
    stronglyMeasurable_const⟩
  have := lipschitzCoefficients_bench_printed (σ₀ := EuclideanSpace.single (0, 0) 1)
    (h₀ := (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac (0 : ℝ)))) (G := 1) (abar := 0)
    (cbar := 1 / 5) (Gbar := 1 / 5) zero_le_one zero_le_one t (p.1 ω) (p'.1 ω) p.2 p'.2
  exact this

end APosteriori.Acceptance
