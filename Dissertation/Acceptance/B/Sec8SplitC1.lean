/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8SplitC1
import Dissertation.Acceptance.B.Sec8Split
import Dissertation.WellPosedness.Examples.FullLawBeyond
import Dissertation.Law.Triangle
import Dissertation.Aposteriori.Spec.RemD4Printed

/-!
# §8.2 of the a-posteriori paper: the solver tuple under the paper's hypotheses, proof

## Main statements

* `Dissertation.Acceptance.B.w2H_triangle` — the triangle inequality for the Hilbert-norm `W₂`.
* `Dissertation.Acceptance.B.norm_le_of_lipInteriorAt_offDiagonal` — Assumption 2.3 at one time
  and Assumption C.1 give linear growth of the interior coefficients at any fixed law.
* `Dissertation.Acceptance.B.sec8_split_rollout_c1` — the solver tuple is a candidate under
  Assumption 2.3 at the nodes and Assumption C.1.
* `Dissertation.Acceptance.B.sec8_split_rollout_c1_hypotheses` — the linear benchmark meets the
  hypotheses.
-/

open MeasureTheory ProbabilityTheory Filter

namespace Dissertation.Acceptance.B

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec Dissertation.Law
  Dissertation.Aposteriori Dissertation.Aposteriori.Spec LevyStochCalc.Driver

universe u v w

/-- The triangle inequality for the Hilbert-norm `W₂` on `P₂(H)`. -/
theorem w2H_triangle {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} (μ μ' μ'' : P2 (TupleH ν n m d)) :
    w2H μ μ'' ≤ w2H μ μ' + w2H μ' μ'' := by
  haveI : IsProbabilityMeasure (μ.law.map toL2) :=
    Measure.isProbabilityMeasure_map measurable_toL2.aemeasurable
  haveI : IsProbabilityMeasure (μ'.law.map toL2) :=
    Measure.isProbabilityMeasure_map measurable_toL2.aemeasurable
  haveI : IsProbabilityMeasure (μ''.law.map toL2) :=
    Measure.isProbabilityMeasure_map measurable_toL2.aemeasurable
  exact w2_triangle (w2sq_map_toL2_ne_top μ μ') (w2sq_map_toL2_ne_top μ' μ'')

/-- `‖F(θ, ϱ)‖ ≤ ‖F(0, δ₀)‖ + A + L_μ W₂(ϱ, δ_θ)` from the two comparisons
`(θ, δ_θ)` to `(0, δ₀)` and `(θ, ϱ)` to `(θ, δ_θ)`. -/
theorem norm_le_of_two_comparisons {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {V : Type*}
    [NormedAddCommGroup V] (F : TupleH ν n m d → P2 (TupleH ν n m d) → V) (θ : TupleH ν n m d)
    (ϱ : P2 (TupleH ν n m d)) {A B : ℝ}
    (hA : ‖F θ (P2.dirac θ) - F 0 (P2.dirac 0)‖ ≤ A)
    (hB : ‖F θ ϱ - F θ (P2.dirac θ)‖ ≤ B) :
    ‖F θ ϱ‖ ≤ ‖F 0 (P2.dirac 0)‖ + A + B := by
  have e : F θ ϱ = (F θ ϱ - F θ (P2.dirac θ)) + (F θ (P2.dirac θ) - F 0 (P2.dirac 0))
      + F 0 (P2.dirac 0) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (F θ ϱ - F θ (P2.dirac θ)) (F θ (P2.dirac θ) - F 0 (P2.dirac 0))
  linarith

/-- **Linear growth at a fixed law from Assumption 2.3 at one time and Assumption C.1.** At a time
`t ∈ [0, T]` at which the interior bound of Assumption 2.3 holds with `L ≥ 0` (on any filtered
probability space), and under the interior bound of Assumption C.1 with `L_μ ≥ 0`, for every
`θ ∈ H` and every law `ϱ ∈ P₂(H)`, each `ψ ∈ {b, σ, h, f}` has
`‖ψ(t, θ, ϱ)‖ ≤ ‖ψ(t, 0, δ₀)‖ + (6 L + 2 L_μ) ‖θ‖ + L_μ W₂(ϱ, δ₀)`. -/
theorem norm_le_of_lipInteriorAt_offDiagonal {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Coeffs ν n m d} {T t L Lμ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hL : LipInteriorAt ℱ P t L C) (hC1 : OffDiagonalLawLipschitz C T Lμ) (hL0 : 0 ≤ L)
    (hLμ : 0 ≤ Lμ) (θ : TupleH ν n m d) (ϱ : P2 (TupleH ν n m d)) :
    ‖C.b t θ ϱ‖ ≤ ‖C.b t 0 (P2.dirac 0)‖ + (6 * L + 2 * Lμ) * ‖θ‖ + Lμ * w2H ϱ (P2.dirac 0)
    ∧ ‖C.σ t θ ϱ‖ ≤ ‖C.σ t 0 (P2.dirac 0)‖ + (6 * L + 2 * Lμ) * ‖θ‖ + Lμ * w2H ϱ (P2.dirac 0)
    ∧ ‖C.h t θ ϱ‖ ≤ ‖C.h t 0 (P2.dirac 0)‖ + (6 * L + 2 * Lμ) * ‖θ‖ + Lμ * w2H ϱ (P2.dirac 0)
    ∧ ‖C.f t θ ϱ‖ ≤ ‖C.f t 0 (P2.dirac 0)‖ + (6 * L + 2 * Lμ) * ‖θ‖
        + Lμ * w2H ϱ (P2.dirac 0) := by
  have hdθ : lawP2 P (fun _ : Ω => θ) = P2.dirac θ := lawP2_const θ
  have hd0 : lawP2 P (fun _ : Ω => (0 : TupleH ν n m d)) = P2.dirac 0 := lawP2_const 0
  obtain ⟨ω, hω⟩ := (hL ((fun _ => θ), lawP2 P (fun _ : Ω => θ))
    ⟨stronglyMeasurable_const, memLp_const θ, rfl⟩
    ((fun _ => 0), lawP2 P (fun _ : Ω => (0 : TupleH ν n m d)))
    ⟨stronglyMeasurable_const, memLp_const 0, rfl⟩).exists
  simp only [hdθ, hd0, Prod.fst_zero, Prod.snd_zero, sub_zero] at hω
  have hW : w2H (P2.dirac θ) (P2.dirac (0 : TupleH ν n m d)) ≤ 2 * ‖θ‖ := by
    rw [w2H_dirac_dirac, sub_zero]
    exact norm_toL2_le θ
  have h1 : ‖θ.1‖ ≤ ‖θ‖ := norm_fst_le θ
  have h2 : ‖θ.2.1‖ ≤ ‖θ‖ := (norm_fst_le θ.2).trans (norm_snd_le θ)
  have h3 : ‖θ.2.2.1‖ ≤ ‖θ‖ :=
    (norm_fst_le θ.2.2).trans ((norm_snd_le θ.2).trans (norm_snd_le θ))
  have h4 : ‖θ.2.2.2‖ ≤ ‖θ‖ :=
    (norm_snd_le θ.2.2).trans ((norm_snd_le θ.2).trans (norm_snd_le θ))
  have hLip : L * (‖θ.1‖ + ‖θ.2.1‖ + ‖θ.2.2.1‖ + ‖θ.2.2.2‖
      + w2H (P2.dirac θ) (P2.dirac (0 : TupleH ν n m d))) ≤ 6 * L * ‖θ‖ := by
    nlinarith [norm_nonneg θ]
  have hWϱ : w2H ϱ (P2.dirac θ) ≤ w2H ϱ (P2.dirac 0) + 2 * ‖θ‖ := by
    refine (w2H_triangle ϱ (P2.dirac 0) (P2.dirac θ)).trans ?_
    have : w2H (P2.dirac (0 : TupleH ν n m d)) (P2.dirac θ) ≤ 2 * ‖θ‖ := by
      rw [w2H_dirac_dirac]
      exact (norm_toL2_le _).trans (by rw [zero_sub, norm_neg])
    linarith
  have hW0 := w2H_nonneg ϱ (P2.dirac (0 : TupleH ν n m d))
  have hb := norm_nonneg (C.b t θ (P2.dirac θ) - C.b t 0 (P2.dirac 0))
  have hσ := norm_nonneg (C.σ t θ (P2.dirac θ) - C.σ t 0 (P2.dirac 0))
  have hh := norm_nonneg (C.h t θ (P2.dirac θ) - C.h t 0 (P2.dirac 0))
  have hf := norm_nonneg (C.f t θ (P2.dirac θ) - C.f t 0 (P2.dirac 0))
  have hB : ∀ x : ℝ, 0 ≤ x → x ≤ Lμ * w2H ϱ (P2.dirac θ) →
      x ≤ 2 * Lμ * ‖θ‖ + Lμ * w2H ϱ (P2.dirac 0) := fun x _ hx => by
    nlinarith [mul_le_mul_of_nonneg_left hWϱ hLμ]
  refine ⟨(norm_le_of_two_comparisons (C.b t) θ ϱ (A := 6 * L * ‖θ‖) (by linarith)
      (hB _ (norm_nonneg _) (hC1.b t ht θ ϱ (P2.dirac θ)))).trans_eq (by ring),
    (norm_le_of_two_comparisons (C.σ t) θ ϱ (A := 6 * L * ‖θ‖) (by linarith)
      (hB _ (norm_nonneg _) (hC1.σ t ht θ ϱ (P2.dirac θ)))).trans_eq (by ring),
    (norm_le_of_two_comparisons (C.h t) θ ϱ (A := 6 * L * ‖θ‖) (by linarith)
      (hB _ (norm_nonneg _) (hC1.h t ht θ ϱ (P2.dirac θ)))).trans_eq (by ring),
    (norm_le_of_two_comparisons (C.f t) θ ϱ (A := 6 * L * ‖θ‖) (by linarith)
      (hB _ (norm_nonneg _) (hC1.f t ht θ ϱ (P2.dirac θ)))).trans_eq (by ring)⟩
/-- §8.2, the solver tuple is a candidate under Assumption 2.3 at the nodes and Assumption C.1,
with the growth constant `max K 0 + 6 L + 2 L_μ + ∑ᵢ (‖b₀ᵢ‖ + ‖σ₀ᵢ‖ + ‖h₀ᵢ‖ + L_μ W₂(ϱᵢ, δ₀))`. -/
theorem sec8_split_rollout_c1 : PaperSpec.B.sec8_split_rollout_c1.{u, v, w} := by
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
`ν = δ₀`, `G = 1`, `ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = e₁₁`, `h₀ = 0`, `T = 1`: (2.3)
holds, the interior bound of Assumption 2.3 holds at every time on every filtered probability
space with the printed constant `L`, Assumption C.1 holds with `L_μ = L`, the fields `y(x) = x`
and `(z, u) = 0` are continuous with linear growth, and over a probability space carrying a Lévy
driver the initial datum `1` is square integrable and measurable. -/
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

end Dissertation.Acceptance.B
