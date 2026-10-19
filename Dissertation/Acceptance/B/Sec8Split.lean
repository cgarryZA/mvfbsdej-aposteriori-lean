/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8Split
import Dissertation.Aposteriori.TrainingLossBound
import Dissertation.Acceptance.B.Sec8ContMark
import Dissertation.Aposteriori.SolverRollout
import Dissertation.Aposteriori.HVecEnlExistence
import Dissertation.Aposteriori.Spec.Examples
import Dissertation.WellPosedness.Remarks.Pointwise
import Dissertation.Aposteriori.ScoringCondIndep
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# §8.2 of the a-posteriori paper: proofs for split-sample scoring

## Main statements

* `Dissertation.Acceptance.B.sec8_split_forward` — the plug-in estimator of a forward-propagated
  candidate.
* `Dissertation.Acceptance.B.sec8_split_forward_hypotheses` — the forward recursion holds at its
  own law flow for the candidate of an exact discrete solution of the linear benchmark.
* `Dissertation.Acceptance.B.sec8_split_rollout` — the solver tuple is a candidate.
* `Dissertation.Acceptance.B.bench_growth_dirac` — at the frozen law `δ₀` the coefficients of the
  linear benchmark have linear growth, from their Lipschitz bound and their origin values.
* `Dissertation.Acceptance.B.sec8_split_rollout_hypotheses` — the hypotheses of the rollout
  statement hold for the linear benchmark at the frozen law `δ₀`, with the field `y(x) = x`.
* `Dissertation.Acceptance.B.sec8_split_condindep` — conditional independence across scoring
  paths, and `sec8_split_condindep_hypotheses` — its hypotheses hold for a Gaussian `θ`
  independent of two independent Gaussian paths.
-/

open MeasureTheory ProbabilityTheory Filter Dissertation.Law Dissertation.WellPosedness.System
  Dissertation.WellPosedness Dissertation.WellPosedness.Spec

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori LevyStochCalc.Driver

universe u v w x

/-- §8.2, the plug-in estimator of a forward-propagated candidate. -/
theorem sec8_split_forward : PaperSpec.B.sec8_split_forward.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n m C ϱ ρ ξ₀ Θ h0 hfwd
  exact ⟨Θ.resXAt_ae_eq_zero hfwd, Θ.EpiPlug_eq_of_forward ρ h0 hfwd⟩

/-- **The hypotheses of the split-sample statement hold.** Over a probability space carrying a
Lévy driver with `d = 1` and `ν = δ₀` on `ℝ`, with `𝒢₀ = ⊥` and `T = 1`, for some number `N` of
steps the candidate of an exact discrete solution of the linear benchmark of
`exists_scalarBench_solution` satisfies the forward recursion read at its own law flow. -/
theorem sec8_split_forward_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θ : HVecCand (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      ∀ (i : Fin N) a, Θ.X a i.succ =ᵐ[P] fun ω => Θ.X a i.castSucc ω
        + 1 / N * Θ.toTuple.evalAtB (benchCoeffs (Measure.dirac (0 : ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) 1)
            0) 1 Θ.toTuple.lawFlow i a ω
        + (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N).incr i
            (Θ.toTuple.evalAtS (benchCoeffs (Measure.dirac (0 : ℝ))
              (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1
              (EuclideanSpace.single (0, 0) 1) 0) 1 Θ.toTuple.lawFlow i a) ω :=
  exists_scalarBench_forward

/-- §8.2, the solver tuple is a candidate. -/
theorem sec8_split_rollout : PaperSpec.B.sec8_split_rollout.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n m C ϱ y zu ξ₀ K hT hJ hy hzu hyK hzuK
    hbK hσK hhK hξ hξm
  have hξm' : ∀ a, StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] (ξ₀ a) := by
    intro a
    rw [levyL2GridDriversEnl_ℱ_zero]
    exact hξm a
  refine ⟨Rollout.cand hT hJ hy hzu hyK hzuK hbK hσK hhK hξ hξm', fun a => ?_,
    fun i a => Rollout.cand_X_succ i a, fun k ω => Rollout.yAt_cand k ω,
    fun i ω => Rollout.zuAt_cand i ω, fun c k => Rollout.cand_M c k⟩
  rw [Rollout.cand_X, Rollout.X_zero]

/-- **The linear benchmark has linear growth at the frozen law `δ₀`**: with `L = benchLip`,
`‖b(t, θ, δ₀)‖ ≤ 4L ‖θ‖`, `‖σ(t, θ, δ₀)‖ ≤ ‖σ₀‖ + 4L ‖θ‖`, `‖h(t, θ, δ₀)‖ ≤ ‖h₀‖ + 4L ‖θ‖`. -/
theorem bench_growth_dirac {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (abar cbar Gbar β₁ β₂ : ℝ) (σ₀ : EuclideanSpace ℝ (Fin n × Fin d))
    (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) (t : ℝ) (θ : TupleH ν n m d) :
    ‖(benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).b t θ (P2.dirac 0)‖
        ≤ 4 * benchLip (d := d) ν G abar cbar β₁ β₂ * ‖θ‖
      ∧ ‖(benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ (P2.dirac 0)‖
        ≤ ‖σ₀‖ + 4 * benchLip (d := d) ν G abar cbar β₁ β₂ * ‖θ‖
      ∧ ‖(benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ (P2.dirac 0)‖
        ≤ ‖h₀‖ + 4 * benchLip (d := d) ν G abar cbar β₁ β₂ * ‖θ‖ := by
  have hl := lipschitzCoefficients_bench (ν := ν) (G := G) (abar := abar) (cbar := cbar)
    (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) (d := d) t θ 0 (P2.dirac 0)
    (P2.dirac 0)
  obtain ⟨hb0, hσ0, hh0, -⟩ := bench_origin (ν := ν) (G := G) (abar := abar) (cbar := cbar)
    (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) t
  have hw : w2H (P2.dirac (0 : TupleH ν n m d)) (P2.dirac 0) = 0 := w2_self _
  rw [hw, add_zero, sub_zero, hb0, hσ0, hh0, sub_zero] at hl
  have hL := benchLip_nonneg (d := d) (ν := ν) (G := G) (abar := abar) (cbar := cbar)
    (β₁ := β₁) (β₂ := β₂)
  have h4 : benchLip (d := d) ν G abar cbar β₁ β₂ * tupleNorm θ
      ≤ 4 * benchLip (d := d) ν G abar cbar β₁ β₂ * ‖θ‖ := by
    have := mul_le_mul_of_nonneg_left (tupleNorm_le_four_mul_norm θ) hL
    linarith
  have hσ := norm_sub_norm_le ((benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ (P2.dirac 0)) σ₀
  have hh := norm_sub_norm_le ((benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ (P2.dirac 0)) h₀
  have n1 := norm_nonneg ((benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ (P2.dirac 0) - σ₀)
  have n2 := norm_nonneg ((benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ (P2.dirac 0) - h₀)
  have n3 := norm_nonneg ((benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).b t θ (P2.dirac 0))
  have n4 := norm_nonneg ((benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).f t θ (P2.dirac 0)
    - (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).f t 0 (P2.dirac 0))
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The tuple space has measurable singletons. -/
theorem measurableSingletonClass_tupleH {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] (n m d : ℕ) :
    MeasurableSingletonClass (TupleH ν n m d) :=
  inferInstance

attribute [local instance] measurableSingletonClass_tupleH

/-- **The hypotheses of the rollout statement hold for the linear benchmark.** At `n = m = d = 1`,
`ν = δ₀`, `G = 1`, `ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = 1`, `h₀ = 0`, `T = 1`, the
frozen law `δ₀`, the learned fields `y(x) = x` and `(z, u) = 0`: (2.3) holds, the fields are
continuous, and the fields and the coefficients at `δ₀` have linear growth with one constant `K`;
over a probability space carrying a Lévy driver, the initial datum `1` is square integrable and
measurable for the trivial σ-algebra, hence for every `ℱ₀`. -/
theorem sec8_split_rollout_hypotheses :
    ∃ K : ℝ, JointBorel 1 (benchCoeffs (d := 1) (Measure.dirac (0 : ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) 1) 0)
      ∧ Continuous (fun x : EuclideanSpace ℝ (Fin 1) => x)
      ∧ (∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ≤ K * (1 + ‖x‖))
      ∧ (∀ x : EuclideanSpace ℝ (Fin 1), ‖(0 : WithLp 2 (EuclideanSpace ℝ (Fin 1 × Fin 1)
          × Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac (0 : ℝ))))‖ ≤ K * (1 + ‖x‖))
      ∧ (∀ (t : ℝ) (θ : TupleH (Measure.dirac (0 : ℝ)) 1 1 1),
          ‖(benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5)
            1 1 (EuclideanSpace.single (0, 0) 1) 0).b t θ (P2.dirac 0)‖ ≤ K * (1 + ‖θ‖)
          ∧ ‖(benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5)
            (1 / 5) 1 1 (EuclideanSpace.single (0, 0) 1) 0).σ t θ (P2.dirac 0)‖
              ≤ K * (1 + ‖θ‖)
          ∧ ‖(benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5)
            (1 / 5) 1 1 (EuclideanSpace.single (0, 0) 1) 0).h t θ (P2.dirac 0)‖
              ≤ K * (1 + ‖θ‖))
      ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (_ : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))),
        MemLp (fun _ : Ω => (1 : ℝ)) 2 P ∧ StronglyMeasurable[⊥] (fun _ : Ω => (1 : ℝ)) := by
  set L := benchLip (d := 1) (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1
    with hLdef
  have hL : 0 ≤ L := benchLip_nonneg
  set s := ‖(EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (1 : ℝ) : EuclideanSpace ℝ
    (Fin 1 × Fin 1))‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P), Nonempty (LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) :=
    LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  refine ⟨4 * L + s + 1, Spec.jointBorel_bench 1, continuous_id, fun x => ?_, fun x => ?_,
    fun t θ => ?_, Ω, inferInstance, P, inferInstance, D, memLp_const 1, stronglyMeasurable_const⟩
  · nlinarith [norm_nonneg x]
  · rw [norm_zero]
    nlinarith [norm_nonneg x]
  · obtain ⟨h1, h2, h3⟩ := bench_growth_dirac (d := 1) (ν := Measure.dirac (0 : ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) 1) 0 t θ
    rw [norm_zero] at h3
    rw [← hLdef] at h1 h2 h3
    rw [← hs] at h2
    have hθ := norm_nonneg θ
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- §8.2, conditional independence across the scoring paths. -/
theorem sec8_split_condindep : PaperSpec.B.sec8_split_condindep.{u, v, w, x} := by
  intro Ω _ P _ Θs mΘ Ξ _ V _ B θ S Φ hθ hS hΦ hpaths hind s A hA
  exact condExp_indicator_biInter_eq_prod hθ hS hΦ hpaths hind s hA

/-- **The hypotheses of the conditional independence hold with random parameters.** On
`ℝ × ℝ²` with the law `N(0, 1) ⊗ N(0, 1)^{⊗2}`, the parameters `θ = ω₁` and the two paths
`S_r = ω₂(r)` are measurable, the paths are independent, `θ` is independent of the paths, and the
residual map `Φ(t, y) = t + y` is measurable. -/
theorem sec8_split_condindep_hypotheses :
    Measurable (Prod.fst : ℝ × (Fin 2 → ℝ) → ℝ)
      ∧ (∀ r : Fin 2, Measurable fun ω : ℝ × (Fin 2 → ℝ) => ω.2 r)
      ∧ Measurable (fun p : ℝ × ℝ => p.1 + p.2)
      ∧ iIndepFun (fun (r : Fin 2) (ω : ℝ × (Fin 2 → ℝ)) => ω.2 r)
          ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin 2 => gaussianReal 0 1))
      ∧ IndepFun Prod.fst (fun (ω : ℝ × (Fin 2 → ℝ)) (r : Fin 2) => ω.2 r)
          ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)) := by
  set G : Measure ℝ := gaussianReal 0 1 with hG
  set Q : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 => G with hQ
  have hsnd : (G.prod Q).map Prod.snd = Q := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hfst : (G.prod Q).map Prod.fst = G := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hev : ∀ r : Fin 2, (G.prod Q).map (fun ω => ω.2 r) = G := fun r => by
    rw [show (fun ω : ℝ × (Fin 2 → ℝ) => ω.2 r) = Function.eval r ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply r) measurable_snd, hsnd, hQ, Measure.pi_map_eval]
    simp [hG]
  refine ⟨measurable_fst, fun r => (measurable_pi_apply r).comp measurable_snd,
    measurable_fst.add measurable_snd, ?_, ?_⟩
  · refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun (r : Fin 2) (ω : ℝ × (Fin 2 → ℝ)) => ω.2 r)
      fun r => ((measurable_pi_apply r).comp measurable_snd).aemeasurable).2 ?_
    rw [show (fun (ω : ℝ × (Fin 2 → ℝ)) (r : Fin 2) => ω.2 r) = Prod.snd from rfl, hsnd]
    simp only [hev]
    exact hQ
  · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    rw [hsnd, hfst, show (fun ω : ℝ × (Fin 2 → ℝ) => (ω.1, ω.2)) = id from rfl, Measure.map_id]

end Dissertation.Acceptance.B
