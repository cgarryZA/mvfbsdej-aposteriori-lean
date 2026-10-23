/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8Split
import APosteriori.BenchmarkGrowth
import APosteriori.Acceptance.Sec8ContMark
import MVFBSDEJ.Law.Mixture

/-!
# §6.2 of the a-posteriori paper: proofs for split-sample scoring

## Main statements

* `APosteriori.Acceptance.sec8_split_forward` — the plug-in estimator of a forward-propagated
  candidate.
* `APosteriori.Acceptance.sec8_split_forward_hypotheses` — the forward recursion holds at its
  own law flow for the candidate of an exact discrete solution of the linear benchmark.
* `APosteriori.Acceptance.sec8_split_rollout` — the solver tuple is a candidate.
* `APosteriori.Acceptance.sec8_split_rollout_hypotheses` — the hypotheses of the rollout
  statement hold for the linear benchmark at the frozen law `δ₀`, with the field `y(x) = x`.
* `APosteriori.Acceptance.sec8_split_condindep` — conditional independence across scoring
  paths, and `sec8_split_condindep_hypotheses` — its hypotheses hold for a Gaussian `θ`
  independent of two independent Gaussian paths.
* `APosteriori.Acceptance.sec8_split_statistics` — the benchmark coefficients see the laws only
  through the pilot statistics, and `sec8_split_statistics_hypotheses` — two different laws with
  the same means, on the tuple space and on `ℝ¹`.
-/

open MeasureTheory ProbabilityTheory Filter MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness
        APosteriori.WellPosedness MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver

universe u v w x

/-- §6.2, the plug-in estimator of a forward-propagated candidate. -/
theorem sec8_split_forward : APosteriori.PaperSpec.sec8_split_forward.{u, v, w} := by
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

/-- §6.2, the solver tuple is a candidate. -/
theorem sec8_split_rollout : APosteriori.PaperSpec.sec8_split_rollout.{u, v, w} := by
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

attribute [local instance] measurableSingletonClass_tupleH

/-- **The hypotheses of the rollout statement hold for the linear benchmark.** At `n = m = d = 1`,
`ν = δ₀`, `G = 1`, `ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = 1`, `h₀ = 0`, `T = 1`, the
frozen law `δ₀`, the learned fields `y(x) = x` and `(z, u) = 0`: the joint Borel measurability of
§2.2 holds, the fields are continuous, and the fields and the coefficients at `δ₀` have linear
growth with one constant `K`; over a probability space carrying a Lévy driver, the initial datum `1`
is square integrable and measurable for the trivial σ-algebra, hence for every `ℱ₀`. -/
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

/-- §6.2, conditional independence across the scoring paths. -/
theorem sec8_split_condindep : APosteriori.PaperSpec.sec8_split_condindep.{u, v, w, x} := by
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

/-- §6.2, the pilot statistics determine the law inputs. -/
theorem sec8_split_statistics : APosteriori.PaperSpec.sec8_split_statistics.{v} := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ ν n m d G abar cbar Gbar β₁ β₂ σ₀ h₀
    refine ⟨fun _ _ _ _ hμ => ?_, fun _ _ _ hρ => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [benchCoeffs, hμ]
    · simp only [benchCoeffs, hρ]
  · intro E _ ν _ lam
    refine ⟨fun _ _ _ _ hμ => ?_, fun _ _ _ hρ => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [nonlinMeanCoeffs, benchMeanCoeffs, Coeffs.addMeanDriver, benchCoeffs, hμ]
    · simp only [nonlinMeanCoeffs, benchMeanCoeffs, Coeffs.addMeanDriver, benchCoeffs, hρ]
  · intro E _ ν n d κ abar R Q Qbar QT QbarT σ₀ h₀
    refine ⟨fun _ _ _ _ hμ hμY => ?_, fun _ _ _ hρ => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [inventoryCoeffs, hμ, hμY]
    · simp only [inventoryCoeffs, hρ]

section Mixture

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [MeasurableSingletonClass F]

/-- The equal mixture of the Dirac masses at `v` and `−v` has mean `0`. -/
theorem integral_mix_half_dirac_neg (v : F) :
    ∫ x, x ∂(P2.mix (1 / 2) ⟨by norm_num, by norm_num⟩ (P2.dirac v) (P2.dirac (-v))).law
      = 0 := by
  have hi : ∀ a : F, Integrable (fun x : F => x) (Measure.dirac a) :=
    fun a => integrable_dirac enorm_lt_top
  simp only [P2.mix_law, P2.dirac]
  rw [integral_add_measure ((hi v).smul_measure ENNReal.ofReal_ne_top)
      ((hi (-v)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- For `v ≠ 0` the Dirac mass at `0` is not the equal mixture of the Dirac masses at `v` and
`−v`. -/
theorem dirac_zero_ne_mix_half_dirac_neg {v : F} (hv : v ≠ 0) :
    P2.dirac (0 : F)
      ≠ P2.mix (1 / 2) ⟨by norm_num, by norm_num⟩ (P2.dirac v) (P2.dirac (-v)) := by
  intro h
  have e := congrArg (fun μ : P2 F => μ.law {0}) h
  simp [P2.mix_law, P2.dirac, hv] at e

end Mixture

/-- **The hypotheses of `sec8_split_statistics` hold at two different laws.** On the tuple space
of the scalar benchmarks with the single-mark measure `δ₀`, the Dirac mass at `0` and the equal
mixture of the Dirac masses at `±(e₁, 0, 0, 0)` are different laws with the same mean, so with the
same state mean and the same value mean; on `ℝ¹` the Dirac mass at `0` and the equal mixture of
the Dirac masses at `±e₁` are different terminal laws with the same barycentre. -/
theorem sec8_split_statistics_hypotheses :
    (∃ μ μ' : P2 (TupleH (Measure.dirac (0 : ℝ)) 1 1 1), μ ≠ μ' ∧ tupleMean μ = tupleMean μ')
    ∧ ∃ ρ ρ' : P2 (EuclideanSpace ℝ (Fin 1)), ρ ≠ ρ' ∧ barycentre ρ = barycentre ρ' := by
  haveI := measurableSingletonClass_tupleH (Measure.dirac (0 : ℝ)) 1 1 1
  have hw : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 := by simp
  have hv : ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0) :
      TupleH (Measure.dirac (0 : ℝ)) 1 1 1) ≠ 0 := by simp
  refine ⟨⟨_, _, dirac_zero_ne_mix_half_dirac_neg hv, ?_⟩,
    ⟨_, _, dirac_zero_ne_mix_half_dirac_neg hw, ?_⟩⟩
  · rw [tupleMean_dirac]
    exact (integral_mix_half_dirac_neg _).symm
  · change ∫ x, x ∂(P2.dirac _).law = ∫ x, x ∂(P2.mix _ _ _ _).law
    rw [integral_mix_half_dirac_neg]
    simp [P2.dirac]

end APosteriori.Acceptance
