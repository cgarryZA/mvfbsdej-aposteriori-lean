/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Ito.CompensatedLocalityWindow
import MVFBSDEJ.WellPosedness.Enlarged.CrossWitness
import MVFBSDEJ.WellPosedness.Existence.TerminalRepEnl

/-!
# Terminal representation for a driver without Brownian coordinates

Let `D` be a Lévy driver with `d = 0`, so that its noise is a Poisson random measure `N`, and let
`𝒢₀` be a σ-algebra independent of it. A square-integrable weight `r`, measurable for the enlarged
filtration at `T` and orthogonal to the bounded time-`0` weights and to the compensated integrals
over `[0, T]`, vanishes: for a bounded time-`0` weight `g`, the product `r g` has mean zero and is
orthogonal to every compensated integral, since `g ∫ K dÑ = ∫ g K dÑ`, so its pairing with every
character of the counts of `N` vanishes.

## Main statements

* `integral_mul_mul_integral_eq_zero` — orthogonality to the compensated integrals is preserved
  under multiplication by a bounded time-`0` weight.
* `ae_eq_zero_of_perp_enl_dim_zero` — the orthogonal complement is trivial.
* `hasTerminalRep_enlJoint_dim_zero` — the enlarged filtration has the terminal representation
  property at every horizon `T > 0`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace APosteriori.WellPosedness.Existence

open MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Existence
open LevyStochCalc LevyStochCalc.Driver LevyStochCalc.Probability
open LevyStochCalc.Brownian.Ito LevyStochCalc.Poisson.Compensated

universe u v w

section General

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}

/-- The restriction of a marked integrand to the positive times. -/
noncomputable def cutZero (G : MarkedHorizonIntegrand P ν ℱ T) :
    MarkedHorizonIntegrand P ν ℱ T where
  toFun := fun ω s e => (Set.Ioi (0 : ℝ)).indicator (fun _ => G.toFun ω s e) s
  measurable_uncurry :=
    G.measurable_uncurry.indicator (measurable_snd.fst measurableSet_Ioi)
  progressive := G.progressive.indicator_time measurableSet_Ioi
  vanishing := fun ω s e hs => by
    by_cases h : s ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem h, G.vanishing ω s e hs]
    · exact Set.indicator_of_notMem h _
  energy_ne_top := by
    refine ne_top_of_le_ne_top G.energy_ne_top (lintegral_mono fun ω => lintegral_mono fun s =>
      lintegral_mono fun e => ?_)
    dsimp only
    by_cases h : s ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      simp

/-- **Orthogonality to the compensated integrals passes to products with a time-`0` weight.** If
`r` is orthogonal to the compensated integral of every admissible integrand over `[0, T]`, so is
`r g` for every bounded `ℱ_0`-measurable `g`. -/
theorem integral_mul_mul_integral_eq_zero (N : Poisson.PoissonRandomMeasure.{u, v, w} P ν)
    (hℱ : Poisson.IsPoissonFiltration N ℱ) (hT : 0 < T) {r g : Ω → ℝ}
    (hperp : ∀ G : MarkedHorizonIntegrand P ν ℱ T, ∫ ω, r ω * G.integral N hℱ ω ∂P = 0)
    (hg : StronglyMeasurable[ℱ 0] g) {M : ℝ} (hM : ∀ ω, |g ω| ≤ M)
    (G : MarkedHorizonIntegrand P ν ℱ T) :
    ∫ ω, r ω * g ω * G.integral N hℱ ω ∂P = 0 := by
  have hv : ∀ ω s e, s ≤ 0 → (cutZero G).toFun ω s e = 0 := fun ω s e hs =>
    Set.indicator_of_notMem (s := Set.Ioi (0 : ℝ)) (not_lt.2 hs) fun _ => G.toFun ω s e
  rw [← hperp ((cutZero G).mulLeft hv hg hM)]
  refine integral_congr_ae ?_
  have hcut : G.integral N hℱ =ᵐ[P] (cutZero G).integral N hℱ :=
    Poisson.Compensated.stochasticIntegral_congr_of_pos N hℱ G.measurable_uncurry
      G.progressive G.sq_int_global
      (cutZero G).measurable_uncurry (cutZero G).progressive (cutZero G).sq_int_global
      (fun ω s hs e => (Set.indicator_of_mem (Set.mem_Ioi.2 hs) fun _ => G.toFun ω s e).symm) hT
  filter_upwards [MarkedHorizonIntegrand.integral_mulLeft N hℱ hT (cutZero G) le_rfl hT.le hv hg
    hM, hcut] with ω h1 h2
  rw [h1, h2]
  ring

end General

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

/-- **The orthogonal complement is trivial without Brownian coordinates.** A square-integrable
weight, measurable for the enlarged filtration at `T` and orthogonal to every bounded time-`0`
weight and to the compensated integral of every admissible integrand over `[0, T]`, vanishes
almost everywhere. -/
theorem ae_eq_zero_of_perp_enl_dim_zero [MeasurableSingletonClass E]
    (D : LevyDriver.{u, v, w} P 0 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {T : ℝ} (hT : 0 < T)
    {r : Ω → ℝ} (hr2 : MemLp r 2 P) (hrm : AEStronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ T] r P)
    (hr0 : ∀ g : Ω → ℝ, StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] g → (∃ C, ∀ ω, |g ω| ≤ C) →
      ∫ ω, r ω * g ω ∂P = 0)
    (hrN : ∀ K : MarkedHorizonIntegrand P ν (enlJoint 𝒢₀ D h𝒢₀) T,
      ∫ ω, r ω * K.integral D.N (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) ω ∂P = 0) :
    r =ᵐ[P] 0 := by
  have hN := isPoissonFiltration_enlJoint D h𝒢₀ hind₀
  have hTR : T ≤ T + 1 := by linarith
  have hR : (0 : ℝ) < T + 1 := by linarith
  have hrNR : ∀ K : MarkedHorizonIntegrand P ν (enlJoint 𝒢₀ D h𝒢₀) (T + 1),
      ∫ ω, r ω * K.integral D.N hN ω ∂P = 0 := fun K =>
    Poisson.Compensated.integral_mul_integral_eq_zero D.N hN hT hr2 hrm hrN hTR K
  have hr2C : MemLp (fun ω => ((r ω : ℝ) : ℂ)) 2 P := hr2.ofReal
  have hrmC : AEStronglyMeasurable[aug (D.filtration (T + 1) ⊔ 𝒢₀) mΩ P]
      (fun ω => ((r ω : ℝ) : ℂ)) P :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hrm).mono
      (enlJoint_le_aug_succ D h𝒢₀ hT.le)
  -- the pairing of `r g` with a character of the counts, for a bounded time-`0` weight `g`
  have hpair : ∀ (F : Finset (Poisson.WindowSet E ν (T + 1))) (v : F → ℝ) (g : Ω → ℝ),
      StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] g → (∀ ω, |g ω| ≤ 1) →
      ∫ ω, ((r ω * g ω : ℝ) : ℂ)
        * Complex.exp (((∑ B : F, (D.N.N ω ((B : Poisson.WindowSet E ν (T + 1)) :
            Set (ℝ × E))).toReal * v B : ℝ) : ℂ) * Complex.I) ∂P = 0 := by
    intro F v g hg hg1
    have hgae : AEStronglyMeasurable g P :=
      (hg.mono ((enlJoint 𝒢₀ D h𝒢₀).le 0)).aestronglyMeasurable
    have hrg2 : MemLp (fun ω => r ω * g ω) 2 P := by
      refine hr2.of_le (hr2.1.mul hgae) (Eventually.of_forall fun ω => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hg1 ω)
    obtain ⟨A, hA, hAν, hsub⟩ := Poisson.exists_window_of_finset (T + 1) F
    have hB : ∀ B : F, ((B : Poisson.WindowSet E ν (T + 1)) : Set (ℝ × E))
        ∩ Set.Ioc (0 : ℝ) (T + 1) ×ˢ Set.univ
          = ((B : Poisson.WindowSet E ν (T + 1)) : Set (ℝ × E)) := fun B =>
      Set.inter_eq_left.mpr fun p hp => ⟨(hsub B hp).1, Set.mem_univ _⟩
    have h0 := Poisson.charPairing_eq_zero D.N hN hR hrg2 (hr0 g hg ⟨1, hg1⟩)
      (fun G => integral_mul_mul_integral_eq_zero D.N hN hR hrNR hg hg1 G) v
      (Bfam := fun B : F => ((B : Poisson.WindowSet E ν (T + 1)) : Set (ℝ × E)))
      (fun B => Poisson.WindowSet.measurableSet _) hA hAν hsub ⟨hR.le, le_rfl⟩
    rw [← h0, Poisson.charPairing]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hsum : (∑ B : F, (D.N.N ω ((B : Poisson.WindowSet E ν (T + 1)) :
          Set (ℝ × E))).toReal * v B)
        = ∑ B : F, v B * (D.N.N ω (((B : Poisson.WindowSet E ν (T + 1)) : Set (ℝ × E))
            ∩ Set.Ioc (0 : ℝ) (T + 1) ×ˢ Set.univ)).toReal :=
      Finset.sum_congr rfl fun B _ => by rw [hB B, mul_comm]
    dsimp only
    rw [Poisson.charAt, hsum, mul_comm _ Complex.I]
  have hzero := ae_eq_zero_of_integral_char_enl D h𝒢₀ (T + 1) (hr2C.integrable (by norm_num))
    hrmC fun F G H w v u => ?_
  · filter_upwards [hzero] with ω hω
    have hc : ((r ω : ℝ) : ℂ) = 0 := hω
    exact_mod_cast hc
  haveI : IsEmpty F := ⟨fun p => p.1.1.elim0⟩
  let θ : Ω → ℝ := fun ω => ∑ A : H,
    ((A : {A : Set Ω // MeasurableSet[𝒢₀] A}) : Set Ω).indicator (fun _ => (1 : ℝ)) ω * u A
  have hθ : Measurable[𝒢₀] θ :=
    Finset.measurable_sum _ fun A _ => (measurable_const.indicator A.1.2).mul_const (u A)
  have hθ₀ : Measurable[enlJoint 𝒢₀ D h𝒢₀ 0] θ := hθ.mono (le_enlJoint_zero D h𝒢₀) le_rfl
  have hc := hpair G v (fun ω => Real.cos (θ ω))
    (Real.continuous_cos.measurable.comp hθ₀).stronglyMeasurable fun ω => Real.abs_cos_le_one _
  have hs := hpair G v (fun ω => Real.sin (θ ω))
    (Real.continuous_sin.measurable.comp hθ₀).stronglyMeasurable fun ω => Real.abs_sin_le_one _
  have hθm : Measurable θ := hθ.mono h𝒢₀ le_rfl
  have hr1 : Integrable r P := hr2.integrable (by norm_num)
  have hexp : AEStronglyMeasurable (fun ω => Complex.exp (((∑ B : G,
      (D.N.N ω ((B : Poisson.WindowSet E ν (T + 1)) : Set (ℝ × E))).toReal * v B : ℝ) : ℂ)
        * Complex.I)) P := by
    have hm : Measurable fun ω => ∑ B : G,
        (D.N.N ω ((B : Poisson.WindowSet E ν (T + 1)) : Set (ℝ × E))).toReal * v B :=
      Finset.measurable_sum _ fun B _ =>
        (Poisson.measurable_windowCount D.N (B : Poisson.WindowSet E ν (T + 1))).mul_const _
    exact (Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp hm).mul_const Complex.I)).aestronglyMeasurable
  have hint : ∀ g : Ω → ℝ, Measurable g → (∀ ω, |g ω| ≤ 1) →
      Integrable (fun ω => ((r ω * g ω : ℝ) : ℂ)
        * Complex.exp (((∑ B : G, (D.N.N ω ((B : Poisson.WindowSet E ν (T + 1)) :
            Set (ℝ × E))).toReal * v B : ℝ) : ℂ) * Complex.I)) P := by
    intro g hg hg1
    refine (Integrable.ofReal (hr1.mul_bdd hg.aestronglyMeasurable
      (Eventually.of_forall hg1))).mul_bdd (c := 1) hexp (Eventually.of_forall fun ω => ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hsplit := (integral_add (hint _ (Real.continuous_cos.measurable.comp hθm)
    fun ω => Real.abs_cos_le_one _) ((hint _ (Real.continuous_sin.measurable.comp hθm)
    fun ω => Real.abs_sin_le_one _).mul_const Complex.I))
  rw [integral_mul_const] at hsplit
  simp only [Function.comp_def] at hsplit
  rw [hc, hs, zero_mul, add_zero] at hsplit
  rw [← hsplit]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [Finset.univ_eq_empty, Finset.sum_empty, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_mul]
  change _ * Complex.exp ((θ ω : ℂ) * Complex.I) * _ = _
  rw [Complex.exp_mul_I (θ ω : ℂ), ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_mul, Complex.ofReal_mul]
  ring

/-- **Martingale representation without Brownian coordinates.** Every square-integrable `ζ`
measurable for the enlarged filtration at the horizon `T > 0` is its conditional expectation given
the time-`0` field plus the compensated integral over `[0, T]` of an admissible integrand. -/
theorem exists_jointIntegral_enlJoint_dim_zero (D : LevyDriver.{u, v, w} P 0 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {T : ℝ} (hT : 0 < T) {ζ : Ω → ℝ}
    (hζ2 : MemLp ζ 2 P) (hζm : AEStronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ T] ζ P) :
    ∃ (G : ∀ _ : Fin 0, HorizonIntegrand P (enlJoint 𝒢₀ D h𝒢₀) T)
      (K : MarkedHorizonIntegrand P ν (enlJoint 𝒢₀ D h𝒢₀) T),
      ζ =ᵐ[P] fun ω => P[ζ | enlJoint 𝒢₀ D h𝒢₀ 0] ω
        + LevyDriver.jointIntegral (isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
            (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) G K ω := by
  have hm₀ : enlJoint 𝒢₀ D h𝒢₀ 0 ≤ mΩ := (enlJoint 𝒢₀ D h𝒢₀).le 0
  haveI : SigmaFinite (P.trim hm₀) := by infer_instance
  set c : Ω → ℝ := P[ζ | enlJoint 𝒢₀ D h𝒢₀ 0] with hcdef
  have hc2 : MemLp c 2 P := hζ2.condExp (by norm_num)
  have hcm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] c := stronglyMeasurable_condExp
  have hZ0 : ∀ g : Ω → ℝ, StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] g →
      (∃ C, ∀ ω, |g ω| ≤ C) → ∫ ω, (ζ ω - c ω) * g ω ∂P = 0 := by
    rintro g hgm ⟨C, hgC⟩
    have hgae : AEStronglyMeasurable g P := (hgm.mono hm₀).aestronglyMeasurable
    have hbd : ∀ᵐ ω ∂P, ‖g ω‖ ≤ C := Eventually.of_forall hgC
    have hζ1 := hζ2.integrable (by norm_num)
    have hζg : Integrable (fun ω => ζ ω * g ω) P := hζ1.mul_bdd hgae hbd
    have hcg : Integrable (fun ω => c ω * g ω) P :=
      (hc2.integrable (by norm_num)).mul_bdd hgae hbd
    have hpull : P[ζ * g | enlJoint 𝒢₀ D h𝒢₀ 0] =ᵐ[P] c * g :=
      condExp_mul_of_aestronglyMeasurable_right hgm.aestronglyMeasurable hζg hζ1
    have h1 : ∫ ω, c ω * g ω ∂P = ∫ ω, ζ ω * g ω ∂P :=
      (integral_congr_ae hpull.symm).trans (integral_condExp hm₀)
    simp only [sub_mul]
    rw [integral_sub hζg hcg, h1, sub_self]
  have hf := MarkCoding.filtration_codedDriver D
  have hind₀' : Indep 𝒢₀ (⨆ t, (MarkCoding.codedDriver D).filtration t) P := by
    rw [hf]
    exact hind₀
  have henl : enlJoint 𝒢₀ (MarkCoding.codedDriver D) h𝒢₀ = enlJoint 𝒢₀ D h𝒢₀ := by
    simp only [enlJoint, initJoint, hf]
  obtain ⟨G, K, hZeq⟩ := exists_jointIntegral_of_perp_zero
    (isBrownianFiltration_enlJoint D h𝒢₀ hind₀) (isPoissonFiltration_enlJoint D h𝒢₀ hind₀)
    (crossWitnessEnl D h𝒢₀ hind₀) hT
    (fun _ hr2 hrm hr0 hrB hrN => MarkCoding.ae_eq_zero_of_perp_of_mapMarks
      (MeasurableSpace.measurable_mapNatBool E) henl
      (hcoord' := isBrownianFiltration_enlJoint (MarkCoding.codedDriver D) h𝒢₀ hind₀')
      (fun _ hr2 hrm hr0 _ hrN => ae_eq_zero_of_perp_enl_dim_zero (MarkCoding.codedDriver D) h𝒢₀
        hind₀' hT hr2 hrm hr0 hrN)
      hr2 hrm hr0 hrB hrN)
    (hζ2.sub hc2)
    (hζm.sub (hcm.mono ((enlJoint 𝒢₀ D h𝒢₀).mono hT.le)).aestronglyMeasurable) hZ0
  refine ⟨G, K, ?_⟩
  filter_upwards [hZeq] with ω e
  rw [← e]
  simp

/-- **The enlarged filtration of a driver without Brownian coordinates has the terminal
representation property** at every horizon `T > 0`, for every σ-algebra `𝒢₀` independent of the
driver. -/
theorem hasTerminalRep_enlJoint_dim_zero (D : LevyDriver.{u, v, w} P 0 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {T : ℝ} (hT : 0 < T) :
    HasTerminalRep D (enlJoint 𝒢₀ D h𝒢₀) (isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
      (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) T :=
  HasTerminalRep.of_rep (hF0_enlJoint D h𝒢₀)
    (fun _ hs h0 => measurableSet_enlJoint_of_null D h𝒢₀ hs h0)
    (fun _ h2 hm => exists_jointIntegral_enlJoint_dim_zero D h𝒢₀ hind₀ hT h2 hm)

end APosteriori.WellPosedness.Existence
