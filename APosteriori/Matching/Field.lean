/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Matching.Stability
import APosteriori.RestartedSolution
import APosteriori.Sampling
import MVFBSDEJ.WellPosedness.Stability.GEnergy
import LevyStochCalc.Probability.AugmentationMeasurable

/-!
# The decoupling map at time zero

For admissible matching data there is a Lipschitz map `u : ℝⁿ → ℝᵐ`, monotone through the coupling
matrix, such that `Y₀ = u(X₀)` almost surely for every solution, whatever its initial σ-algebra and
its initial datum.

## Main definitions

* `MatchingData.IsField` — `u` gives the initial value of `Y` of every solution.

## Main statements

* `MatchingData.Admissible.exists_isField` — existence of the decoupling map.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc
open scoped ENNReal NNReal Topology

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.BrownianPoisson
open MVFBSDEJ.WellPosedness.Stability APosteriori.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Existence LevyStochCalc.Probability

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {T L α β₁ β₂ : ℝ}
  {M : MatchingData ν n m d}

omit mΩ in
/-- A function strongly measurable for the augmentation of the trivial σ-algebra is almost surely
constant. -/
theorem exists_ae_eq_const_of_aug_bot {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Type*}
    [NormedAddCommGroup F] [CompleteSpace F] {f : Ω → F}
    (hf : StronglyMeasurable[aug ⊥ mΩ P] f) : ∃ c : F, f =ᵐ[P] fun _ => c := by
  obtain ⟨g, hg, hfg⟩ := aestronglyMeasurable_of_stronglyMeasurable_aug hf
  obtain ⟨c, rfl⟩ := stronglyMeasurable_bot_iff.1 hg
  exact ⟨c, hfg⟩

omit mΩ in
/-- If `f` and `g` are measurable for a sub-σ-algebra and `∫_A f ≤ ∫_A g` for every `A` in it, then
`f ≤ g` almost everywhere. -/
theorem ae_le_of_forall_setLIntegral_le_of_measurable {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (hm : m₀ ≤ mΩ) {f g : Ω → ℝ≥0∞} (hf : Measurable[m₀] f)
    (hg : Measurable[m₀] g)
    (h : ∀ s, MeasurableSet[m₀] s → ∫⁻ x in s, f x ∂P ≤ ∫⁻ x in s, g x ∂P) : f ≤ᵐ[P] g := by
  refine ae_le_of_ae_le_trim (hm := hm) ?_
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf fun s hs _ => ?_
  rw [setLIntegral_trim hm hf hs, setLIntegral_trim hm hg hs]
  exact h s hs

namespace MatchingData

/-- `u` gives the initial value `Y₀ = u(X₀)` of every solution on `[0, T]`, for every initial
σ-algebra independent of the driver. -/
def IsField (M : MatchingData ν n m d) (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν)
    (T : ℝ) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ (𝒢 : {𝒢 : MeasurableSpace Ω // 𝒢 ≤ mΩ}) (hind₀ : Indep 𝒢.1 (⨆ t, D.filtration t) P)
    (ξ : Fin n → Ω → ℝ) (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
    (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ) (γ : Fin n → ℝ → Ω → E → ℝ),
    M.SolvesEnl D 𝒢.2 hind₀ T ξ X Y Z U γ → ∀ᵐ ω ∂P, stateVec Y 0 ω = u (stateVec X 0 ω)

section Values

variable {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {ξ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

theorem SolvesEnl.stronglyMeasurable_X (h : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (t : ℝ) :
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ t] (stateVec X t) :=
  stronglyMeasurable_stateVec fun i => (h.linearFSDEJ i).X_adapted t

theorem SolvesEnl.stronglyMeasurable_Y (h : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (t : ℝ) :
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ t] (stateVec Y t) :=
  stronglyMeasurable_stateVec fun k => (h.linearBSDEJ k).Y_adapted t

theorem SolvesEnl.initial_ae_eq (h : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hT : 0 ≤ T) :
    stateVec X 0 =ᵐ[P] fun ω => WithLp.toLp 2 fun i => ξ i ω := by
  filter_upwards [ae_all_iff.2 fun i => (h.linearFSDEJ i).initial_ae_eq hT] with ω hω
  simp only [stateVec, hω]

theorem SolvesEnl.terminal_ae_eq (h : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hT : 0 ≤ T) :
    stateVec Y T =ᵐ[P] fun ω => M.g (stateVec X T ω) := by
  filter_upwards [ae_all_iff.2 fun k => (h.linearBSDEJ k).terminal_ae_eq hT] with ω hω
  refine PiLp.ext fun k => ?_
  exact hω k

end Values

namespace Admissible

variable {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}
  {ξ₁ ξ₂ : Fin n → Ω → ℝ} {X₁ X₂ : Fin n → ℝ → Ω → ℝ} {Y₁ Y₂ : Fin m → ℝ → Ω → ℝ}
  {Z₁ Z₂ : Fin m → ℝ → Ω → Fin d → ℝ} {U₁ U₂ : Fin m → ℝ → Ω → E → ℝ}
  {γ₁ γ₂ : Fin n → ℝ → Ω → E → ℝ}

/-- **The initial values of `Y` are pointwise Lipschitz in those of `X`**:
`|δY₀|² ≤ C |δX₀|²` almost surely for two solutions. -/
theorem ae_enorm_initial_le (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (h₁ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₁ X₁ Y₁ Z₁ U₁ γ₁)
    (h₂ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₂ X₂ Y₂ Z₂ U₂ γ₂) :
    ∀ᵐ ω ∂P, ‖stateVec Y₁ 0 ω - stateVec Y₂ 0 ω‖ₑ ^ 2
      ≤ ENNReal.ofReal (stabConst M T L α β₁ β₂)
        * ‖stateVec X₁ 0 ω - stateVec X₂ 0 ω‖ₑ ^ 2 := by
  have hX : Measurable[enlJoint 𝒢₀ D h𝒢₀ 0]
      fun ω => ‖stateVec X₁ 0 ω - stateVec X₂ 0 ω‖ₑ ^ 2 :=
    (((h₁.stronglyMeasurable_X 0).sub (h₂.stronglyMeasurable_X 0)).enorm).pow_const 2
  have hY : Measurable[enlJoint 𝒢₀ D h𝒢₀ 0]
      fun ω => ‖stateVec Y₁ 0 ω - stateVec Y₂ 0 ω‖ₑ ^ 2 :=
    (((h₁.stronglyMeasurable_Y 0).sub (h₂.stronglyMeasurable_Y 0)).enorm).pow_const 2
  refine ae_le_of_forall_setLIntegral_le_of_measurable ((enlJoint 𝒢₀ D h𝒢₀).le 0) hY
    (hX.const_mul _) fun A hA => ?_
  rw [lintegral_const_mul _ (hX.mono ((enlJoint 𝒢₀ D h𝒢₀).le 0) le_rfl)]
  refine le_trans (le_add_self.trans
    (h.setLIntegral_sub_sq_le hT h₁ h₂ hA ⟨le_rfl, hT.le⟩)) (le_of_eq ?_)
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h₁.initial_ae_eq hT.le, h₂.initial_ae_eq hT.le] with ω e₁ e₂
  rw [e₁, e₂]
  rfl

/-- **The coupled initial pairing of two solutions is nonnegative**:
`𝔼⟨G δξ, δY₀⟩ ≥ 0`. -/
theorem integral_initial_pairing_nonneg (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (h₁ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₁ X₁ Y₁ Z₁ U₁ γ₁)
    (h₂ : M.SolvesEnl D h𝒢₀ hind₀ T ξ₂ X₂ Y₂ Z₂ U₂ γ₂) :
    0 ≤ ∫ ω, (M.G *ᵥ fun i => ξ₁ i ω - ξ₂ i ω) ⬝ᵥ (fun k => Y₁ k 0 ω - Y₂ k 0 ω) ∂P := by
  have h23 := h.assumption23 (ℱ := enlJoint 𝒢₀ D h𝒢₀) (P := P)
  have h25 := h.assumption25 (ℱ := enlJoint 𝒢₀ D h𝒢₀) (P := P)
  have hD := SolvesForced.pairDiff_of_assumptions h₁ h₂ (crossWitnessEnl D h𝒢₀ hind₀)
    (hF0_enlJoint D h𝒢₀) (fun _ hs h0 => measurableSet_enlJoint_of_null D h𝒢₀ hs h0) hT
    h23.interior.diagonalLipschitz_two_mul
    (lipTerminal_iff_terminalLipschitz.mp h23.terminal).two_mul
    h25.diagonalMonotone h25.terminalMonotone
  have hid := hD.integral_mulVec_dotProduct_eq (crossWitnessEnl D h𝒢₀ hind₀) hT
  have hsq : ∀ {k : ℕ} (x : Fin k → ℝ), 0 ≤ x ⬝ᵥ x := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hc := h.constants
  have hT0 : 0 ≤ ∫ ω, (M.G *ᵥ fun i => X₁ i T ω - X₂ i T ω) ⬝ᵥ
      (fun k => Y₁ k T ω - Y₂ k T ω) ∂P := by
    refine le_trans (mul_nonneg hc.α_nonneg (integral_nonneg fun ω => hsq _))
      (hD.monoT.trans (le_of_eq (integral_congr_ae ?_)))
    filter_upwards [ae_all_iff.2 fun k => (h₁.linearBSDEJ k).terminal_ae_eq hT.le,
      ae_all_iff.2 fun k => (h₂.linearBSDEJ k).terminal_ae_eq hT.le] with ω e₁ e₂
    simp only [e₁, e₂]
    exact dotProduct_comm _ _
  rw [hid] at hT0
  refine hT0.trans (add_le_of_nonpos_right ?_)
  simp only [one_mul, Pi.zero_apply, sub_self, add_zero]
  refine setIntegral_nonpos_of_ae_restrict ?_
  filter_upwards [hD.mono] with s hs
  refine hs.trans ?_
  have a1 : 0 ≤ ∫ ω, (M.G *ᵥ fun i => X₁ i s ω - X₂ i s ω) ⬝ᵥ
      (M.G *ᵥ fun i => X₁ i s ω - X₂ i s ω) ∂P := integral_nonneg fun ω => hsq _
  have a2 := mul_nonneg hc.β₂_nonneg a1
  rw [neg_mul]
  refine sub_nonpos.2 (le_trans (neg_nonpos.2 (mul_nonneg hc.β₁_nonneg ?_)) a2)
  exact integral_nonneg fun ω => add_nonneg (add_nonneg (hsq _)
    (Finset.sum_nonneg fun j _ => hsq _)) (integral_nonneg fun e => hsq _)

/-- **The decoupling map at time zero**: for admissible data there is a map `u`, Lipschitz with
constant `√C` for the constant `C` of the stability estimate and monotone through `G`, with
`Y₀ = u(X₀)` for every solution. -/
theorem exists_isField (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) :
    ∃ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      LipschitzWith (Real.toNNReal √(stabConst M T L α β₁ β₂)) u
      ∧ (∀ x x', 0 ≤ inner ℝ (u x - u x') (GX M.G (x - x')))
      ∧ M.IsField D T u := by
  have hbot : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  have hsol := fun x : EuclideanSpace ℝ (Fin n) => h.exists_solves (h𝒢₀ := bot_le) hT hbot
    (ξ := fun _ => x) (@stronglyMeasurable_const _ _ (_) _ _) (memLp_const x)
  choose X Y Z U γ hs using hsol
  have hconst : ∀ x, ∃ c, stateVec (Y x) 0 =ᵐ[P] fun _ => c := fun x =>
    exists_ae_eq_const_of_aug_bot
      (enlJoint_of_nonpos (h𝒢₀ := bot_le) hbot le_rfl ▸ (hs x).stronglyMeasurable_Y 0)
  choose u hu using hconst
  have hX : ∀ x, stateVec (X x) 0 =ᵐ[P] fun _ => x := fun x => (hs x).initial_ae_eq hT.le
  set C := stabConst M T L α β₁ β₂
  have hroot : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      ENNReal.ofReal a ^ 2 ≤ ENNReal.ofReal C * ENNReal.ofReal b ^ 2 →
      a ≤ (Real.toNNReal √C : ℝ) * b := by
    intro a b ha hb hab
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow]
    rcases le_total 0 C with hC | hC
    · rw [Real.sq_sqrt hC]
      rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_pow hb, ← ENNReal.ofReal_mul hC] at hab
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hab
    · rw [ENNReal.ofReal_of_nonpos hC, zero_mul, nonpos_iff_eq_zero, pow_eq_zero_iff two_ne_zero,
        ENNReal.ofReal_eq_zero] at hab
      have : a = 0 := le_antisymm hab ha
      rw [this, zero_pow two_ne_zero]
      positivity
  have hlip : LipschitzWith (Real.toNNReal √C) u := LipschitzWith.of_dist_le_mul fun x x' => by
    obtain ⟨ω, h1, h2, h3, h4, h5⟩ := ((h.ae_enorm_initial_le hT (hs x) (hs x')).and
      ((hu x).and ((hu x').and ((hX x).and (hX x'))))).exists
    rw [h2, h3, h4, h5, ← ofReal_norm, ← ofReal_norm] at h1
    rw [dist_eq_norm, dist_eq_norm]
    exact hroot (norm_nonneg _) (norm_nonneg _) h1
  refine ⟨u, hlip, fun x x' => ?_, ?_⟩
  · have key := h.integral_initial_pairing_nonneg hT (hs x) (hs x')
    refine key.trans (le_of_eq ?_)
    calc _ = ∫ _, inner ℝ (u x - u x') (GX M.G (x - x')) ∂P := integral_congr_ae ?_
      _ = _ := by simp
    filter_upwards [hu x, hu x'] with ω h1 h2
    rw [← h1, ← h2, EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  · intro 𝒢 hind ξ X' Y' Z' U' γ' hs'
    obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
    have hle := enlJoint_mono (D := D) (P := P) bot_le 𝒢.2 bot_le hind
    have hS : ∀ᵐ ω ∂P, ∀ x ∈ S,
        ‖stateVec Y' 0 ω - u x‖ ≤ (Real.toNNReal √C : ℝ) * ‖stateVec X' 0 ω - x‖ := by
      refine (ae_ball_iff hSc).2 fun x _ => ?_
      have hsx : M.SolvesEnl D 𝒢.2 hind T _ (X x) (Y x) (Z x) (U x) (γ x) :=
        (hs x).mono_filtration hT.le hle _ _
      filter_upwards [h.ae_enorm_initial_le hT hs' hsx, hu x, hX x] with ω h1 h2 h3
      rw [h2, h3, ← ofReal_norm, ← ofReal_norm] at h1
      exact hroot (norm_nonneg _) (norm_nonneg _) h1
    filter_upwards [hS] with ω hω
    have hall : ∀ x, ‖stateVec Y' 0 ω - u x‖ ≤ (Real.toNNReal √C : ℝ) * ‖stateVec X' 0 ω - x‖ :=
      isClosed_property hSd.denseRange_val
        (isClosed_le (continuous_const.sub hlip.continuous).norm (by fun_prop))
        fun x => hω x x.2
    have := hall (stateVec X' 0 ω)
    rw [sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end Admissible

end MatchingData

end APosteriori
