/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.InventoryParticles

/-!
# The regret identity of the particle inventory benchmark

Proposition 6.2(i) of the a-posteriori paper. For `R > 0` and nonnegative costs, with
`V_i(x) = Sᵢ |x̃|²_p + S̄ᵢ x̄²`, completing the square in one step of the controlled particle
recursion gives, for `ℱᵢ`-measurable `x`, `u`,

`τ (Q |x̃|²_p + Q̄ x̄² + R |u|²_p) + V_{i+1}(x')
  = Vᵢ(x) + τ [(R + τ S_{i+1}) |ũ + kᵢ x̃|²_p + (R + τ S̄_{i+1}) (ū + k̄ᵢ x̄)²] + qᵢ + cᵢ`,

with `qᵢ = S_{i+1} |ξ̃ᵢ|²_p + S̄_{i+1} ξ̄ᵢ²` independent of `u` and `cᵢ` linear in `ξᵢ` with
`ℱᵢ`-measurable coefficients, so of mean zero. Summing over the steps, every square-integrable
adapted control has
`J_{π,p}(u) = 𝔼 V₀(X₀) + ∑ᵢ 𝔼 qᵢ + 𝔼 ∑ᵢ τ [(R + τ S_{i+1}) |ũᵢ + kᵢ X̃ᵢ|²_p + (R + τ S̄_{i+1})
(ūᵢ + k̄ᵢ X̄ᵢ)²]`, and the last sum vanishes for `u⋆`. With `J` valued in `[0, ∞]`, `u⋆` is the
minimiser of `J_{π,p}` over all adapted controls, unique up to almost sure equality.

## Main statements

* `pNormSq_step_identity` — the completed square of one step.
* `regret_eq_sum` — Proposition 6.2(i).
* `costJENN_optCtrl_le`, `optCtrl_unique` — `u⋆` minimises `J_{π,p}` over the adapted controls,
  uniquely.
-/

open MeasureTheory ProbabilityTheory Filter WithLp APosteriori.OneStep
open scoped ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori APosteriori.CoupledFBSDEJ

/-! ### The completed square -/

section Algebra

variable {p : ℕ} [NeZero p]

theorem pInner_empCentre_left (v w : Fin p → ℝ) :
    pInner (empCentre v) w = pInner (empCentre v) (empCentre w) := by
  have hw : w = empCentre w + fun _ => empMean w := by
    funext a
    simp [empCentre]
  conv_lhs => rw [hw]
  rw [pInner_add_right, pInner_empCentre_const, add_zero]

/-- **One step of the completed square.** For `x, v, ξ ∈ ℝ^p`, the step `x' = w + ξ`,
`w = x + τ (−κ x − ā x̄ 𝟙 + v)`, and `R + τ S', R + τ S̄' ≠ 0`, with `ℓ = 1 − κτ`,
`ℓ̄ = 1 − (κ + ā)τ`, `k = ℓ S' / (R + τ S')`, `k̄ = ℓ̄ S̄' / (R + τ S̄')`,
`S = τ Q + ℓ² R S' / (R + τ S')` and `S̄ = τ Q̄ + ℓ̄² R S̄' / (R + τ S̄')`:
`τ (Q |x̃|²_p + Q̄ x̄² + R |v|²_p) + S' |x̃'|²_p + S̄' x̄'² = S |x̃|²_p + S̄ x̄²
+ τ ((R + τ S') |ṽ + k x̃|²_p + (R + τ S̄') (v̄ + k̄ x̄)²) + S' |ξ̃|²_p + S̄' ξ̄²
+ 2 (S' ⟨w̃, ξ⟩_p + S̄' w̄ ξ̄)`. -/
theorem pNormSq_step_identity (κ abar τ R Q Qbar S1 Sb1 : ℝ) (h1 : R + τ * S1 ≠ 0)
    (h2 : R + τ * Sb1 ≠ 0) (x v ξ w : Fin p → ℝ)
    (hw : ∀ a, w a = x a + τ * (-(κ * x a) - abar * empMean x + v a)) :
    τ * (Q * pNormSq (empCentre x) + Qbar * empMean x ^ 2 + R * pNormSq v)
      + S1 * pNormSq (empCentre (w + ξ)) + Sb1 * empMean (w + ξ) ^ 2
      = (τ * Q + (1 - κ * τ) ^ 2 * R * S1 / (R + τ * S1)) * pNormSq (empCentre x)
        + (τ * Qbar + (1 - (κ + abar) * τ) ^ 2 * R * Sb1 / (R + τ * Sb1)) * empMean x ^ 2
        + τ * ((R + τ * S1) * pNormSq (fun a => empCentre v a
              + (1 - κ * τ) * S1 / (R + τ * S1) * empCentre x a)
          + (R + τ * Sb1) * (empMean v
              + (1 - (κ + abar) * τ) * Sb1 / (R + τ * Sb1) * empMean x) ^ 2)
        + (S1 * pNormSq (empCentre ξ) + Sb1 * empMean ξ ^ 2)
        + 2 * (S1 * pInner (empCentre w) ξ + Sb1 * empMean w * empMean ξ) := by
  have hwv : w = (1 - κ * τ) • x + τ • v + fun _ => -(τ * abar * empMean x) := by
    funext a
    simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmw : empMean w = (1 - (κ + abar) * τ) * empMean x + τ * empMean v := by
    rw [hwv, empMean_add, empMean_add, empMean_smul, empMean_smul, empMean_const]
    ring
  have hcw : empCentre w = (1 - κ * τ) • empCentre x + τ • empCentre v := by
    funext a
    simp only [empCentre, hmw, hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc' : empCentre (w + ξ) = empCentre w + empCentre ξ := by
    funext a
    simp only [empCentre, empMean_add, Pi.add_apply]
    ring
  have hk : (fun a => empCentre v a + (1 - κ * τ) * S1 / (R + τ * S1) * empCentre x a)
      = empCentre v + ((1 - κ * τ) * S1 / (R + τ * S1)) • empCentre x := by
    funext a
    simp
  rw [pNormSq_eq_centre_add v, hc', empMean_add, hk, pInner_empCentre_left w ξ, hcw, hmw]
  simp only [pNormSq_eq_pInner, pInner_add_left, pInner_add_right, pInner_smul_left,
    pInner_smul_right]
  rw [pInner_comm (empCentre v) (empCentre x), pInner_comm (empCentre ξ) (empCentre x),
    pInner_comm (empCentre ξ) (empCentre v)]
  generalize pInner (empCentre x) (empCentre x) = A
  generalize pInner (empCentre x) (empCentre v) = B
  generalize pInner (empCentre v) (empCentre v) = C
  generalize pInner (empCentre x) (empCentre ξ) = D
  generalize pInner (empCentre v) (empCentre ξ) = F
  generalize pInner (empCentre ξ) (empCentre ξ) = H
  field_simp
  ring

theorem empMean_affine (x : Fin p → ℝ) (α β : ℝ) :
    empMean (fun a => α * x a + β) = α * empMean x + β := by
  have h : (fun a => α * x a + β) = α • x + fun _ => β := by
    funext a
    simp
  rw [h, empMean_add, empMean_smul, empMean_const]

end Algebra

/-! ### Vectors of square-integrable variables -/

section Vectors

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {p : ℕ}

theorem memLp_empMean {F : Ω → Fin p → ℝ} (h : ∀ a, MemLp (fun ω => F ω a) 2 P) :
    MemLp (fun ω => empMean (F ω)) 2 P := by
  unfold empMean
  exact (memLp_finsetSum Finset.univ fun a _ => h a).const_mul _

theorem memLp_empCentre {F : Ω → Fin p → ℝ} (h : ∀ a, MemLp (fun ω => F ω a) 2 P) (a : Fin p) :
    MemLp (fun ω => empCentre (F ω) a) 2 P :=
  (h a).sub (memLp_empMean h)

theorem stronglyMeasurable_empMean {m : MeasurableSpace Ω} {F : Ω → Fin p → ℝ}
    (h : ∀ a, StronglyMeasurable[m] fun ω => F ω a) :
    StronglyMeasurable[m] fun ω => empMean (F ω) := by
  unfold empMean
  exact (Finset.stronglyMeasurable_fun_sum _ fun a _ => h a).const_mul _

theorem stronglyMeasurable_empCentre {m : MeasurableSpace Ω} {F : Ω → Fin p → ℝ}
    (h : ∀ a, StronglyMeasurable[m] fun ω => F ω a) (a : Fin p) :
    StronglyMeasurable[m] fun ω => empCentre (F ω) a :=
  (h a).sub (stronglyMeasurable_empMean h)

theorem integrable_pInner {F G : Ω → Fin p → ℝ} (hF : ∀ a, MemLp (fun ω => F ω a) 2 P)
    (hG : ∀ a, MemLp (fun ω => G ω a) 2 P) : Integrable (fun ω => pInner (F ω) (G ω)) P := by
  unfold pInner
  exact (integrable_finsetSum Finset.univ fun a _ => (hF a).integrable_mul (hG a)).const_mul _

theorem integrable_pNormSq {F : Ω → Fin p → ℝ} (hF : ∀ a, MemLp (fun ω => F ω a) 2 P) :
    Integrable (fun ω => pNormSq (F ω)) P := by
  simp_rw [pNormSq_eq_pInner]
  exact integrable_pInner hF hF

end Vectors

/-! ### The controlled particle system -/

section Control

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] {N p : ℕ}
  (G : HGridDrivers P N (LevyL2Integrand p (particleMarks ν p))) (c : InvData)

theorem ctrlState_zero (X₀ : Fin p → Ω → ℝ) (u : Fin N → Ω → Fin p → ℝ) (ω : Ω) (a : Fin p) :
    ctrlState G c X₀ u 0 ω a = X₀ a ω := by
  simp [ctrlState]

theorem ctrlState_succ (X₀ : Fin p → Ω → ℝ) (u : Fin N → Ω → Fin p → ℝ) (i : Fin N) (ω : Ω)
    (a : Fin p) :
    ctrlState G c X₀ u i.succ ω a = ctrlState G c X₀ u i.castSucc ω a
      + G.τ * (-(c.κ * ctrlState G c X₀ u i.castSucc ω a)
        - c.abar * empMean (ctrlState G c X₀ u i.castSucc ω) + u i ω a)
      + particleNoise G c i ω a := by
  simp only [ctrlState, Fin.induction_succ]

theorem optState_zero (X₀ : Fin p → Ω → ℝ) (ω : Ω) (a : Fin p) :
    optState G c X₀ (0 : Fin (N + 1)) ω a = X₀ a ω := by
  simp [optState]

theorem optState_succ (X₀ : Fin p → Ω → ℝ) (i : Fin N) (ω : Ω) (a : Fin p) :
    optState G c X₀ i.succ ω a = optState G c X₀ i.castSucc ω a
      + G.τ * (-(c.κ * optState G c X₀ i.castSucc ω a)
        - c.abar * empMean (optState G c X₀ i.castSucc ω) + optCtrl G c X₀ i ω a)
      + particleNoise G c i ω a := by
  simp only [optState, optCtrl, Fin.induction_succ]

/-- The state of the discrete-optimal feedback is the closed-loop state. -/
theorem ctrlState_optCtrl (X₀ : Fin p → Ω → ℝ) :
    ctrlState G c X₀ (optCtrl G c X₀) = optState G c X₀ := by
  funext k
  induction k using Fin.induction with
  | zero => funext ω a; rw [ctrlState_zero, optState_zero]
  | succ i ih => funext ω a; rw [ctrlState_succ, optState_succ, ih]

theorem memLp_particleNoise (i : Fin N) (a : Fin p) :
    MemLp (fun ω => particleNoise G c i ω a) 2 P :=
  (G.step i).memLp_incrFun _

theorem stronglyMeasurable_particleNoise (i : Fin N) (a : Fin p) :
    StronglyMeasurable[G.ℱ i.succ] fun ω => particleNoise G c i ω a :=
  (G.step i).stronglyMeasurable_incrFun _

/-- **The increments are orthogonal to the past**: `𝔼[A ξᵢᵃ] = 0` for square-integrable
`ℱᵢ`-measurable `A`. -/
theorem integral_mul_particleNoise (i : Fin N) (a : Fin p) {A : Ω → ℝ} (hA : MemLp A 2 P)
    (hAm : StronglyMeasurable[G.ℱ i.castSucc] A) :
    ∫ ω, A ω * particleNoise G c i ω a ∂P = 0 := by
  have h := (G.step i).inner_toLp_I_eq_zero
    (toLpMeas (G.ℱ i.castSucc) (memLp_const (particleIntegrand ν p c a)) stronglyMeasurable_const)
    hA hAm
  rw [L2.inner_def] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hA.coeFn_toLp, (G.step i).coeFn_I_ae_eq_incrFun
    (toLpMeas (G.ℱ i.castSucc) (memLp_const (particleIntegrand ν p c a))
      stronglyMeasurable_const)] with ω h1 h2
  rw [h1, h2]
  simp [particleNoise, mul_comm]

/-- `𝔼 ⟨A, ξᵢ⟩_p = 0` for a square-integrable `ℱᵢ`-measurable vector `A`. -/
theorem integral_pInner_particleNoise (i : Fin N) {A : Ω → Fin p → ℝ}
    (hA : ∀ a, MemLp (fun ω => A ω a) 2 P)
    (hAm : ∀ a, StronglyMeasurable[G.ℱ i.castSucc] fun ω => A ω a) :
    ∫ ω, pInner (A ω) (particleNoise G c i ω) ∂P = 0 := by
  unfold pInner
  have hi : ∀ a ∈ Finset.univ, Integrable (fun ω => A ω a * particleNoise G c i ω a) P :=
    fun a _ => (hA a).integrable_mul (memLp_particleNoise G c i a)
  rw [integral_const_mul, integral_finsetSum _ hi]
  simp [integral_mul_particleNoise G c i _ (hA _) (hAm _)]

variable {G c}

/-- The controlled state of a square-integrable control is square integrable. -/
theorem memLp_ctrlState {X₀ : Fin p → Ω → ℝ} (hX₀ : ∀ a, MemLp (X₀ a) 2 P)
    {u : Fin N → Ω → Fin p → ℝ} (hu : IsL2Ctrl P u) (k : Fin (N + 1)) (a : Fin p) :
    MemLp (fun ω => ctrlState G c X₀ u k ω a) 2 P := by
  induction k using Fin.induction generalizing a with
  | zero => simp only [ctrlState_zero]; exact hX₀ a
  | succ i ih =>
    simp only [ctrlState_succ]
    exact ((ih a).add (((((ih a).const_mul _).neg.sub ((memLp_empMean ih).const_mul _)).add
      (hu i a)).const_mul _)).add (memLp_particleNoise G c i a)

/-- The controlled state of an adapted control is adapted. -/
theorem stronglyMeasurable_ctrlState {X₀ : Fin p → Ω → ℝ}
    (hX₀ : ∀ a, StronglyMeasurable[G.ℱ 0] (X₀ a)) {u : Fin N → Ω → Fin p → ℝ}
    (hu : IsAdaptedCtrl G u) (k : Fin (N + 1)) (a : Fin p) :
    StronglyMeasurable[G.ℱ k] fun ω => ctrlState G c X₀ u k ω a := by
  induction k using Fin.induction generalizing a with
  | zero => simp only [ctrlState_zero]; exact hX₀ a
  | succ i ih =>
    simp only [ctrlState_succ]
    have hle := G.mono (Fin.castSucc_lt_succ (i := i)).le
    have ih' : ∀ a, StronglyMeasurable[G.ℱ i.succ] fun ω => ctrlState G c X₀ u i.castSucc ω a :=
      fun a => (ih a).mono hle
    exact ((ih' a).add (((((ih' a).const_mul _).neg.sub
      ((stronglyMeasurable_empMean ih').const_mul _)).add ((hu i a).mono hle)).const_mul _)).add
      (stronglyMeasurable_particleNoise G c i a)

/-- The closed-loop state of the discrete-optimal feedback is square integrable. -/
theorem memLp_optState {X₀ : Fin p → Ω → ℝ} (hX₀ : ∀ a, MemLp (X₀ a) 2 P) (k : Fin (N + 1))
    (a : Fin p) : MemLp (fun ω => optState G c X₀ k ω a) 2 P := by
  induction k using Fin.induction generalizing a with
  | zero => simp only [optState_zero]; exact hX₀ a
  | succ i ih =>
    simp only [optState_succ, optCtrl]
    have hm := memLp_empMean ih
    exact ((ih a).add (((((ih a).const_mul _).neg.sub (hm.const_mul _)).add
      ((((ih a).sub hm).const_mul _).neg.sub (hm.const_mul _))).const_mul _)).add
      (memLp_particleNoise G c i a)

/-- The closed-loop state of the discrete-optimal feedback is adapted. -/
theorem stronglyMeasurable_optState {X₀ : Fin p → Ω → ℝ}
    (hX₀ : ∀ a, StronglyMeasurable[G.ℱ 0] (X₀ a)) (k : Fin (N + 1)) (a : Fin p) :
    StronglyMeasurable[G.ℱ k] fun ω => optState G c X₀ k ω a := by
  induction k using Fin.induction generalizing a with
  | zero => simp only [optState_zero]; exact hX₀ a
  | succ i ih =>
    simp only [optState_succ, optCtrl]
    have hle := G.mono (Fin.castSucc_lt_succ (i := i)).le
    have ih' : ∀ a, StronglyMeasurable[G.ℱ i.succ] fun ω => optState G c X₀ i.castSucc ω a :=
      fun a => (ih a).mono hle
    have hm := stronglyMeasurable_empMean ih'
    exact ((ih' a).add (((((ih' a).const_mul _).neg.sub (hm.const_mul _)).add
      ((((ih' a).sub hm).const_mul _).neg.sub (hm.const_mul _))).const_mul _)).add
      (stronglyMeasurable_particleNoise G c i a)

/-- The discrete-optimal feedback is square integrable. -/
theorem isL2Ctrl_optCtrl {X₀ : Fin p → Ω → ℝ} (hX₀ : ∀ a, MemLp (X₀ a) 2 P) :
    IsL2Ctrl P (optCtrl G c X₀) := fun i a => by
  have h := memLp_optState (G := G) (c := c) hX₀ i.castSucc
  have hm := memLp_empMean h
  exact (((h a).sub hm).const_mul _).neg.sub (hm.const_mul _)

/-- The discrete-optimal feedback is adapted. -/
theorem isAdaptedCtrl_optCtrl {X₀ : Fin p → Ω → ℝ}
    (hX₀ : ∀ a, StronglyMeasurable[G.ℱ 0] (X₀ a)) : IsAdaptedCtrl G (optCtrl G c X₀) :=
  fun i a => by
    have h := stronglyMeasurable_optState (G := G) (c := c) hX₀ i.castSucc
    have hm := stronglyMeasurable_empMean h
    exact (((h a).sub hm).const_mul _).neg.sub (hm.const_mul _)

/-! ### The decomposition of the cost -/

variable (G c)

/-- The value function `Vₖ(x) = Sₖ |x̃|²_p + S̄ₖ x̄²`. -/
noncomputable def ctrlValue (k : Fin (N + 1)) (x : Fin p → ℝ) : ℝ :=
  c.S G.τ N k * pNormSq (empCentre x) + c.Sbar G.τ N k * empMean x ^ 2

/-- The weighted squared deviation of a control from the feedback at the step `i`:
`τ [(R + τ S_{i+1}) |ũᵢ + kᵢ X̃ᵢ|²_p + (R + τ S̄_{i+1}) (ūᵢ + k̄ᵢ X̄ᵢ)²]`. -/
noncomputable def ctrlGap (X : Fin (N + 1) → Ω → Fin p → ℝ) (u : Fin N → Ω → Fin p → ℝ)
    (i : Fin N) (ω : Ω) : ℝ :=
  G.τ * ((c.R + G.τ * c.S G.τ N i.succ)
      * pNormSq (fun a => empCentre (u i ω) a + c.gain G.τ N i * empCentre (X i.castSucc ω) a)
    + (c.R + G.τ * c.Sbar G.τ N i.succ)
      * (empMean (u i ω) + c.gainBar G.τ N i * empMean (X i.castSucc ω)) ^ 2)

/-- The noise term `S_{i+1} |ξ̃ᵢ|²_p + S̄_{i+1} ξ̄ᵢ²` of the step `i`. -/
noncomputable def ctrlNoiseQ (i : Fin N) (ω : Ω) : ℝ :=
  c.S G.τ N i.succ * pNormSq (empCentre (particleNoise G c i ω))
    + c.Sbar G.τ N i.succ * empMean (particleNoise G c i ω) ^ 2

/-- The drift part `wᵢ = Xᵢ + τ (−κ Xᵢ − ā X̄ᵢ 𝟙 + uᵢ)` of the step `i`. -/
noncomputable def ctrlDrift (X : Fin (N + 1) → Ω → Fin p → ℝ) (u : Fin N → Ω → Fin p → ℝ)
    (i : Fin N) (ω : Ω) (a : Fin p) : ℝ :=
  X i.castSucc ω a + G.τ * (-(c.κ * X i.castSucc ω a) - c.abar * empMean (X i.castSucc ω)
    + u i ω a)

/-- The cross term `2 (S_{i+1} ⟨w̃ᵢ, ξᵢ⟩_p + S̄_{i+1} w̄ᵢ ξ̄ᵢ)` of the step `i`. -/
noncomputable def ctrlCross (X : Fin (N + 1) → Ω → Fin p → ℝ) (u : Fin N → Ω → Fin p → ℝ)
    (i : Fin N) (ω : Ω) : ℝ :=
  2 * (c.S G.τ N i.succ * pInner (empCentre (ctrlDrift G c X u i ω)) (particleNoise G c i ω)
    + c.Sbar G.τ N i.succ * empMean (ctrlDrift G c X u i ω) * empMean (particleNoise G c i ω))

variable {G c}

/-- **The pathwise decomposition of the cost**: for `R > 0` and nonnegative costs,
`cost = V₀(X₀) + ∑ᵢ (gapᵢ + qᵢ + crossᵢ)` along the state of every control. -/
theorem ctrlCost_eq [NeZero p] (hR : 0 < c.R) (hQ : 0 ≤ c.Q) (hQbar : 0 ≤ c.Qbar)
    (hQT : 0 ≤ c.QT) (hQbarT : 0 ≤ c.QbarT) (X₀ : Fin p → Ω → ℝ) (u : Fin N → Ω → Fin p → ℝ)
    (ω : Ω) :
    ctrlCost G c (ctrlState G c X₀ u) u ω
      = ctrlValue G c 0 (ctrlState G c X₀ u 0 ω)
        + ∑ i, (ctrlGap G c (ctrlState G c X₀ u) u i ω + ctrlNoiseQ G c i ω
          + ctrlCross G c (ctrlState G c X₀ u) u i ω) := by
  set X := ctrlState G c X₀ u with hX
  have hτ := G.τ_nonneg
  have hstep : ∀ i : Fin N, G.τ * (c.Q * pNormSq (empCentre (X i.castSucc ω))
      + c.Qbar * empMean (X i.castSucc ω) ^ 2 + c.R * pNormSq (u i ω))
      = ctrlValue G c i.castSucc (X i.castSucc ω) - ctrlValue G c i.succ (X i.succ ω)
        + (ctrlGap G c X u i ω + ctrlNoiseQ G c i ω + ctrlCross G c X u i ω) := by
    intro i
    have hsucc : X i.succ ω = ctrlDrift G c X u i ω + particleNoise G c i ω := by
      funext a
      rw [hX, ctrlState_succ]
      rfl
    have h1 := ctrlRic_weight_pos (k := c.κ) (N := N) hR hQ hQT hτ i.succ
    have h2 := ctrlRic_weight_pos (k := c.κ + c.abar) (N := N) hR hQbar hQbarT hτ i.succ
    have key := pNormSq_step_identity c.κ c.abar G.τ c.R c.Q c.Qbar (c.S G.τ N i.succ)
      (c.Sbar G.τ N i.succ) h1.ne' h2.ne' (X i.castSucc ω) (u i ω) (particleNoise G c i ω)
      (ctrlDrift G c X u i ω) fun a => rfl
    have hS : c.S G.τ N i.castSucc = G.τ * c.Q + (1 - c.κ * G.τ) ^ 2 * c.R * c.S G.τ N i.succ
        / (c.R + G.τ * c.S G.τ N i.succ) := ctrlRic_castSucc i
    have hSb : c.Sbar G.τ N i.castSucc = G.τ * c.Qbar + (1 - (c.κ + c.abar) * G.τ) ^ 2 * c.R
        * c.Sbar G.τ N i.succ / (c.R + G.τ * c.Sbar G.τ N i.succ) := ctrlRic_castSucc i
    have hk : c.gain G.τ N i = (1 - c.κ * G.τ) * c.S G.τ N i.succ
        / (c.R + G.τ * c.S G.τ N i.succ) := rfl
    have hkb : c.gainBar G.τ N i = (1 - (c.κ + c.abar) * G.τ) * c.Sbar G.τ N i.succ
        / (c.R + G.τ * c.Sbar G.τ N i.succ) := rfl
    rw [← hk, ← hkb, ← hS, ← hSb] at key
    simp only [ctrlValue, ctrlGap, ctrlNoiseQ, ctrlCross, hsucc]
    linarith [key]
  have htel : ∑ i : Fin N, (ctrlValue G c i.castSucc (X i.castSucc ω)
      - ctrlValue G c i.succ (X i.succ ω))
      = ctrlValue G c 0 (X 0 ω) - ctrlValue G c (Fin.last N) (X (Fin.last N) ω) := by
    have h := cum_telescope (fun k => ctrlValue G c k (X k ω)) (Fin.last N)
    rw [cum_last] at h
    rw [← neg_sub, ← h, ← Finset.sum_neg_distrib]
    simp
  have hlast : ctrlValue G c (Fin.last N) (X (Fin.last N) ω)
      = c.QT * pNormSq (empCentre (X (Fin.last N) ω))
        + c.QbarT * empMean (X (Fin.last N) ω) ^ 2 := by
    simp only [ctrlValue, InvData.S, InvData.Sbar, ctrlRic_last]
  unfold ctrlCost
  rw [Finset.sum_congr rfl fun i _ => hstep i, Finset.sum_add_distrib, htel]
  linarith [hlast]

/-- The cross term of every step has mean zero. -/
theorem integral_ctrlCross {X₀ : Fin p → Ω → ℝ} (hX₀ : ∀ a, MemLp (X₀ a) 2 P)
    (hX₀m : ∀ a, StronglyMeasurable[G.ℱ 0] (X₀ a)) {u : Fin N → Ω → Fin p → ℝ}
    (hu : IsAdaptedCtrl G u) (hu2 : IsL2Ctrl P u) (i : Fin N) :
    ∫ ω, ctrlCross G c (ctrlState G c X₀ u) u i ω ∂P = 0 := by
  have hX := memLp_ctrlState (G := G) (c := c) hX₀ hu2 i.castSucc
  have hXm := stronglyMeasurable_ctrlState (G := G) (c := c) hX₀m hu i.castSucc
  have hw : ∀ a, MemLp (fun ω => ctrlDrift G c (ctrlState G c X₀ u) u i ω a) 2 P := fun a =>
    (hX a).add (((((hX a).const_mul _).neg.sub ((memLp_empMean hX).const_mul _)).add
      (hu2 i a)).const_mul _)
  have hwm : ∀ a, StronglyMeasurable[G.ℱ i.castSucc]
      fun ω => ctrlDrift G c (ctrlState G c X₀ u) u i ω a := fun a =>
    (hXm a).add (((((hXm a).const_mul _).neg.sub
      ((stronglyMeasurable_empMean hXm).const_mul _)).add (hu i a)).const_mul _)
  have hξ := memLp_particleNoise G c i
  have e : ∀ ω, ctrlCross G c (ctrlState G c X₀ u) u i ω
      = 2 * (c.S G.τ N i.succ * pInner (empCentre (ctrlDrift G c (ctrlState G c X₀ u) u i ω))
          (particleNoise G c i ω)
        + c.Sbar G.τ N i.succ * pInner (fun _ => empMean (ctrlDrift G c (ctrlState G c X₀ u) u i ω))
          (particleNoise G c i ω)) := by
    intro ω
    rw [(pInner_comm _ _).trans (pInner_const_right _ _), ctrlCross]
    ring
  have h1 := integral_pInner_particleNoise G c i (memLp_empCentre hw)
    (stronglyMeasurable_empCentre hwm)
  have h2 := integral_pInner_particleNoise G c i (A := fun ω _ =>
    empMean (ctrlDrift G c (ctrlState G c X₀ u) u i ω)) (fun _ => memLp_empMean hw)
    (fun _ => stronglyMeasurable_empMean hwm)
  have i1 := integrable_pInner (memLp_empCentre hw) hξ
  have i2 := integrable_pInner (F := fun ω _ =>
    empMean (ctrlDrift G c (ctrlState G c X₀ u) u i ω)) (fun _ => memLp_empMean hw) hξ
  simp_rw [e]
  rw [integral_const_mul, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
    integral_const_mul, h1, h2]
  ring

/-- **The cost of a square-integrable adapted control**: for `R > 0` and nonnegative costs,
`J_{π,p}(u) = 𝔼 V₀(X₀) + ∑ᵢ 𝔼 qᵢ + 𝔼 ∑ᵢ gapᵢ(u)`. -/
theorem costJ_eq [NeZero p] (hR : 0 < c.R) (hQ : 0 ≤ c.Q) (hQbar : 0 ≤ c.Qbar)
    (hQT : 0 ≤ c.QT) (hQbarT : 0 ≤ c.QbarT) {X₀ : Fin p → Ω → ℝ} (hX₀ : ∀ a, MemLp (X₀ a) 2 P)
    (hX₀m : ∀ a, StronglyMeasurable[G.ℱ 0] (X₀ a)) {u : Fin N → Ω → Fin p → ℝ}
    (hu : IsAdaptedCtrl G u) (hu2 : IsL2Ctrl P u) :
    costJ G c X₀ u = ∫ ω, ctrlValue G c 0 (fun a => X₀ a ω) ∂P
      + ∑ i, ∫ ω, ctrlNoiseQ G c i ω ∂P
      + ∫ ω, ∑ i, ctrlGap G c (ctrlState G c X₀ u) u i ω ∂P := by
  set X := ctrlState G c X₀ u with hXdef
  have hX0 : ∀ ω, X 0 ω = fun a => X₀ a ω := fun ω => funext fun a => ctrlState_zero G c X₀ u ω a
  have hXL := memLp_ctrlState (G := G) (c := c) hX₀ hu2
  have iV : Integrable (fun ω => ctrlValue G c 0 (fun a => X₀ a ω)) P :=
    ((integrable_pNormSq (memLp_empCentre (F := fun ω a => X₀ a ω) hX₀)).const_mul _).add
      ((memLp_empMean (F := fun ω a => X₀ a ω) hX₀).integrable_sq.const_mul _)
  have iG : ∀ i, Integrable (ctrlGap G c X u i) P := fun i => by
    have h1 : ∀ a, MemLp (fun ω => empCentre (u i ω) a
        + c.gain G.τ N i * empCentre (X i.castSucc ω) a) 2 P := fun a =>
      (memLp_empCentre (hu2 i) a).add ((memLp_empCentre (hXL i.castSucc) a).const_mul _)
    have h2 := (memLp_empMean (hu2 i)).add ((memLp_empMean (hXL i.castSucc)).const_mul
      (c.gainBar G.τ N i))
    exact ((((integrable_pNormSq h1).const_mul _).add (h2.integrable_sq.const_mul _)).const_mul _)
  have iQ : ∀ i, Integrable (fun ω => ctrlNoiseQ G c i ω) P := fun i => by
    unfold ctrlNoiseQ
    exact ((integrable_pNormSq (memLp_empCentre (memLp_particleNoise G c i))).const_mul _).add
      ((memLp_empMean (memLp_particleNoise G c i)).integrable_sq.const_mul _)
  have iC : ∀ i, Integrable (fun ω => ctrlCross G c X u i ω) P := fun i => by
    have hX := hXL i.castSucc
    have hw : ∀ a, MemLp (fun ω => ctrlDrift G c X u i ω a) 2 P := fun a =>
      (hX a).add (((((hX a).const_mul _).neg.sub ((memLp_empMean hX).const_mul _)).add
        (hu2 i a)).const_mul _)
    unfold ctrlCross
    exact (((integrable_pInner (memLp_empCentre hw) (memLp_particleNoise G c i)).const_mul _).add
      ((((memLp_empMean hw).const_mul _).integrable_mul
        (memLp_empMean (memLp_particleNoise G c i))))).const_mul _
  have iG' : ∀ i, Integrable (fun ω => ctrlGap G c X u i ω) P := iG
  have iS : Integrable (fun ω => ∑ i, (ctrlGap G c X u i ω + ctrlNoiseQ G c i ω
      + ctrlCross G c X u i ω)) P :=
    integrable_finsetSum _ fun i _ => ((iG' i).add (iQ i)).add (iC i)
  have e1 : ∫ ω, ∑ i, (ctrlGap G c X u i ω + ctrlNoiseQ G c i ω + ctrlCross G c X u i ω) ∂P
      = ∑ i, ∫ ω, (ctrlGap G c X u i ω + ctrlNoiseQ G c i ω + ctrlCross G c X u i ω) ∂P :=
    integral_finsetSum _ fun i _ => ((iG' i).add (iQ i)).add (iC i)
  have e2 : ∫ ω, ∑ i, ctrlGap G c X u i ω ∂P = ∑ i, ∫ ω, ctrlGap G c X u i ω ∂P :=
    integral_finsetSum _ fun i _ => iG' i
  unfold costJ
  rw [integral_congr_ae (Eventually.of_forall fun ω =>
    ctrlCost_eq hR hQ hQbar hQT hQbarT X₀ u ω)]
  simp only [← hXdef, hX0]
  rw [integral_add iV iS, e1, e2]
  have hsplit : ∀ i, ∫ ω, (ctrlGap G c X u i ω + ctrlNoiseQ G c i ω + ctrlCross G c X u i ω) ∂P
      = ∫ ω, ctrlGap G c X u i ω ∂P + ∫ ω, ctrlNoiseQ G c i ω ∂P := fun i => by
    have i12 : Integrable (fun ω => ctrlGap G c X u i ω + ctrlNoiseQ G c i ω) P :=
      (iG' i).add (iQ i)
    rw [integral_add i12 (iC i), integral_add (iG' i) (iQ i),
      integral_ctrlCross hX₀ hX₀m hu hu2 i, add_zero]
  simp only [hsplit, Finset.sum_add_distrib]
  ring

/-- Along its own state, the discrete-optimal feedback has no deviation from the feedback. -/
theorem ctrlGap_optCtrl [NeZero p] (X₀ : Fin p → Ω → ℝ) (i : Fin N) (ω : Ω) :
    ctrlGap G c (ctrlState G c X₀ (optCtrl G c X₀)) (optCtrl G c X₀) i ω = 0 := by
  rw [ctrlState_optCtrl]
  have hm : empMean (optCtrl G c X₀ i ω)
      = -(c.gainBar G.τ N i * empMean (optState G c X₀ i.castSucc ω)) := by
    have e : optCtrl G c X₀ i ω = fun a => (-c.gain G.τ N i) * optState G c X₀ i.castSucc ω a
        + (c.gain G.τ N i * empMean (optState G c X₀ i.castSucc ω)
          - c.gainBar G.τ N i * empMean (optState G c X₀ i.castSucc ω)) := by
      funext a
      simp only [optCtrl]
      ring
    rw [e, empMean_affine]
    ring
  have hc : (fun a => empCentre (optCtrl G c X₀ i ω) a
      + c.gain G.τ N i * empCentre (optState G c X₀ i.castSucc ω) a) = 0 := by
    funext a
    simp only [empCentre, hm, Pi.zero_apply, optCtrl]
    ring
  unfold ctrlGap
  rw [hc, hm]
  simp [pNormSq]

/-- **Proposition 6.2(i)**: for `R > 0`, nonnegative costs and every square-integrable adapted
control `u` with state `X`, `ℛ_{π,p}(u) = 𝔼 ∑_{i<N} τ [(R + τ S_{i+1}) |ũᵢ + kᵢ X̃ᵢ|²_p
+ (R + τ S̄_{i+1}) |ūᵢ + k̄ᵢ X̄ᵢ|²]`. -/
theorem regret_eq_sum [NeZero p] (hR : 0 < c.R) (hQ : 0 ≤ c.Q) (hQbar : 0 ≤ c.Qbar)
    (hQT : 0 ≤ c.QT) (hQbarT : 0 ≤ c.QbarT) {X₀ : Fin p → Ω → ℝ} (hX₀ : ∀ a, MemLp (X₀ a) 2 P)
    (hX₀m : ∀ a, StronglyMeasurable[G.ℱ 0] (X₀ a)) {u : Fin N → Ω → Fin p → ℝ}
    (hu : IsAdaptedCtrl G u) (hu2 : IsL2Ctrl P u) :
    regret G c X₀ u = ∫ ω, ∑ i, ctrlGap G c (ctrlState G c X₀ u) u i ω ∂P := by
  unfold regret
  rw [costJ_eq hR hQ hQbar hQT hQbarT hX₀ hX₀m hu hu2,
    costJ_eq hR hQ hQbar hQT hQbarT hX₀ hX₀m (isAdaptedCtrl_optCtrl hX₀m)
      (isL2Ctrl_optCtrl hX₀)]
  simp only [ctrlGap_optCtrl, Finset.sum_const_zero, integral_zero]
  ring

end Control

end APosteriori
