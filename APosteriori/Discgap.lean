/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.SampledEstimator

/-!
# The estimator of the grid sampling (B.3)

Let `Θ = (X, Y, Z, U)` be a solution of (1.1) in the class `𝒮` over the enlarged filtration and
`Θ̌` its grid sampling on `N` steps of size `τ = T / N`, a bare candidate over the grid drivers
`levyL2GridDriversEnl`. Its estimator of Definition 3.9, with the initial datum `ξ₀` of the
solution and the coefficients read along `Θ̌` at its own laws, satisfies

`Eπ(Θ̌) ≤ (4T + 8) ∑ᵢ ∫_{tᵢ}^{tᵢ₊₁} 𝔼[|δᵢb|² + |δᵢσ|²_F + |δᵢf|² + ‖δᵢh‖²_{L²(ν)}] ds
  + 8 ∑ᵢ 𝔼 ∫_{tᵢ}^{tᵢ₊₁} (|Z_s − Žᵢ|²_F + ‖U_s − Ǔᵢ‖²_{L²(ν)}) ds`,

and by (B.2) of Lemma B.1,

`Eπ(Θ̌) ≤ K (ω(τ)² + Reg(τ))`,   `K = max((4T + 8)·20 L² max(T, 1) + 8, (4T + 8)·24 M)`,

with `ω` the coefficient time modulus (6.3), `Reg` the path-regularity modulus (6.2)
and `M = T (1 + 2 (sup_t 𝔼|X_t|² + sup_t 𝔼|Y_t|²)) + 2 (𝔼 ∫_0^T |Z|²_F + 𝔼 ∫_0^T ‖U‖²_{L²(ν)})`,
finite for a solution in `𝒮` and independent of `N`. The residuals `Cˣᵢ, Cʸᵢ` of `Θ̌` are the gaps
`X̌ − X̄`, `Y̌ − Ȳ` between the sampled states and the auxiliary tuple of the paper that runs the
scheme with the coefficients frozen along `Θ̌`, so this is (B.3).

## Main definitions

* `discGapConst` — the constant `K`.

## Main statements

* `Epi_sampledCand_le_freezeSum` — the estimator of `Θ̌` by the freezing sum and `Reg`.
* `Epi_sampledCand_le` — (B.3).
* `discGapConst_lt_top_of_lt_top` — `K < ∞` for a finite moment constant `M`.
-/

open MeasureTheory ProbabilityTheory Filter MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
            APosteriori.CoupledFBSDEJ LevyStochCalc LevyStochCalc.Driver
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

universe u v w

/-- The constant `max((4T + 8)·20 L² max(T, 1) + 8, (4T + 8)·24 M)` of (B.3), for the
moment constant `M` of the solution. -/
noncomputable def discGapConst (L T : ℝ) (M : ℝ≥0∞) : ℝ≥0∞ :=
  max ((4 * ENNReal.ofReal T + 8) * ENNReal.ofReal (20 * L ^ 2 * max T 1) + 8)
    ((4 * ENNReal.ofReal T + 8) * (24 * M))

/-- The constant of (B.3) is finite for a finite moment constant. -/
theorem discGapConst_lt_top_of_lt_top (L T : ℝ) {M : ℝ≥0∞} (hM : M < ⊤) :
    discGapConst L T M < ⊤ :=
  have h4 : 4 * ENNReal.ofReal T + 8 < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top, by norm_num⟩
  max_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top h4 ENNReal.ofReal_lt_top, by norm_num⟩)
    (ENNReal.mul_lt_top h4 (ENNReal.mul_lt_top (by norm_num) hM))

/-- `𝔼 f² ≤ 𝔼|f|²` in `[0, ∞]`, for every real `f`. -/
theorem ofReal_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (f : Ω → ℝ) :
    ENNReal.ofReal (∫ ω, f ω ^ 2 ∂P) ≤ ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P := by
  rw [← Real.enorm_eq_ofReal (integral_nonneg fun ω => sq_nonneg (f ω))]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun ω => ?_))
  rw [enorm_pow]

/-- `∑ₐ (2 (c xₐ) + 2 (2 yₐ + 2 zₐ)) = 2 c ∑ₐ xₐ + 4 ∑ₐ yₐ + 4 ∑ₐ zₐ` in `[0, ∞]`. -/
theorem sum_two_mul_add {ι : Type*} (S : Finset ι) (c : ℝ≥0∞) (x y z : ι → ℝ≥0∞) :
    ∑ a ∈ S, (2 * (c * x a) + 2 * (2 * y a + 2 * z a))
      = 2 * c * ∑ a ∈ S, x a + 4 * ∑ a ∈ S, y a + 4 * ∑ a ∈ S, z a := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} {D : LevyDriver.{u, v, w} P d ν}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T L : ℝ} {N : ℕ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}
  (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hτ : 0 < T / N) (hJ : JointBorel T C)
  (hI : (sampledCand h hτ).toTuple.EvalMemLp C T)

include hJ hI in
/-- **The estimator of the grid sampling by the freezing sum and the integrand part of `Reg`**:
under the joint Borel measurability of §2.3, with the coefficients along `Θ̌` square integrable,
`Eπ(Θ̌) ≤ (4T + 8) · freezeSum + 8 · regIntegrand`, for the initial datum `ξ₀` of the solution. -/
theorem Epi_sampledCand_le_freezeSum [NeZero N] :
    ENNReal.ofReal ((sampledCand h hτ).Epi C T ξ₀)
      ≤ (4 * ENNReal.ofReal T + 8) * freezeSum (enlJoint 𝒢₀ D h𝒢₀) P ν T N C X Y Z U
        + 8 * regIntegrand (enlJoint 𝒢₀ D h𝒢₀) P ν T N Z U := by
  have hT := pos_of_div_pos hτ
  set Θ := sampledCand h hτ with hΘ
  set F := freezeSum (enlJoint 𝒢₀ D h𝒢₀) P ν T N C X Y Z U with hF
  set R := regIntegrand (enlJoint 𝒢₀ D h𝒢₀) P ν T N Z U with hR
  have h0 : ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂P = 0 :=
    Finset.sum_eq_zero fun a _ => integral_eq_zero_of_ae (by
      filter_upwards [sampledCand_X_zero_ae h hτ a] with ω hω
      change (Θ.X a 0 ω - ξ₀ a ω) ^ 2 = 0
      rw [show Θ.X a 0 ω = ξ₀ a ω from hω]
      ring)
  have hN : ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG C c ω) ^ 2 ∂P = 0 :=
    Finset.sum_eq_zero fun c _ => integral_eq_zero_of_ae (by
      filter_upwards [sampledCand_Y_last_ae h hτ c] with ω hω
      change (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG C c ω) ^ 2 = 0
      rw [show Θ.Y c (Fin.last N) ω = Θ.toTuple.evalG C c ω from hω]
      ring)
  have hX : ∀ i, ENNReal.ofReal (∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂P)
      ≤ (2 * ENNReal.ofReal T + 8) * F := fun i => by
    calc ENNReal.ofReal (∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂P)
        = ∑ a, ENNReal.ofReal (∫ ω, Θ.resX C T i a ω ^ 2 ∂P) :=
          ENNReal.ofReal_sum_of_nonneg fun a _ => integral_nonneg fun ω => sq_nonneg _
      _ ≤ ∑ a, ∫⁻ ω, ‖Θ.resX C T i a ω‖ₑ ^ 2 ∂P :=
          Finset.sum_le_sum fun a _ => ofReal_integral_sq_le _
      _ ≤ _ := Finset.sum_le_sum fun a _ => lintegral_resX_sampledCand_le h hτ hJ hI i a
      _ = 2 * ENNReal.ofReal T * ∑ a, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j)
            (gridPt T N (j + 1)), ‖driftProc P T C X Y Z U a ω s
              - Θ.toTuple.evalB C T j a ω‖ₑ ^ 2 ∂volume ∂P
          + 4 * ∑ a, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
            ∑ l, ‖diffusionProc P T C X Y Z U a s ω l
              - (Θ.toTuple.evalS C T j a ω).fst l‖ₑ ^ 2 ∂volume ∂P
          + 4 * ∑ a, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
            ∫⁻ e, ‖jumpProc T γ a s ω e - (Θ.toTuple.evalS C T j a ω).snd e‖ₑ ^ 2
              ∂ν ∂volume ∂P := by
          exact sum_two_mul_add _ _ _ _ _
      _ ≤ 2 * ENNReal.ofReal T * F + 4 * F + 4 * F := by
          gcongr
          · exact sum_drift_le_freezeSum h hτ hJ
          · exact sum_diffusion_le_freezeSum h hτ hJ
          · exact sum_jump_le_freezeSum h hτ hJ
      _ = (2 * ENNReal.ofReal T + 8) * F := by ring
  have hY : ∀ i, ENNReal.ofReal (∑ c, ∫ ω, Θ.resY C T i c ω ^ 2 ∂P)
      ≤ 2 * ENNReal.ofReal T * F + 8 * R := fun i => by
    calc ENNReal.ofReal (∑ c, ∫ ω, Θ.resY C T i c ω ^ 2 ∂P)
        = ∑ c, ENNReal.ofReal (∫ ω, Θ.resY C T i c ω ^ 2 ∂P) :=
          ENNReal.ofReal_sum_of_nonneg fun c _ => integral_nonneg fun ω => sq_nonneg _
      _ ≤ ∑ c, ∫⁻ ω, ‖Θ.resY C T i c ω‖ₑ ^ 2 ∂P :=
          Finset.sum_le_sum fun c _ => ofReal_integral_sq_le _
      _ ≤ _ := Finset.sum_le_sum fun c _ => lintegral_resY_sampledCand_le h hτ hJ i c
      _ = 2 * ENNReal.ofReal T * ∑ c, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j)
            (gridPt T N (j + 1)), ‖driverProc P T C X Y Z U c ω s
              - Θ.toTuple.evalF C T j c ω‖ₑ ^ 2 ∂volume ∂P
          + 4 * ∑ c, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
            ∑ l, ‖Z c s ω l - (Θ.Z c j ω).fst l‖ₑ ^ 2 ∂volume ∂P
          + 4 * ∑ c, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
            ∫⁻ e, ‖U c s ω e - (Θ.Z c j ω).snd e‖ₑ ^ 2 ∂ν ∂volume ∂P := by
          exact sum_two_mul_add _ _ _ _ _
      _ ≤ 2 * ENNReal.ofReal T * F + 4 * R + 4 * R := by
          gcongr
          · exact sum_driver_le_freezeSum h hτ hJ
          · exact sum_Z_le_regIntegrand h hτ
          · exact sum_U_le_regIntegrand h hτ
      _ = 2 * ENNReal.ofReal T * F + 8 * R := by ring
  have hsup : ∀ {g : Fin N → ℝ} {B : ℝ≥0∞}, (∀ i, ENNReal.ofReal (g i) ≤ B) →
      ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty g) ≤ B := fun {g B} hg => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    rw [hi]
    exact hg i
  calc ENNReal.ofReal (Θ.Epi C T ξ₀)
      = ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
            (fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂P)
          + Finset.univ.sup' Finset.univ_nonempty
            (fun i => ∑ c, ∫ ω, Θ.resY C T i c ω ^ 2 ∂P)) := by
        rw [HVecCand.Epi, h0, hN, zero_add, zero_add]
    _ ≤ ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
            (fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂P))
          + ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
            (fun i => ∑ c, ∫ ω, Θ.resY C T i c ω ^ 2 ∂P)) := ENNReal.ofReal_add_le
    _ ≤ (2 * ENNReal.ofReal T + 8) * F + (2 * ENNReal.ofReal T * F + 8 * R) :=
        add_le_add (hsup hX) (hsup hY)
    _ = _ := by ring

include hJ hI in
/-- **(B.3): the estimator of the grid sampling.** Let `Θ = (X, Y, Z, U)` be a solution of
(1.1) in `𝒮` over the enlarged filtration with initial datum `ξ₀`, `T > 0`, `N ≥ 1` steps of size
`τ = T / N`, let the coefficients satisfy the joint Borel measurability of §2.3 and Assumption 2.3
along the diagonal with constant `L`, and let the coefficients along the grid sampling `Θ̌` be
square integrable. Then `Θ̌` satisfies `Eπ(Θ̌) ≤ K (ω(τ)² + Reg(τ))`, `K = discGapConst L T M`
with `M` the moment constant of the solution, in `[0, ∞]`. -/
theorem Epi_sampledCand_le [NeZero N]
    (hLa : DiagonalLipschitzH (enlJoint 𝒢₀ D h𝒢₀) P T L C) :
    ENNReal.ofReal ((sampledCand h hτ).Epi C T ξ₀)
      ≤ discGapConst L T (freezeMoment P ν T X Y Z U)
        * (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U) := by
  have hT := pos_of_div_pos hτ
  set K := freezeMoment P ν T X Y Z U with hK
  set ω2 := timeModulus T C (T / N) ^ 2 with hω2
  set R := reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U with hR
  have hF := freezeSum_le h.toPaperWeakSolution hT (NeZero.pos N) hLa
  have hRI : regIntegrand (enlJoint 𝒢₀ D h𝒢₀) P ν T N Z U ≤ R := le_add_self
  calc ENNReal.ofReal ((sampledCand h hτ).Epi C T ξ₀)
      ≤ (4 * ENNReal.ofReal T + 8) * freezeSum (enlJoint 𝒢₀ D h𝒢₀) P ν T N C X Y Z U
        + 8 * regIntegrand (enlJoint 𝒢₀ D h𝒢₀) P ν T N Z U :=
        Epi_sampledCand_le_freezeSum h hτ hJ hI
    _ ≤ (4 * ENNReal.ofReal T + 8) * (ENNReal.ofReal (20 * L ^ 2 * max T 1) * R + 24 * K * ω2)
        + 8 * R := by gcongr
    _ = ((4 * ENNReal.ofReal T + 8) * ENNReal.ofReal (20 * L ^ 2 * max T 1) + 8) * R
        + (4 * ENNReal.ofReal T + 8) * (24 * K) * ω2 := by ring
    _ ≤ discGapConst L T K * R + discGapConst L T K * ω2 := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = discGapConst L T K * (ω2 + R) := by ring

end APosteriori
