/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec9InventoryComponents
import LevyStochCalc.Driver.GaussianInitial

/-!
# §9 of the a-posteriori paper, the components of the inventory true error: proofs

## Main statements

* `Dissertation.Acceptance.B.sec9_inventory_components` — the split of `Dπ` and its last two
  components.
* `Dissertation.Acceptance.B.sec9_inventory_components_hypotheses` — its hypotheses hold, with
  jump integrands `0` and `1` and positive `D_U`.
-/

open MeasureTheory ProbabilityTheory

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori LevyStochCalc.Driver

universe u v w

/-- §9, the components of the true error of the inventory candidates. -/
theorem sec9_inventory_components : PaperSpec.B.sec9_inventory_components.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ T N _ hτ Θ Θ' u u' hu hu' hM hM' DX DY DZ DU DM
  have hU : ∀ c i ω, ‖(Θ.Z c i ω - Θ'.Z c i ω).snd‖ ^ 2
      = (ν Set.univ).toReal * (u c i ω - u' c i ω) ^ 2 := fun c i ω => by
    have h := Lp.norm_const' (p := 2) (μ := ν) (c := u c i ω - u' c i ω) two_ne_zero
      ENNReal.ofNat_ne_top
    rw [WithLp.sub_snd, hu, hu', ← map_sub, h, mul_pow, Real.norm_eq_abs, sq_abs,
      ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg,
      measureReal_def]
    ring
  have hDM : DM = 0 := by
    simp [DM, hM, hM']
  refine ⟨?_, hDM⟩
  rw [HVecCand.Dpi_eq_fst_add_snd]
  have e : ∀ i, ∑ c, ∫ ω, ‖(Θ.Z c i ω - Θ'.Z c i ω).snd‖ ^ 2 ∂P
      = (ν Set.univ).toReal * ∑ c, ∫ ω, (u c i ω - u' c i ω) ^ 2 ∂P := fun i => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by simp only [hU, integral_const_mul]
  simp only [e, mul_add, Finset.sum_add_distrib, levyL2GridDriversEnl_τ, DX, DY, DZ, DU, DM,
    mul_assoc]
  ring

/-- The candidate with zero states and martingales and the constant integrand `z`. -/
noncomputable def constIntegrandCand {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {N : ℕ} (D : HGridDrivers μ N H) (n m : ℕ) (z : H) : HVecCand D n m where
  X _ _ _ := 0
  Y _ _ _ := 0
  Z _ _ _ := z
  M _ _ _ := 0
  memLp_X _ _ := memLp_const 0
  adapted_X _ _ := stronglyMeasurable_const
  memLp_Y _ _ := memLp_const 0
  adapted_Y _ _ := stronglyMeasurable_const
  memLp_Z _ _ := memLp_const z
  adapted_Z _ _ := stronglyMeasurable_const
  memLp_M _ _ := memLp_const 0
  adapted_M _ _ := stronglyMeasurable_const
  M_zero _ := Filter.EventuallyEq.rfl
  M_mart _ _ := by simp; rfl
  M_orth _ _ U := by simp

/-- **The hypotheses of the components of the inventory true error hold**, with a nonzero jump
component: over a probability space carrying a Lévy driver with `d = 1` and `ν = δ₀`, with
`𝒢₀ = ⊥` and `T = 1`, on every grid, the candidate with zero states and martingales and the
constant integrand `(0, 1)` against the candidate with zero integrand have jump integrands
constant in the mark, `1` and `0`, and vanishing orthogonal martingales. -/
theorem sec9_inventory_components_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P),
      ∀ (N : ℕ) [NeZero N] (hτ : 0 < (1 : ℝ) / N),
      ∃ (Θ Θ' : HVecCand (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1)
        (u u' : Fin 1 → Fin N → Ω → ℝ),
        (∀ c i ω, (Θ.Z c i ω).snd = Lp.const 2 (Measure.dirac (0 : ℝ)) (u c i ω))
        ∧ (∀ c i ω, (Θ'.Z c i ω).snd = Lp.const 2 (Measure.dirac (0 : ℝ)) (u' c i ω))
        ∧ (∀ c k, Θ.M c k = 0) ∧ (∀ c k, Θ'.M c k = 0)
        ∧ ∀ c i ω, u c i ω - u' c i ω = 1 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P), Nonempty (LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) :=
    LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, fun N _ hτ => ?_⟩
  refine ⟨constIntegrandCand _ 1 1 (WithLp.toLp 2 (0, Lp.const 2 (Measure.dirac (0 : ℝ)) 1)),
    constIntegrandCand _ 1 1 0, fun _ _ _ => 1, fun _ _ _ => 0, fun _ _ _ => rfl,
    fun _ _ _ => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => by norm_num⟩
  change (0 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 (Measure.dirac (0 : ℝ)))).snd = _
  rw [map_zero]
  rfl

end Dissertation.Acceptance.B
