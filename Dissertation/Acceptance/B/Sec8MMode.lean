/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8MMode
import Dissertation.Aposteriori.MModeEffectivity
import Dissertation.Acceptance.B.Sec4

/-!
# The orthogonal-martingale perturbation of §8.1.1: proofs

## Main statements

* `Dissertation.Acceptance.B.sec8_affine_M_zero` — the benchmark's exact martingale vanishes.
* `Dissertation.Acceptance.B.sec8_Mmode` — an M-only perturbation has `Dπ = Eπ`, both equal to its
  terminal martingale energy.
* `Dissertation.Acceptance.B.sec8_reliability_ge_one` — a reliability constant valid for all
  candidates is at least one.
* `Dissertation.Acceptance.B.sec8_Mmode_hypotheses` — at the benchmark of Theorems 4.1–4.3, an exact
  solution with vanishing martingale, a candidate with its states and integrands and positive
  martingale energy, and a reliability constant valid for all candidates.
-/

open MeasureTheory ProbabilityTheory Filter

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori Dissertation.WellPosedness.System
  Dissertation.WellPosedness.Spec Dissertation.WellPosedness.Enlarged LevyStochCalc.Driver

universe u v w

/-- §8.1.1, the benchmark's exact martingale vanishes. -/
theorem sec8_affine_M_zero : PaperSpec.B.sec8_affine_M_zero.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ _ T _ N _ hτ G abar cbar Gbar β₁ β₂ σ₀ h₀ Θπ
    hβ₁ hβ₂ hs hf c k
  exact HVecTuple.M_ae_eq_zero_of_benchCoeffs hβ₁ hβ₂ hs hf c k

/-- §8.1.1, the M-mode. -/
theorem sec8_Mmode : PaperSpec.B.sec8_Mmode.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ _ T _ N _ hτ C Θπ Θ hs hf hM hX hY hZ
  have hX' : Θ.X = Θπ.cand.X := funext hX
  have hY' : Θ.Y = Θπ.cand.Y := funext hY
  have hZ' : Θ.Z = Θπ.cand.Z := funext hZ
  have e : ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θπ.cand.M c (Fin.last N) ω) ^ 2 ∂P
      = ∑ c, ∫ ω, Θ.M c (Fin.last N) ω ^ 2 ∂P :=
    Finset.sum_congr rfl fun c _ => integral_congr_ae (by
      filter_upwards [hM c (Fin.last N)] with ω hω
      change (Θ.M c (Fin.last N) ω - (Θπ.bwd c).M (Fin.last N) ω) ^ 2 = _
      rw [hω, Pi.zero_apply, sub_zero])
  exact ⟨(HVecCand.Dpi_eq_of_eq_XYZ hX' hY' hZ').trans e,
    (HVecCand.Epi_eq_of_eq_XYZ hs hf (ξ₀ := fun a => (Θπ.fwd a).X 0)
      (fun _ => EventuallyEq.rfl) Θ hX' hY' hZ').trans e⟩

/-- §8.1.1, no reliability constant below one. -/
theorem sec8_reliability_ge_one : PaperSpec.B.sec8_reliability_ge_one.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ hm T _ hd N _ hτ C Θπ K hs hf h
  exact HVecCand.one_le_of_forall_Dpi_le_Epi_levyL2GridDriversEnl hs hf
    (ξ₀ := fun a => (Θπ.fwd a).X 0) (fun _ => EventuallyEq.rfl) hd hm h

/-- The estimator depends on the initial datum only through its almost-everywhere class. -/
theorem epi_congr_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {N d n m : ℕ}
    [NeZero N] {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
    {C : Coeffs ν n m d} {T : ℝ} (Θ : HVecCand D n m) {ξ ξ' : Fin n → Ω → ℝ}
    (h : ∀ a, ξ a =ᵐ[μ] ξ' a) : Θ.Epi C T ξ = Θ.Epi C T ξ' := by
  have key : ∀ a, ∫ ω, (Θ.X a 0 ω - ξ a ω) ^ 2 ∂μ = ∫ ω, (Θ.X a 0 ω - ξ' a ω) ^ 2 ∂μ :=
    fun a => integral_congr_ae ((h a).mono fun ω hω => by simp only [hω])
  simp only [HVecCand.Epi, key]

/-- **The hypotheses of §8.1.1's M-mode statements hold at the benchmark of Theorems 4.1–4.3.**
On the instance of `sec4_hypotheses`, on some grid, an exact discrete solution following the
benchmark coefficients has vanishing martingale; a candidate with its states and integrands has
positive terminal martingale energy; and a constant bounds `Dπ` by itself times `Eπ` for every
candidate. -/
theorem sec8_Mmode_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1)
      (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1) (K : ℝ),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ Θπ.IsScheme ∧ Θπ.Follows C 1 ∧ (∀ c k, (Θπ.bwd c).M k =ᵐ[P] 0)
      ∧ (∀ a, Θ.X a = (Θπ.fwd a).X) ∧ (∀ c, Θ.Y c = (Θπ.bwd c).Y)
      ∧ (∀ c, Θ.Z c = (Θπ.bwd c).Z) ∧ 0 < ∑ c, ∫ ω, Θ.M c (Fin.last N) ω ^ 2 ∂P
      ∧ ∀ Θ' : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
          Θ'.Dpi Θπ.cand ≤ K * Θ'.Epi C 1 (fun a => (Θπ.fwd a).X 0) := by
  obtain ⟨τ₀, Crel, hrel⟩ := thm_rel.{0, 0, 0}
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, N₀, hC, -, hJ, h22, h23, hI, h25,
    hN⟩ := sec4_hypotheses
  obtain ⟨hpos, hall⟩ := hrel 𝒢₀ (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind₀ one_pos one_pos 1
    one_pos L α β₁ β₂ 1 C ξ₀ hJ h22 h23 hI h25
  obtain ⟨N, hN₀, hNpos, hNτ⟩ : ∃ N : ℕ, N₀ ≤ N ∧ (0 : ℝ) < N
      ∧ (1 : ℝ) / N < τ₀ L 1 ‖GX (1 : Matrix (Fin 1) (Fin 1) ℝ)‖
        (sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2)⁻¹ α β₁ β₂ (compare 1 1) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max (N₀ : ℝ) (1 / τ₀ L 1 ‖GX (1 : Matrix (Fin 1) (Fin 1) ℝ)‖
      (sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2)⁻¹ α β₁ β₂ (compare 1 1)))
    have h1 := (le_max_right _ _).trans_lt hN
    have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hpos).trans h1
    exact ⟨N, by exact_mod_cast ((le_max_left _ _).trans_lt hN).le, hNpos,
      (one_div_lt hpos hNpos).mp h1⟩
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  obtain ⟨h31, Θπ, hs, hf, hξ, -⟩ := hN N hτ hN₀
  have hM : ∀ c k, (Θπ.bwd c).M k =ᵐ[P] 0 := by
    subst hC
    exact sec8_affine_M_zero.{0, 0, 0} 𝒢₀ (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind₀ one_pos
      one_pos 1 one_pos N hτ 1 _ _ _ 1 1 _ _ Θπ zero_le_one zero_le_one hs hf
  set Θ := Θπ.cand.addAdmissibleM (fun _ => gridBrownianSqMart D (1 / N) N 0)
    (fun _ => memLp_gridBrownianSqMart hτ 0) (fun _ => stronglyMeasurable_gridBrownianSqMart 0)
    (fun _ => isAdmissible_gridBrownianSqMart h𝒢₀ hind₀ hτ 0) with hΘ
  have hX : ∀ a, Θ.X a = (Θπ.fwd a).X := fun _ => rfl
  have hY : ∀ c, Θ.Y c = (Θπ.bwd c).Y := fun _ => rfl
  have hZ : ∀ c, Θ.Z c = (Θπ.bwd c).Z := fun _ => rfl
  have hE := (sec8_Mmode.{0, 0, 0} 𝒢₀ (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind₀ one_pos one_pos
    1 one_pos N hτ C Θπ Θ hs hf hM hX hY hZ).1
  have hD := HVecCand.Dpi_addAdmissibleM_levyL2GridDriversEnl (Θπ := Θπ)
    (fun _ => gridBrownianSqMart D (1 / N) N 0) (fun _ => memLp_gridBrownianSqMart hτ 0)
    (fun _ => stronglyMeasurable_gridBrownianSqMart 0)
    (fun _ => isAdmissible_gridBrownianSqMart h𝒢₀ hind₀ hτ 0)
  have hpos' : 0 < ∑ c, ∫ ω, Θ.M c (Fin.last N) ω ^ 2 ∂P := by
    rw [← hE, hΘ, hD, Fin.sum_univ_one]
    exact integral_gridBrownianSqMart_last_sq_pos hτ 0
  have hrelΘ := hall N hτ h31 hNτ Θπ hs hf hξ
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, C, N, inferInstance, hτ, Θπ, Θ,
    Crel L 1 ‖GX (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ (sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2)⁻¹ α β₁
      β₂ (compare 1 1), hC, hs, hf, hM, hX, hY, hZ, hpos', fun Θ' => ?_⟩
  rw [epi_congr_ae Θ' (ξ := fun a => (Θπ.fwd a).X 0) (ξ' := fun a ω => ξ₀ ω a) hξ]
  exact hrelΘ Θ'

end Dissertation.Acceptance.B
