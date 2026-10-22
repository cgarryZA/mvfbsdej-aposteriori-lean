/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.IntegrandEffectivity
import APosteriori.MModeEffectivity

/-!
# The four residual terms of the estimator for single-channel perturbations

The estimator `Eπ` of Definition 3.7 is the sum of four terms: the initial residual energy
`E|X₀ − ξ₀|²`, the terminal residual energy `E|Y_N − g(X_N, Law X_N)|²`, and the maxima over the
steps of the cumulative forward and backward residual energies `E|Cˣᵢ|²` and `E|Cʸᵢ|²`.

For a candidate with the states and the martingale of an exact solution of the linear benchmark
of §6.1.1 with `G = 1` and any integrands (Remark 6.1), the pathwise residuals are
`Cˣᵢ = β₁ ∑_{j ≤ i} Iⱼ δZⱼ` and `Cʸᵢ = −∑_{j ≤ i} Iⱼ δZⱼ`, with `rˣ₀ = rʸ_T = 0`, so the four
terms are `0`, `0`, `β₁² A` and `A`, `A = ∑ᵢ τ E‖δZᵢ‖²`: the two cumulative residuals share the
estimator in the ratio `β₁² : 1`.

For a candidate with the states and the integrands of an exact solution, the first three terms
vanish and the fourth is the terminal martingale error energy `E|δM_N|²`.

## Main statements

* `HVecTuple.sup'_sum_norm_CX_sq_bench_one` — the forward cumulative residual term of the record of
  an integrand-only perturbation is `β₁² A`.
* `HVecCand.sum_norm_CX_follower_sq` — the forward cumulative residual energy of the record of the
  follower is that of the candidate.
* `HVecCand.Epi_terms_bench_one` — the four terms for an integrand-only perturbation of the
  benchmark.
* `HVecCand.Epi_terms_of_eq_XYZ` — the four terms for a candidate with the states and integrands of
  an exact solution.
-/

open MeasureTheory Filter APosteriori.OneStep MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}

omit [IsProbabilityMeasure μ] in
/-- A random variable almost surely equal to another has zero squared `L²` distance to it. -/
theorem integral_sub_sq_eq_zero {f g : Ω → ℝ} (h : f =ᵐ[μ] g) : ∫ ω, (f ω - g ω) ^ 2 ∂μ = 0 := by
  rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
  filter_upwards [h] with ω hω
  rw [hω, sub_self]
  ring

/-! ### An integrand-only perturbation of the benchmark -/

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {abar cbar Gbar β₁ β₂ T : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {Θ Θπ : HVecTuple D n n}

/-- **The forward cumulative residual term of an integrand-only perturbation**: for `Θπ` solving
the scheme of the linear benchmark with `G = 1` and `Θ`, following the benchmark, with the states
of `Θπ`, `maxᵢ ∑ₐ E|Cˣ_{a,i}|² = β₁² ∑ᵢ τ ∑_c E‖δZ_{c,i}‖²`. -/
theorem sup'_sum_norm_CX_sq_bench_one [NeZero N] (hπ : Θπ.IsScheme)
    (hfπ : Θπ.Follows (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    (hf : Θ.Follows (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    (hX : ∀ a k, (Θ.fwd a).X k =ᵐ[μ] (Θπ.fwd a).X k)
    (hY : ∀ c k, (Θ.bwd c).Y k =ᵐ[μ] (Θπ.bwd c).Y k) :
    Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ‖(Θ.fwdTuple a).CX i‖ ^ 2)
      = β₁ ^ 2 * ∑ i, D.τ * Θ.eZU Θπ i := by
  have hF : ∀ j, 0 ≤ D.τ * Θ.eZU Θπ j := fun j => mul_nonneg D.τ_nonneg (Θ.eZU_nonneg Θπ j)
  have hS : ∀ k : Fin (N + 1), ∑ c, cum (fun j => D.τ * (Θ.bwdTuple c).eδZ (Θπ.bwdTuple c) j) k
      = cum (fun j => D.τ * Θ.eZU Θπ j) k := fun k => by
    simp only [cum, eZU, Finset.mul_sum]
    exact Finset.sum_comm
  have hCX : ∀ i, ∑ a, ‖(Θ.fwdTuple a).CX i‖ ^ 2
      = β₁ ^ 2 * cum (fun j => D.τ * Θ.eZU Θπ j) i.succ := fun i => by
    simp only [CX_fwdTuple_eq hf hfπ hπ hX hY, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_cum_dzIncr_sq, ← Finset.mul_sum, hS]
  simp only [hCX]
  exact sup'_mul_cum_succ hF (sq_nonneg β₁)

end HVecTuple

namespace HVecCand
open MVFBSDEJ APosteriori

section Follower

variable {C : Coeffs ν n m d} {T L : ℝ} {ℱ : Filtration ℝ mΩ} (Θ : HVecCand D n m)
  (hT : 0 ≤ T) (hJ : JointBorel T C) (hD : D.LeFiltration ℱ T)
  (hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C)
  (hLT : TerminalLipschitz ℱ μ T L C.g)

/-- The cumulative forward residual energy of the record of the follower of a candidate is the
cumulative forward residual energy `∑ₐ E|Cˣ_{a,i}|²` of Definition 3.7 for the candidate. -/
theorem sum_norm_CX_follower_sq (i : Fin N) :
    ∑ a, ‖((Θ.follower hT hJ hD hL hLT).fwdTuple a).CX i‖ ^ 2
      = ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂μ := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [HGridTuple.norm_CX_sq_eq]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have hs : ∀ j, (D.step j).incrFun (((Θ.follower hT hJ hD hL hLT).fwdTuple a).sv j)
      = D.incr j (Θ.toTuple.evalS C T j a) := fun j =>
    (D.incr_eq j _ _).symm
  simp only [hs]
  rfl

end Follower

variable {abar cbar Gbar β₁ β₂ T : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {ℱ : Filtration ℝ mΩ}

/-- **The four residual terms of an integrand-only perturbation** (Remark 6.1). Under the
hypotheses of `HVecCand.Dpi_Epi_bench_one`, the initial and terminal residual energies of the
candidate vanish, and the maxima of the cumulative forward and backward residual energies are
`β₁² A` and `A`, `A = ∑ᵢ τ ∑_c E‖δZ_{c,i}‖²`. -/
theorem Epi_terms_bench_one [NeZero N] (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)
    {Θπ : HVecTuple D n n} (hπ : Θπ.IsScheme)
    (hfπ : Θπ.Follows (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[μ] ξ₀ a) (Θ : HVecCand D n n)
    (hX : ∀ a k, Θ.X a k =ᵐ[μ] (Θπ.fwd a).X k) (hY : ∀ c k, Θ.Y c k =ᵐ[μ] (Θπ.bwd c).Y k)
    (hM : ∀ c k, Θ.M c k =ᵐ[μ] (Θπ.bwd c).M k) :
    ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ = 0
      ∧ ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG
          (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) c ω) ^ 2 ∂μ
        = 0
      ∧ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ∫ ω, Θ.resX
          (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω ^ 2
            ∂μ)
        = β₁ ^ 2 * ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂μ
      ∧ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ∫ ω, Θ.resY
          (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T i c ω ^ 2
            ∂μ)
        = ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂μ := by
  set C := benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀ with hC
  have e0 : ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ = 0 :=
    Finset.sum_eq_zero fun a _ => integral_sub_sq_eq_zero ((hX a 0).trans (hξ a))
  have eT : ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG C c ω) ^ 2 ∂μ = 0 :=
    Finset.sum_eq_zero fun c _ => integral_sub_sq_eq_zero (by
      filter_upwards [hY c (Fin.last N), (hπ.bwd c).terminal,
        HVecTuple.evalG_ae (Θ := Θ.toTuple) (Θ' := Θπ) C hX c] with ω h1 h2 h3
      rw [h1, h2, h3, hfπ.g c])
  have hJ := APosteriori.Spec.jointBorel_bench (ν := ν) (G := (1 : Matrix (Fin n) (Fin n) ℝ))
    (abar := abar) (cbar := cbar) (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) T
  have hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i)
      (max (benchLip (d := d) ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar β₁ β₂)
        (benchLipT (1 : Matrix (Fin n) (Fin n) ℝ) Gbar)) C :=
    fun i _ => diagonalLipschitzHAt_bench (le_max_left _ _) _
  have hLT : TerminalLipschitz ℱ μ T
      (max (benchLip (d := d) ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar β₁ β₂)
        (benchLipT (1 : Matrix (Fin n) (Fin n) ℝ) Gbar)) C.g :=
    terminalLipschitz_bench (le_max_right _ _)
  have eX : Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂μ)
      = β₁ ^ 2 * ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂μ := by
    have h := HVecTuple.sup'_sum_norm_CX_sq_bench_one hπ hfπ
      (Θ.follows_follower hT hJ hD hL hLT) hX hY
    simp only [Θ.sum_norm_CX_follower_sq hT hJ hD hL hLT] at h
    exact h
  have hE := (Dpi_Epi_bench_one hT hD hπ hfπ hξ Θ hX hY hM).2
  have hsplit : Θ.Epi C T ξ₀ = ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ
      + ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG C c ω) ^ 2 ∂μ
      + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂μ)
      + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ∫ ω, Θ.resY C T i c ω ^ 2 ∂μ) :=
    rfl
  rw [hsplit, e0, eT, eX] at hE
  exact ⟨e0, eT, eX, by linarith⟩

/-! ### A candidate with the states and integrands of an exact solution -/

variable {C : Coeffs ν n m d} {Θπ : HVecTuple D n m}

/-- **The four residual terms of a martingale-only perturbation** (§6.1.1): for an exact solution
`Θπ` following `C` with initial value `ξ₀` and a candidate `Θ` with its states and integrands, the
initial and terminal residual energies and the maximum of the cumulative forward residual
energies vanish, and the maximum of the cumulative backward residual energies is
`∑_c E|M_{c,N} − Mπ_{c,N}|²`. -/
theorem Epi_terms_of_eq_XYZ [NeZero N] (hs : Θπ.IsScheme) (hf : Θπ.Follows C T)
    {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[μ] ξ₀ a) (Θ : HVecCand D n m)
    (hX : Θ.X = Θπ.cand.X) (hY : Θ.Y = Θπ.cand.Y) (hZ : Θ.Z = Θπ.cand.Z) :
    ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ = 0
      ∧ ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG C c ω) ^ 2 ∂μ = 0
      ∧ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂μ) = 0
      ∧ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ∫ ω, Θ.resY C T i c ω ^ 2 ∂μ)
        = ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θπ.cand.M c (Fin.last N) ω) ^ 2 ∂μ := by
  have e0 : ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ = 0 :=
    Finset.sum_eq_zero fun a _ => integral_sub_sq_eq_zero (by rw [hX]; exact hξ a)
  have eT : ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG C c ω) ^ 2 ∂μ = 0 :=
    Finset.sum_eq_zero fun c _ => integral_sub_sq_eq_zero (by
      rw [hY, evalG_congr hX]
      exact HVecTuple.Y_last_cand_ae_eq_evalG hs hf c)
  have eX : Finset.univ.sup' Finset.univ_nonempty
      (fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂μ) = 0 := by
    have h : (fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂μ) = fun _ => (0 : ℝ) := by
      funext i
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [resX_congr hX hY hZ, integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
      filter_upwards [HVecTuple.resX_cand_ae_eq_zero hs hf i a] with ω hω
      rw [hω, Pi.zero_apply]
      ring
    rw [h, Finset.sup'_const]
  have hE := Epi_eq_of_eq_XYZ hs hf hξ Θ hX hY hZ
  have hsplit : Θ.Epi C T ξ₀ = ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ
      + ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG C c ω) ^ 2 ∂μ
      + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂μ)
      + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ∫ ω, Θ.resY C T i c ω ^ 2 ∂μ) :=
    rfl
  rw [hsplit, e0, eT, eX] at hE
  exact ⟨e0, eT, eX, by linarith⟩

end HVecCand

end APosteriori.CoupledFBSDEJ
