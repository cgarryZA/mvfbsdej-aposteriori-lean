/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec4Printed
import APosteriori.MModeEffectivity

/-!
# A square-integrable adapted candidate with zero error and positive estimator

Let `Θπ` be an exact discrete solution of the Euler scheme of coefficients `C` on a grid of
`N ≥ 2` steps, and let `M̂ = Mπ + 1_{i = 1}` be its martingale moved by one at the first interior
node only. The tuple with the states and integrands of `Θπ` and the martingale `M̂` is square
integrable and adapted. Its true discrete error (1.2) against `Θπ` vanishes, since (1.2) reads the
martingale at the last node only, while its cumulative backward residual at the first step is
`Cʸ₀ = −1` almost everywhere, so its estimator (1.3) is at least `m`. The process `M̂` is not
admissible: `E[M̂₁ − M̂₀ | ℱ₀] = 1`.

## Main statements

* `APosteriori.PaperSpec.resYWith_eq` — `Cʸᵢ(Θ, M̂) = Cʸᵢ(Θ) + M_{i+1} − M̂_{i+1}`.
* `APosteriori.PaperSpec.exists_dpiWith_eq_zero_le_epiWith` — the tuple above.
-/

open MeasureTheory ProbabilityTheory Filter MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.CoupledFBSDEJ

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n m : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {C : Coeffs ν n m d} {T : ℝ}

/-- The cumulative backward residual with the process `M̂` is the one of the candidate corrected by
the difference of the martingales: `Cʸᵢ(Θ, M̂) = Cʸᵢ(Θ) + M_{i+1} − M̂_{i+1}`. -/
theorem resYWith_eq (Θ : HVecCand D n m) (Mh : Fin m → Fin (N + 1) → Ω → ℝ) (i : Fin N)
    (c : Fin m) (ω : Ω) :
    resYWith Θ Mh C T i c ω = Θ.resY C T i c ω + (Θ.M c i.succ ω - Mh c i.succ ω) := by
  unfold resYWith HVecCand.resY
  ring

/-- For an exact discrete solution `Θπ` on a grid of `N ≥ 2` steps, the process
`M̂ = Mπ + 1_{i = 1}` is square integrable and adapted, the true discrete error of the tuple with
the states and integrands of `Θπ` and the martingale `M̂` against `Θπ` vanishes, and its estimator
is at least `m`, for every initial datum. -/
theorem exists_dpiWith_eq_zero_le_epiWith [NeZero N] (hN : N ≠ 1) {Θπ : HVecTuple D n m}
    (hs : Θπ.IsScheme) (hf : Θπ.Follows C T) (ξ₀ : Fin n → Ω → ℝ) :
    ∃ Mh : Fin m → Fin (N + 1) → Ω → ℝ, (∀ k i, MemLp (Mh k i) 2 μ)
      ∧ (∀ k i, StronglyMeasurable[D.ℱ i] (Mh k i))
      ∧ dpiWith Θπ.cand Mh Θπ.cand = 0 ∧ (m : ℝ) ≤ epiWith Θπ.cand Mh C T ξ₀ := by
  refine ⟨fun k i ω => Θπ.cand.M k i ω + if (i : ℕ) = 1 then 1 else 0,
    fun k i => (Θπ.cand.memLp_M k i).add (memLp_const _),
    fun k i => (Θπ.cand.adapted_M k i).add stronglyMeasurable_const, ?_, ?_⟩
  · have hl : ((Fin.last N : Fin (N + 1)) : ℕ) ≠ 1 := by simpa using hN
    simp [dpiWith, hl, hN]
  set i₀ : Fin N := ⟨0, NeZero.pos N⟩
  have hsq : ∀ f : Ω → ℝ, 0 ≤ ∫ ω, f ω ^ 2 ∂μ := fun f => integral_nonneg fun ω => sq_nonneg _
  have hres : ∀ c, ∫ ω, resYWith Θπ.cand
      (fun k i ω => Θπ.cand.M k i ω + if (i : ℕ) = 1 then 1 else 0) C T i₀ c ω ^ 2 ∂μ = 1 := by
    intro c
    have h : (fun ω => resYWith Θπ.cand
        (fun k i ω => Θπ.cand.M k i ω + if (i : ℕ) = 1 then 1 else 0) C T i₀ c ω ^ 2)
        =ᵐ[μ] fun _ => (1 : ℝ) := by
      filter_upwards [HVecTuple.resY_cand_ae_eq_zero hs hf i₀ c] with ω hω
      rw [resYWith_eq, hω]
      simp [i₀, NeZero.ne N]
    rw [integral_congr_ae h]
    simp
  have h1 : 0 ≤ ∑ a, ∫ ω, (Θπ.cand.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ :=
    Finset.sum_nonneg fun a _ => hsq _
  have h2 : 0 ≤ ∑ c, ∫ ω, (Θπ.cand.Y c (Fin.last N) ω - Θπ.cand.toTuple.evalG C c ω) ^ 2 ∂μ :=
    Finset.sum_nonneg fun c _ => hsq _
  have h3 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => ∑ a, ∫ ω, Θπ.cand.resX C T i a ω ^ 2 ∂μ) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ i₀) (Finset.sum_nonneg fun a _ => hsq _)
  have h4 : (m : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ∫ ω, resYWith Θπ.cand
      (fun k i ω => Θπ.cand.M k i ω + if (i : ℕ) = 1 then 1 else 0) C T i c ω ^ 2 ∂μ) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ i₀) (by simp [hres])
  unfold epiWith
  linarith

end APosteriori.PaperSpec
