/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.RangeEffectivity

/-!
# The response of the linear benchmark to range perturbations

§9.1.2 of the a-posteriori paper. For the linear benchmark of §8.1.1 with a coupling
`G ∈ ℝ^{m×n}`, a deterministic state perturbation `δₖ ∈ ran Gᵀ` moves the drift, the driver and
the terminal value by

`ā δᵢ`,   `(β₂ + c̄) G δᵢ`,   `(1 + Ḡ) G δ_N`.

Since `G` is injective on `ran Gᵀ`, each change is nonzero at every node at which `δ` is nonzero,
when `ā ≠ 0`, `β₂ + c̄ ≠ 0` and `1 + Ḡ ≠ 0`. A random perturbation reaches the drift only through
its mean, so a perturbation along `ran Gᵀ` of mean zero leaves the drift unchanged. The class of
candidates holds such perturbations: at every step the increment `Iᵢ h` of a nonzero deterministic
integrand is a square-integrable variable of mean zero, measurable at the next node and not almost
surely zero.

## Main definitions

* `HVecCand.shiftX` — a candidate with its forward states shifted by a square-integrable adapted
  perturbation.

## Main statements

* `HGridDrivers.exists_increment` — a square-integrable variable of mean zero, measurable at the
  node after a step and not almost surely zero.
* `HVecCand.eval_bench_range_det` — the drift, the driver and the terminal value along a
  deterministic range perturbation.
* `HVecCand.bench_range_det_respond` — along a deterministic range perturbation, each of the three
  changes is nonzero where the perturbation is.
-/

open MeasureTheory ProbabilityTheory Filter APosteriori.OneStep
open scoped Matrix

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N n m : ℕ}

/-! ### A nonzero increment of mean zero -/

section Increment

variable [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Nontrivial H]

/-- **A nonzero increment of mean zero.** At every step `i` of the drivers there is a
square-integrable `ℱᵢ₊₁`-measurable variable of mean zero that is not almost surely zero: the
increment `Iᵢ h` of a nonzero deterministic integrand `h`, with `E|Iᵢ h|² = τ |h|²`. -/
theorem HGridDrivers.exists_increment (D : HGridDrivers μ N H) (i : Fin N) :
    ∃ ξ : Ω → ℝ, StronglyMeasurable[D.ℱ i.succ] ξ ∧ MemLp ξ 2 μ ∧ ∫ ω, ξ ω ∂μ = 0
      ∧ ¬ ξ =ᵐ[μ] 0 := by
  obtain ⟨h, hh⟩ := exists_ne (0 : H)
  set U := toLpMeas (D.ℱ i.castSucc) (memLp_const h (μ := μ) (p := 2))
    (stronglyMeasurable_const (b := h)) with hU
  refine ⟨(D.step i).incrFun U, (D.step i).stronglyMeasurable_incrFun U,
    (D.step i).memLp_incrFun U, ?_, fun h0 => ?_⟩
  · rw [← integral_congr_ae ((D.step i).coeFn_I_ae_eq_incrFun U), ← setIntegral_univ]
    exact (D.step i).setIntegral_I_eq_zero U (D.le_ambient _) MeasurableSet.univ
      (measure_ne_top _ _)
  · have hI : (D.step i).I U = 0 :=
      (Lp.eq_zero_iff_ae_eq_zero).mpr (((D.step i).coeFn_I_ae_eq_incrFun U).trans h0)
    have hn := (D.step i).norm_sq U
    have hU2 : ‖U‖ ^ 2 = ‖h‖ ^ 2 := by
      rw [hU, norm_toLpMeas_sq]
      simp
    rw [hI, norm_zero, hU2] at hn
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have : 0 < D.τ * ‖h‖ ^ 2 := mul_pos D.τ_pos (by positivity)
    rw [← hn] at this
    simp at this

end Increment

namespace HVecCand
open MVFBSDEJ APosteriori

/-! ### Shifts of the states by an adapted perturbation -/

section Shift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : HGridDrivers μ N H}

/-- The candidate `Θ` with every forward state shifted by the square-integrable adapted `δ`, the
backward states, the integrands and the martingales unchanged. -/
noncomputable def shiftX (Θ : HVecCand D n m) (δ : Fin n → Fin (N + 1) → Ω → ℝ)
    (hδ : ∀ a k, MemLp (δ a k) 2 μ) (hδm : ∀ a k, StronglyMeasurable[D.ℱ k] (δ a k)) :
    HVecCand D n m where
  X a k ω := Θ.X a k ω + δ a k ω
  Y := Θ.Y
  Z := Θ.Z
  M := Θ.M
  memLp_X a k := (Θ.memLp_X a k).add (hδ a k)
  adapted_X a k := (Θ.adapted_X a k).add (hδm a k)
  memLp_Y := Θ.memLp_Y
  adapted_Y := Θ.adapted_Y
  memLp_Z := Θ.memLp_Z
  adapted_Z := Θ.adapted_Z
  memLp_M := Θ.memLp_M
  adapted_M := Θ.adapted_M
  M_zero := Θ.M_zero
  M_mart := Θ.M_mart
  M_orth := Θ.M_orth

end Shift

/-! ### Deterministic range perturbations -/

section Deterministic

open APosteriori

variable [IsProbabilityMeasure μ] {E : Type*} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ T : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

/-- **The coefficients along a deterministic range perturbation.** Let the bare candidate `Θ`
have the backward states of the vector tuple `Θπ` almost surely, and states with `X̂ₖ − Xₖ = δₖ`
almost surely at every node, for deterministic `δₖ ∈ ran Gᵀ`. Then, almost surely, the drift, the
driver and the terminal value of the linear benchmark, read along `Θ` with its own laws, are those
read along `Θπ` plus `ā δᵢ`, `(β₂ + c̄) G δᵢ` and `(1 + Ḡ) G δ_N`, coordinatewise. -/
theorem eval_bench_range_det (Θπ : HVecTuple D n m) (Θ : HVecCand D n m)
    {δ : Fin (N + 1) → Fin n → ℝ} (hδ : ∀ k, ∃ y : Fin m → ℝ, δ k = Gᵀ *ᵥ y)
    (hX : ∀ k, ∀ᵐ ω ∂μ, (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = δ k)
    (hY : ∀ c k, Θ.Y c k =ᵐ[μ] (Θπ.bwd c).Y k) :
    (∀ i a, Θ.toTuple.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a
        =ᵐ[μ] fun ω => Θπ.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω
          + abar * δ i.castSucc a)
      ∧ (∀ i c, Θ.toTuple.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c
        =ᵐ[μ] fun ω => Θπ.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c ω
          + (β₂ + cbar) * (G *ᵥ δ i.castSucc) c)
      ∧ ∀ c, Θ.toTuple.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c
        =ᵐ[μ] fun ω => Θπ.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c ω
          + (1 + Gbar) * (G *ᵥ δ (Fin.last N)) c := by
  have hran : ∀ k, ∀ᵐ ω ∂μ, ∃ y : Fin m → ℝ,
      (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = Gᵀ *ᵥ y := fun k => by
    obtain ⟨y, hy⟩ := hδ k
    filter_upwards [hX k] with ω hω
    exact ⟨y, hω.trans hy⟩
  have hint : ∀ k a, ∫ ω, (Θ.X a k ω - (Θπ.fwd a).X k ω) ∂μ = δ k a := fun k a => by
    rw [integral_congr_ae (g := fun _ => δ k a)]
    · simp
    · filter_upwards [hX k] with ω hω
      exact congrFun hω a
  obtain ⟨hb, hf, hg⟩ := eval_bench_range (abar := abar) (cbar := cbar) (Gbar := Gbar)
    (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) (T := T) Θπ Θ hran hY
  refine ⟨fun i a => ?_, fun i c => ?_, fun c => ?_⟩
  · filter_upwards [hb i a] with ω hω
    rw [hω, hint]
  · filter_upwards [hf i c, hX i.castSucc] with ω hω hδω
    rw [hω, hδω]
    simp only [hint]
    ring
  · filter_upwards [hg c, hX (Fin.last N)] with ω hω hδω
    rw [hω, hδω]
    simp only [hint]
    ring

/-- **Each coefficient responds to a nonzero deterministic range perturbation.** In the setting
of `eval_bench_range_det`, with `ā ≠ 0`, `β₂ + c̄ ≠ 0` and `1 + Ḡ ≠ 0`: at every node `i < N`
with `δᵢ ≠ 0` the drift and the driver read along `Θ` are not almost surely those read along `Θπ`
on every coordinate, and neither is the terminal value when `δ_N ≠ 0`. -/
theorem bench_range_det_respond (Θπ : HVecTuple D n m) (Θ : HVecCand D n m)
    {δ : Fin (N + 1) → Fin n → ℝ} (hδ : ∀ k, ∃ y : Fin m → ℝ, δ k = Gᵀ *ᵥ y)
    (hX : ∀ k, ∀ᵐ ω ∂μ, (fun a => Θ.X a k ω - (Θπ.fwd a).X k ω) = δ k)
    (hY : ∀ c k, Θ.Y c k =ᵐ[μ] (Θπ.bwd c).Y k) (habar : abar ≠ 0) (hf : β₂ + cbar ≠ 0)
    (hg : 1 + Gbar ≠ 0) :
    (∀ i : Fin N, δ i.castSucc ≠ 0 →
        (¬ ∀ a, Θ.toTuple.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a
            =ᵐ[μ] Θπ.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a)
          ∧ ¬ ∀ c, Θ.toTuple.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c
            =ᵐ[μ] Θπ.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c)
      ∧ (δ (Fin.last N) ≠ 0 →
        ¬ ∀ c, Θ.toTuple.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c
          =ᵐ[μ] Θπ.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c) := by
  obtain ⟨hb, hf', hg'⟩ := eval_bench_range_det (abar := abar) (cbar := cbar) (Gbar := Gbar)
    (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) (T := T) Θπ Θ hδ hX hY
  have key : ∀ {u v : Ω → ℝ} {r : ℝ}, (u =ᵐ[μ] fun ω => v ω + r) → u =ᵐ[μ] v → r = 0 :=
    fun h₁ h₂ => by
      obtain ⟨ω, h⟩ := (h₁.symm.trans h₂).exists
      simpa using h
  have hinj : ∀ k, G *ᵥ δ k = 0 → δ k = 0 := fun k h => by
    obtain ⟨y, hy⟩ := hδ k
    rw [hy] at h ⊢
    exact transpose_mulVec_eq_zero h
  refine ⟨fun i hi => ⟨fun h => hi ?_, fun h => hi (hinj _ ?_)⟩, fun hN h => hN (hinj _ ?_)⟩
  · funext a
    exact (mul_eq_zero.mp (key (hb i a) (h a))).resolve_left habar
  · funext c
    exact (mul_eq_zero.mp (key (hf' i c) (h c))).resolve_left hf
  · funext c
    exact (mul_eq_zero.mp (key (hg' c) (h c))).resolve_left hg

end Deterministic

end HVecCand

end APosteriori.CoupledFBSDEJ
