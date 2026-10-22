/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.HVecLinearBase

/-!
# The difference of two candidates and the linearity of the linear scheme

The discrete solution space `𝒮_π` is a vector space: the difference `Θ − Θ'` of two bare
candidates, taken coordinate by coordinate in the states, the integrands and the orthogonal
martingales, is a bare candidate, the martingale property and the orthogonality to the step
increments being linear conditions.

The scheme of the linear monotone generator `C_lin = (−β₁ Gᵀ y, −β₁ Gᵀ z, −β₁ Gᵀ u, β₂ G x, G x)`
is linear: its coefficients read along the node states are linear in the state, and the step
increment `Iᵢ` is linear. So if `Θ` solves the scheme of `C_lin` with the source `s` and `Θ'` with
the source `s'`, the difference of their bare candidates solves it with the source `s − s'`, with
initial value `X₀ − X'₀`. For a source `s`, the data `E|ζ|² + P` of `s − s` vanish.

## Main definitions

* `HVecCand.sub` — the difference of two bare candidates.

## Main statements

* `HVecTuple.solves_sub_linearGenerator` — the difference of two solutions of the scheme of the
  linear generator solves it with the difference of the sources.
* `HVecPert.data_sub_self` — the data of `s − s` vanish.
-/

open MeasureTheory ProbabilityTheory Filter APosteriori.OneStep APosteriori
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### The difference of two bare candidates -/

namespace HVecCand
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N n m : ℕ}
  {D : HGridDrivers μ N H}

/-- **The difference of two bare candidates**: the states, the integrands and the orthogonal
martingales of `Θ` minus those of `Θ'`. -/
noncomputable def sub (Θ Θ' : HVecCand D n m) : HVecCand D n m where
  X a i := Θ.X a i - Θ'.X a i
  Y c i := Θ.Y c i - Θ'.Y c i
  Z c i := Θ.Z c i - Θ'.Z c i
  M c i := Θ.M c i - Θ'.M c i
  memLp_X a i := (Θ.memLp_X a i).sub (Θ'.memLp_X a i)
  adapted_X a i := (Θ.adapted_X a i).sub (Θ'.adapted_X a i)
  memLp_Y c i := (Θ.memLp_Y c i).sub (Θ'.memLp_Y c i)
  adapted_Y c i := (Θ.adapted_Y c i).sub (Θ'.adapted_Y c i)
  memLp_Z c i := (Θ.memLp_Z c i).sub (Θ'.memLp_Z c i)
  adapted_Z c i := (Θ.adapted_Z c i).sub (Θ'.adapted_Z c i)
  memLp_M c i := (Θ.memLp_M c i).sub (Θ'.memLp_M c i)
  adapted_M c i := (Θ.adapted_M c i).sub (Θ'.adapted_M c i)
  M_zero c := by
    filter_upwards [Θ.M_zero c, Θ'.M_zero c] with ω h h'
    simp [h, h']
  M_mart c i := by
    have e : (fun ω => (Θ.M c i.succ - Θ'.M c i.succ) ω
        - (Θ.M c i.castSucc - Θ'.M c i.castSucc) ω)
        = (fun ω => Θ.M c i.succ ω - Θ.M c i.castSucc ω)
          - fun ω => Θ'.M c i.succ ω - Θ'.M c i.castSucc ω := by
      funext ω
      simp only [Pi.sub_apply]
      ring
    rw [e]
    have hi : Integrable (fun ω => Θ.M c i.succ ω - Θ.M c i.castSucc ω) μ :=
      ((Θ.memLp_M c i.succ).sub (Θ.memLp_M c i.castSucc)).integrable one_le_two
    have hi' : Integrable (fun ω => Θ'.M c i.succ ω - Θ'.M c i.castSucc ω) μ :=
      ((Θ'.memLp_M c i.succ).sub (Θ'.memLp_M c i.castSucc)).integrable one_le_two
    filter_upwards [condExp_sub hi hi' (D.ℱ i.castSucc), Θ.M_mart c i, Θ'.M_mart c i]
      with ω h h1 h2
    rw [h, Pi.sub_apply, h1, h2]
    simp
  M_orth c i U := by
    rw [MemLp.toLp_sub (Θ.memLp_M c i.succ) (Θ'.memLp_M c i.succ),
      MemLp.toLp_sub (Θ.memLp_M c i.castSucc) (Θ'.memLp_M c i.castSucc)]
    have e : (Θ.memLp_M c i.succ).toLp (Θ.M c i.succ) - (Θ'.memLp_M c i.succ).toLp (Θ'.M c i.succ)
        - ((Θ.memLp_M c i.castSucc).toLp (Θ.M c i.castSucc)
          - (Θ'.memLp_M c i.castSucc).toLp (Θ'.M c i.castSucc))
        = ((Θ.memLp_M c i.succ).toLp (Θ.M c i.succ)
            - (Θ.memLp_M c i.castSucc).toLp (Θ.M c i.castSucc))
          - ((Θ'.memLp_M c i.succ).toLp (Θ'.M c i.succ)
            - (Θ'.memLp_M c i.castSucc).toLp (Θ'.M c i.castSucc)) := by abel
    rw [e, inner_sub_right, Θ.M_orth c i U, Θ'.M_orth c i U, sub_zero]

variable (Θ Θ' : HVecCand D n m)

end HVecCand

/-! ### The linearity of the scheme of the linear generator -/

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ T : ℝ}

/-- **The scheme of the linear generator is linear**: if `Θ` solves the scheme of
`C_lin = (−β₁ Gᵀ y, −β₁ Gᵀ z, −β₁ Gᵀ u, β₂ G x, G x)` with the source `s` and `Θ'` with the source
`s'`, the difference of their bare candidates solves it with the source `s − s'`. -/
theorem solves_sub_linearGenerator {Θ Θ' : HVecTuple D n m} {s s' : HVecPert D n m}
    (h : Θ.Solves (linearGenerator G β₁ β₂) T s) (h' : Θ'.Solves (linearGenerator G β₁ β₂) T s') :
    (Θ.cand.sub Θ'.cand).toTuple.Solves (linearGenerator G β₁ β₂) T (s - s') := by
  set Δ := (Θ.cand.sub Θ'.cand).toTuple with hΔ
  have eB : ∀ i a ω, Δ.evalB (linearGenerator G β₁ β₂) T i a ω
      = Θ.evalB (linearGenerator G β₁ β₂) T i a ω - Θ'.evalB (linearGenerator G β₁ β₂) T i a ω :=
    fun i a ω => by
      rw [evalB_linearGenerator, evalB_linearGenerator, evalB_linearGenerator]
      change -β₁ * ∑ c, G c a * ((Θ.bwd c).Y i.castSucc ω - (Θ'.bwd c).Y i.castSucc ω) = _
      simp only [mul_sub, Finset.sum_sub_distrib]
  have eS : ∀ i a ω, Δ.evalS (linearGenerator G β₁ β₂) T i a ω
      = Θ.evalS (linearGenerator G β₁ β₂) T i a ω - Θ'.evalS (linearGenerator G β₁ β₂) T i a ω :=
    fun i a ω => by
      rw [evalS_linearGenerator, evalS_linearGenerator, evalS_linearGenerator]
      change -β₁ • ∑ c, G c a • ((Θ.bwd c).Z i ω - (Θ'.bwd c).Z i ω) = _
      simp only [smul_sub, Finset.sum_sub_distrib]
  have eF : ∀ i c ω, Δ.evalF (linearGenerator G β₁ β₂) T i c ω
      = Θ.evalF (linearGenerator G β₁ β₂) T i c ω - Θ'.evalF (linearGenerator G β₁ β₂) T i c ω :=
    fun i c ω => by
      rw [evalF_linearGenerator, evalF_linearGenerator, evalF_linearGenerator]
      change β₂ * ∑ a, G c a * ((Θ.fwd a).X i.castSucc ω - (Θ'.fwd a).X i.castSucc ω) = _
      simp only [mul_sub, Finset.sum_sub_distrib]
  have eG : ∀ c ω, Δ.evalG (linearGenerator G β₁ β₂ : Coeffs ν n m d) c ω
      = Θ.evalG (linearGenerator G β₁ β₂ : Coeffs ν n m d) c ω
        - Θ'.evalG (linearGenerator G β₁ β₂ : Coeffs ν n m d) c ω := fun c ω => by
    rw [evalG_linearGenerator, evalG_linearGenerator, evalG_linearGenerator]
    change ∑ a, G c a * ((Θ.fwd a).X (Fin.last N) ω - (Θ'.fwd a).X (Fin.last N) ω) = _
    simp only [mul_sub, Finset.sum_sub_distrib]
  refine ⟨fun i a => ?_, fun i c => ?_, fun c => ?_⟩
  · obtain ⟨S, hS, hX⟩ := h.forward i a
    obtain ⟨S', hS', hX'⟩ := h'.forward i a
    have hγ : ((s - s').fwd a).γv i = (s.fwd a).γv i - (s'.fwd a).γv i := HFwdPert.sub_γv _ _ i
    have hsum : (S - S') + ((s - s').fwd a).γv i
        = (S + (s.fwd a).γv i) - (S' + (s'.fwd a).γv i) := by rw [hγ]; abel
    refine ⟨S - S', ?_, ?_⟩
    · rw [Submodule.coe_sub]
      filter_upwards [Lp.coeFn_sub S.1 S'.1, hS, hS'] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, eS]
    · rw [hsum]
      filter_upwards [hX, hX', (D.step i).incrFun_sub (S + (s.fwd a).γv i)
        (S' + (s'.fwd a).γv i)] with ω h1 h2 h3
      change (Θ.fwd a).X i.succ ω - (Θ'.fwd a).X i.succ ω = _
      rw [h1, h2, h3, Pi.sub_apply, eB]
      change _ = (Θ.fwd a).X i.castSucc ω - (Θ'.fwd a).X i.castSucc ω
        + D.τ * (Θ.evalB (linearGenerator G β₁ β₂) T i a ω
          - Θ'.evalB (linearGenerator G β₁ β₂) T i a ω
          + ((s.fwd a).χ i ω - (s'.fwd a).χ i ω)) + _
      ring
  · have hZ : (Δ.bwd c).Zv i = (Θ.bwd c).Zv i - (Θ'.bwd c).Zv i := toLpMeas_sub _ _ _ _ _
    filter_upwards [h.backward i c, h'.backward i c,
      (D.step i).incrFun_sub ((Θ.bwd c).Zv i) ((Θ'.bwd c).Zv i)] with ω h1 h2 h3
    change (Θ.bwd c).Y i.succ ω - (Θ'.bwd c).Y i.succ ω = _
    rw [h1, h2, hZ, h3, Pi.sub_apply, eF]
    change _ = (Θ.bwd c).Y i.castSucc ω - (Θ'.bwd c).Y i.castSucc ω
      - D.τ * (Θ.evalF (linearGenerator G β₁ β₂) T i c ω
        - Θ'.evalF (linearGenerator G β₁ β₂) T i c ω
        - ((s.bwd c).φ i ω - (s'.bwd c).φ i ω)) + _
      + ((Θ.bwd c).M i.succ ω - (Θ'.bwd c).M i.succ ω
        - ((Θ.bwd c).M i.castSucc ω - (Θ'.bwd c).M i.castSucc ω))
    ring
  · filter_upwards [h.terminal c, h'.terminal c] with ω h1 h2
    change (Θ.bwd c).Y (Fin.last N) ω - (Θ'.bwd c).Y (Fin.last N) ω = _
    rw [h1, h2, eG]
    change _ = Θ.evalG (linearGenerator G β₁ β₂ : Coeffs ν n m d) c ω
      - Θ'.evalG (linearGenerator G β₁ β₂ : Coeffs ν n m d) c ω
      + ((s.bwd c).ζ ω - (s'.bwd c).ζ ω)
    ring

end HVecTuple

/-! ### The data of `s − s` -/

namespace HVecPert
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N n m : ℕ} {D : HGridDrivers μ N H}

/-- The data `E|ζ|² + P` of the difference of a source with itself vanish. -/
theorem data_sub_self (s : HVecPert D n m) : (s - s).pζ + (s - s).normSq = 0 := by
  have hζ : (s - s).pζ = 0 := Finset.sum_eq_zero fun c _ => by
    change ‖((s - s).bwd c).memLp_ζ.toLp ((s - s).bwd c).ζ‖ ^ 2 = 0
    rw [APosteriori.OneStep.norm_toLp_sq]
    simp
  have hn : (s - s).normSq = 0 := Finset.sum_eq_zero fun i _ => by
    have hχ : (s - s).pχ i = 0 := Finset.sum_eq_zero fun a _ => by
      change ‖(((s - s).fwd a).memLp_χ i).toLp (((s - s).fwd a).χ i)‖ ^ 2 = 0
      rw [APosteriori.OneStep.norm_toLp_sq]
      simp
    have hγ : (s - s).pγ i = 0 := Finset.sum_eq_zero fun a _ => by
      change ∫ ω, ‖((s - s).fwd a).γ i ω‖ ^ 2 ∂μ = 0
      simp
    have hφ : (s - s).pφ i = 0 := Finset.sum_eq_zero fun c _ => by
      change ‖(((s - s).bwd c).memLp_φ i).toLp (((s - s).bwd c).φ i)‖ ^ 2 = 0
      rw [APosteriori.OneStep.norm_toLp_sq]
      simp
    rw [pnode, hχ, hγ, hφ]
    ring
  rw [hζ, hn, add_zero]

end HVecPert

end APosteriori.CoupledFBSDEJ
