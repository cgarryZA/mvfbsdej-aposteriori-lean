/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecEnlExistence
import APosteriori.Interpolation.HeldDistance

/-!
# The held interpolation of the discrete scheme

An exact solution `Θπ` of the discrete scheme over the enlarged filtration, following the
coefficients `C`, has a held interpolation of its node states. The interpolation of the forward
coordinates takes the values `Xπ_i` at the nodes, and that of the backward coordinates the values
`Yπ_i − Mπ_i`, with `Mπ` the orthogonal martingale, so its error is `𝔼|Mπ_N|²`.

## Main statements

* `HBackwardData.lintegral_M_sq_le` — the second moment of the orthogonal martingale increases.
* `HVecTuple.exists_isHeldInterp` — the held interpolation of a solution of the scheme.
-/

open MeasureTheory ProbabilityTheory Filter WithLp
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ APosteriori.OneStep
  MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Existence
  MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.System
  APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.Law

universe u v w

section Martingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : HGridDrivers μ N H}

/-- **The second moment of the orthogonal martingale is largest at the terminal node**:
`𝔼|M_i|² ≤ 𝔼|M_N|²`. -/
theorem _root_.APosteriori.CoupledFBSDEJ.HBackwardData.lintegral_M_sq_le (B : HBackwardData D)
    (i : Fin (N + 1)) : ∫⁻ ω, ‖B.M i ω‖ₑ ^ 2 ∂μ ≤ ∫⁻ ω, ‖B.M (Fin.last N) ω‖ₑ ^ 2 ∂μ := by
  set Θ : HGridTuple D := HGridTuple.ofHalves HForwardData.zero B
  set Θ₀ : HGridTuple D := HGridTuple.ofHalves HForwardData.zero HBackwardData.zero
  have hz : ∀ k, Θ.dM Θ₀ k = (B.memLp_M k).toLp _ := fun k => by
    have h0 : Θ₀.Mv k = 0 := MemLp.toLp_zero _
    change Θ.Mv k - Θ₀.Mv k = _
    rw [h0, sub_zero]
    rfl
  have hn : ∀ k, ∫⁻ ω, ‖B.M k ω‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖Θ.dM Θ₀ k‖ ^ 2) := fun k => by
    rw [hz, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_toLp, eLpNorm_two_sq]
  rw [hn, hn]
  exact ENNReal.ofReal_le_ofReal (Θ.norm_dM_sq_le Θ₀ i)

end Martingale

section Coordinates

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {k d : ℕ}

/-- The Brownian part of an integrand from its coordinates. -/
theorem toLp_eq_of_integrandCoord {z : EuclideanSpace ℝ (Fin k × Fin d)}
    {a : Lp (EuclideanSpace ℝ (Fin k)) 2 ν} {σ : Fin k → Fin d → ℝ}
    (h : ∀ i l, σ i l = (integrandCoordEquiv ν (Fin k) (Fin d) (toLp 2 (z, a)) i).fst l) :
    toLp 2 (fun p : Fin k × Fin d => σ p.1 p.2) = z := by
  ext p
  simp [h, integrandCoordEquiv_apply, rowsEquiv_apply]

/-- The jump part of an integrand from its coordinates. -/
theorem toLp_ae_eq_of_integrandCoord {z : EuclideanSpace ℝ (Fin k × Fin d)}
    {a : Lp (EuclideanSpace ℝ (Fin k)) 2 ν} {γ : Fin k → E → ℝ}
    (h : ∀ i, γ i =ᵐ[ν] (integrandCoordEquiv ν (Fin k) (Fin d) (toLp 2 (z, a)) i).snd) :
    (fun e => (toLp 2 fun i => γ i e : EuclideanSpace ℝ (Fin k))) =ᵐ[ν] a := by
  have h' : ∀ i, γ i =ᵐ[ν] fun e => a e i := fun i => by
    refine (h i).trans ?_
    rw [integrandCoordEquiv_apply]
    exact coeFn_lpCoord i a
  filter_upwards [ae_all_iff.mpr h'] with e he
  ext i
  exact he i

end Coordinates

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T : ℝ} {N : ℕ} {C : Coeffs ν n m d}
  {hτ : 0 < T / N}

/-- **The held interpolation of a solution of the discrete scheme**: for a solution `Θπ` following
`C` there is a held interpolation of its node states with initial values `Xπ_0`, `Yπ_0` and error
`𝔼|Mπ_N|²`. -/
theorem _root_.APosteriori.CoupledFBSDEJ.HVecTuple.exists_isHeldInterp (hT : 0 < T) (hN : 0 < N)
    {Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hs : Θπ.IsScheme)
    (hf : Θπ.Follows C T) :
    ∃ (θ : ℕ → Ω → TupleH ν n m d) (b : Fin n → Ω → ℝ → ℝ) (X : Fin n → ℝ → Ω → ℝ)
      (σ : Fin n → ℝ → Ω → Fin d → ℝ) (η : Fin n → ℝ → Ω → E → ℝ) (φ : Fin m → Ω → ℝ → ℝ)
      (Y : Fin m → ℝ → Ω → ℝ) (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
      (∀ i : Fin N, θ i = Θπ.nodeState i) ∧
      IsHeldInterp D (enlJoint 𝒢₀ D h𝒢₀) (isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
        (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) T N C θ
        (∑ c, ∫⁻ ω, ‖(Θπ.bwd c).M (Fin.last N) ω‖ₑ ^ 2 ∂P) (fun a => (Θπ.fwd a).X 0) b X σ η
        (fun c => (Θπ.bwd c).Y 0) φ Y Z U := by
  classical
  have h0 : (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0 = enlJoint 𝒢₀ D h𝒢₀ 0 :=
    levyL2GridDriversEnl_ℱ_zero 𝒢₀ D h𝒢₀ hind₀ hτ
  have hF := fun a => exists_heldForward D h𝒢₀ hind₀ hT hN.ne' hτ ((Θπ.fwd a).memLp_X 0)
    (h0 ▸ ((Θπ.fwd a).adapted_X 0).measurable) (Θπ.fwd a).memLp_b (Θπ.fwd a).adapted_b
    (Θπ.fwd a).memLp_s (Θπ.fwd a).adapted_s
  have hG := fun c => exists_heldForward D h𝒢₀ hind₀ hT hN.ne' hτ ((Θπ.bwd c).memLp_Y 0)
    (h0 ▸ ((Θπ.bwd c).adapted_Y 0).measurable) (b := fun i ω => -(Θπ.bwd c).f i ω)
    (fun i => ((Θπ.bwd c).memLp_f i).neg) (fun i => ((Θπ.bwd c).adapted_f i).neg)
    (Θπ.bwd c).memLp_Z (Θπ.bwd c).adapted_Z
  choose b X σ η hX hb hσ hη hXn using hF
  choose φ Y Z U hY hφ hZ hU hYn using hG
  set θ : ℕ → Ω → TupleH ν n m d := fun i => if h : i < N then Θπ.nodeState ⟨i, h⟩ else 0 with hθ
  have hθi : ∀ (i : ℕ) (hi : i < N), θ i = Θπ.nodeState ⟨i, hi⟩ := fun i hi => dif_pos hi
  -- the values at the nodes
  have hXk : ∀ a (k : Fin (N + 1)), X a (gridPt T N k) =ᵐ[P] (Θπ.fwd a).X k := fun a k => by
    filter_upwards [hXn a k, ae_all_iff.mpr ((hs.fwd a) ·)] with ω h1 h2
    rw [h1]
    have h3 : (fun j => T / N * (Θπ.fwd a).b j ω
          + (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j ((Θπ.fwd a).s j) ω)
        = fun j => (Θπ.fwd a).X j.succ ω - (Θπ.fwd a).X j.castSucc ω := by
      funext j
      rw [h2 j, HGridDrivers.incr_eq _ j ((Θπ.fwd a).memLp_s j) ((Θπ.fwd a).adapted_s j)]
      change T / N * _ + (((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step j).incrFun
        ((Θπ.fwd a).sv j)) ω = _ + T / N * _ + _ - _
      ring
    rw [h3, cum_telescope fun j => (Θπ.fwd a).X j ω]
    ring
  have hYk : ∀ c (k : Fin (N + 1)), Y c (gridPt T N k)
      =ᵐ[P] fun ω => (Θπ.bwd c).Y k ω - (Θπ.bwd c).M k ω := fun c k => by
    filter_upwards [hYn c k, ae_all_iff.mpr ((hs.bwd c).backward ·), (Θπ.bwd c).M_zero]
      with ω h1 h2 hM0
    rw [h1]
    have h3 : (fun j => T / N * -(Θπ.bwd c).f j ω
          + (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j ((Θπ.bwd c).Z j) ω)
        = fun j => ((Θπ.bwd c).Y j.succ ω - (Θπ.bwd c).M j.succ ω)
          - ((Θπ.bwd c).Y j.castSucc ω - (Θπ.bwd c).M j.castSucc ω) := by
      funext j
      rw [h2 j, HGridDrivers.incr_eq _ j ((Θπ.bwd c).memLp_Z j) ((Θπ.bwd c).adapted_Z j)]
      change T / N * _ + (((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step j).incrFun
        ((Θπ.bwd c).Zv j)) ω = _ - T / N * _ + _ + _ - _ - _
      ring
    rw [h3, cum_telescope fun j => (Θπ.bwd c).Y j ω - (Θπ.bwd c).M j ω, hM0]
    simp
  have hNT : gridPt T N (Fin.last N : ℕ) = T := gridPt_self T hN.ne'
  refine ⟨θ, b, X, σ, η, φ, Y, Z, U, fun i => hθi i i.isLt, ?_⟩
  exact
  { node_meas := fun i hi => by
      rw [hθi i hi]
      exact Θπ.stronglyMeasurable_nodeState ⟨i, hi⟩
    node_memLp := fun i hi => by
      rw [hθi i hi]
      exact Θπ.memLp_nodeState ⟨i, hi⟩
    fwd := hX
    bwd := hY
    b_eq := fun i hi s hs ω => by
      rw [hθi i hi]
      ext a
      change b a ω s = _
      rw [hb a ⟨i, hi⟩ s hs ω, hf.b]
      rfl
    σ_eq := fun i hi s hs ω => by
      rw [hθi i hi]
      refine toLp_eq_of_integrandCoord (ν := ν) (σ := fun a l => σ a s ω l)
        (a := C.h (gridPt T N i) (Θπ.nodeState ⟨i, hi⟩ ω) (lawP2 P (Θπ.nodeState ⟨i, hi⟩)))
        fun a l => ?_
      rw [hσ a ⟨i, hi⟩ s hs ω l, hf.s]
      rfl
    η_eq := fun i hi s hs ω => by
      rw [hθi i hi]
      refine toLp_ae_eq_of_integrandCoord (γ := fun a => η a s ω)
        (z := C.σ (gridPt T N i) (Θπ.nodeState ⟨i, hi⟩ ω) (lawP2 P (Θπ.nodeState ⟨i, hi⟩)))
        fun a => ?_
      have h1 := hη a ⟨i, hi⟩ s hs ω
      rw [hf.s] at h1
      exact h1
    φ_eq := fun i hi s hs ω => by
      rw [hθi i hi]
      ext c
      change φ c ω s = _
      rw [hφ c ⟨i, hi⟩ s hs ω, hf.f]
      rfl
    Z_eq := fun i hi s hs ω => by
      rw [hθi i hi]
      refine toLp_eq_of_integrandCoord (ν := ν) (σ := fun c l => Z c s ω l)
        (a := (Θπ.nodeState ⟨i, hi⟩ ω).2.2.2) fun c l => ?_
      rw [hZ c ⟨i, hi⟩ s hs ω l, Θπ.integrandCoordEquiv_nodeState]
    U_eq := fun i hi s hs ω => by
      rw [hθi i hi]
      refine toLp_ae_eq_of_integrandCoord (γ := fun c => U c s ω)
        (z := (Θπ.nodeState ⟨i, hi⟩ ω).2.2.1) fun c => ?_
      rw [Θπ.integrandCoordEquiv_nodeState]
      exact hU c ⟨i, hi⟩ s hs ω
    X_node := fun i hi => by
      rw [hθi i hi]
      filter_upwards [ae_all_iff.mpr fun a => hXk a (Fin.castSucc ⟨i, hi⟩)] with ω h1
      ext a
      exact h1 a
    Y_node := fun i hi => by
      rw [hθi i hi]
      set k : Fin (N + 1) := Fin.castSucc ⟨i, hi⟩
      calc _ = ∫⁻ ω, ∑ c, ‖(Θπ.bwd c).M k ω‖ₑ ^ 2 ∂P := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_all_iff.mpr fun c => hYk c k] with ω h1
            have h2 : stateVec Y (gridPt T N i) ω - (Θπ.nodeState ⟨i, hi⟩ ω).2.1
                = toLp 2 fun c => -(Θπ.bwd c).M k ω := by
              ext c
              change Y c (gridPt T N k) ω - (Θπ.bwd c).Y k ω = -(Θπ.bwd c).M k ω
              rw [h1 c]
              ring
            simp only [h2, enorm_euclidean_sq, enorm_neg]
        _ = ∑ c, ∫⁻ ω, ‖(Θπ.bwd c).M k ω‖ₑ ^ 2 ∂P := lintegral_finsetSum' _ fun c _ =>
            ((Θπ.bwd c).memLp_M k).aestronglyMeasurable.enorm.pow_const 2
        _ ≤ _ := Finset.sum_le_sum fun c _ => (Θπ.bwd c).lintegral_M_sq_le k
    Y_term := by
      have hxT : (fun ω => (toLp 2 fun a => X a T ω : EuclideanSpace ℝ (Fin n)))
          =ᵐ[P] Θπ.xAt (Fin.last N) := by
        filter_upwards [ae_all_iff.mpr fun a => hXk a (Fin.last N)] with ω h1
        ext a
        have h2 := h1 a
        rw [hNT] at h2
        exact h2
      refine le_of_eq ?_
      rw [← lintegral_finsetSum' _ fun c _ =>
        ((Θπ.bwd c).memLp_M (Fin.last N)).aestronglyMeasurable.enorm.pow_const 2]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr fun c => hYk c (Fin.last N), hxT,
        ae_all_iff.mpr fun c => (hs.bwd c).terminal] with ω h1 h2 h3
      refine Finset.sum_congr rfl fun c _ => ?_
      have h4 : Y c T ω - terminalVal P T C X c ω = -(Θπ.bwd c).M (Fin.last N) ω := by
        have h5 := h1 c
        rw [hNT] at h5
        have h6 : terminalVal P T C X c ω = Θπ.evalG C c ω := by
          unfold terminalVal HVecTuple.evalG
          rw [h2, lawP2_congr hxT]
        rw [h5, h3 c, hf.g c, h6]
        ring
      beta_reduce
      rw [h4, ← enorm_neg ((Θπ.bwd c).M (Fin.last N) ω)]
      rfl }

end APosteriori
