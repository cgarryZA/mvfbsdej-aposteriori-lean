/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Matching.Coeffs
import APosteriori.Matching.LawSwap
import APosteriori.Matching.Stability
import APosteriori.MulDeterministicLegs

/-!
# Freezing the law in systems with matching noise feedback

For additive law terms, `b = b₁(t, x, y) + b₂(t, μ)`, `f = f₁(t, x, y) + f₂(t, μ)`,
`g = g₁(x) + g₂(ρ)`, and matching linear noise feedback, a solution solves the system of matching
data in which the law is replaced by its own law flow, and these data are admissible.

## Main definitions

* `matchingLawCoeffs` — the coefficients.
* `frozenData` — the matching data with the law flow frozen.

## Main statements

* `solves_frozenData` — a solution solves the frozen system.
* `admissible_frozenData` — the frozen data are admissible.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.WellPosedness.Stability
open APosteriori.WellPosedness.Stability

universe u v w

variable {E : Type v} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-- The coefficients `b = b₁(t, x, y) + b₂(t, μ)`, `σ = σ₀ - κ Gᵀ z`, `h(e) = H₀(e) - κ Gᵀ u(e)`,
`f = f₁(t, x, y) + f₂(t, μ)`, `g = g₁(x) + g₂(ρ)`. -/
noncomputable def matchingLawCoeffs (ν : Measure E) (G : Matrix (Fin m) (Fin n) ℝ) (κ : ℝ)
    (b₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (b₂ : ℝ → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin n))
    (f₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (f₂ : ℝ → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin m))
    (g₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (g₂ : P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m))
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (H₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) :
    Coeffs ν n m d where
  b t θ μ := b₁ t θ.1 θ.2.1 + b₂ t μ
  σ _ θ _ := σ₀ - κ • GZ Gᵀ θ.2.2.1
  h _ θ _ := H₀ - κ • GU Gᵀ ν θ.2.2.2
  f t θ μ := f₁ t θ.1 θ.2.1 + f₂ t μ
  g x ρ := g₁ x + g₂ ρ

/-- The matching data in which the laws of the state are the values of a flow `μ` on `[0, T]` and
the terminal law is `ρ`; the drift and the driver vanish off `[0, T]`. -/
noncomputable def frozenData (G : Matrix (Fin m) (Fin n) ℝ) (κ : ℝ) (C : Coeffs ν n m d)
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (H₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) (T : ℝ)
    (μ : ℝ → P2 (TupleH ν n m d)) (ρ : P2 (EuclideanSpace ℝ (Fin n))) : MatchingData ν n m d where
  G := G
  κ := κ
  b t x y := (Set.Icc 0 T).indicator (fun t => C.b t (x, y, 0, 0) (μ t)) t
  f t x y := (Set.Icc 0 T).indicator (fun t => C.f t (x, y, 0, 0) (μ t)) t
  g x := C.g x ρ
  σ₀ := σ₀
  H₀ := H₀

variable {G : Matrix (Fin m) (Fin n) ℝ} {κ : ℝ}
  {b₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  {b₂ : ℝ → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin n)}
  {f₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {f₂ : ℝ → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin m)}
  {g₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {g₂ : P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {H₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {T L α β₁ β₂ : ℝ}

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- The time-frozen coefficients are jointly measurable. -/
theorem measurable_frozen {k : ℕ}
    {ψ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin k)}
    (hψ : Measurable[borel (Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d),
      borel (EuclideanSpace ℝ (Fin k))] fun p => ψ p.1 p.2.1 p.2.2.toP2) (hT : 0 ≤ T)
    {μ : ℝ → P2 (TupleH ν n m d)} (hμ : Measurable fun s => (μ s).toP2WH) :
    Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      (Set.Icc 0 T).indicator (fun t => ψ t (p.2.1, p.2.2, 0, 0) (μ t)) p.1 := by
  rw [← BorelSpace.measurable_eq (α := Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d),
    ← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin k))] at hψ
  have hm : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      (Set.projIcc 0 T hT p.1, ((p.2.1, p.2.2, 0, 0) : TupleH ν n m d), (μ p.1).toP2WH) := by
    refine (continuous_projIcc.measurable.comp measurable_fst).prodMk (Measurable.prodMk ?_
      (hμ.comp measurable_fst))
    exact measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_const)
  have h1 := Measurable.indicator (hψ.comp hm) (measurable_fst measurableSet_Icc : MeasurableSet
    ((fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => p.1) ⁻¹' Set.Icc 0 T))
  convert h1 using 1
  funext p
  by_cases hp : p.1 ∈ Set.Icc 0 T
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (by exact hp)]
    simp only [Function.comp_apply, Set.projIcc_of_mem hT hp]
    rfl
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (by exact hp)]

section Solution

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {ξ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **A solution solves the system with its own law flow frozen.** -/
theorem solves_frozenData
    (h : Solves D ℱ hℱW hℱN T (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀) ξ X Y Z U γ) :
    Solves D ℱ hℱW hℱN T
      (frozenData G κ (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀) σ₀ H₀ T
        (fun s => lawP2 P (tupleAt ν X Y Z U s)) (lawP2 P (stateVec X T))).coeffs
      ξ X Y Z U γ := by
  set C := matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀
  set M := frozenData G κ C σ₀ H₀ T (fun s => lawP2 P (tupleAt ν X Y Z U s))
    (lawP2 P (stateVec X T))
  have e1 : driftProc P T M.coeffs X Y Z U = driftProc P T C X Y Z U := by
    funext i ω s
    by_cases hs : s ∈ Set.Icc 0 T
    · simp only [driftProc, Set.indicator_of_mem hs, M, MatchingData.coeffs, frozenData]
      rfl
    · simp only [driftProc, Set.indicator_of_notMem hs]
  have e2 : driverProc P T M.coeffs X Y Z U = driverProc P T C X Y Z U := by
    funext i ω s
    by_cases hs : s ∈ Set.Icc 0 T
    · simp only [driverProc, Set.indicator_of_mem hs, M, MatchingData.coeffs, frozenData]
      rfl
    · simp only [driverProc, Set.indicator_of_notMem hs]
  have e3 : diffusionProc P T M.coeffs X Y Z U = diffusionProc P T C X Y Z U := rfl
  have e4 : terminalVal P T M.coeffs X = terminalVal P T C X := rfl
  exact
    { forcing := h.forcing
      jump_rep := h.jump_rep
      fwd := by rw [e1, e3]; exact h.fwd
      bwd := by rw [e2, e4]; exact h.bwd }

/-- **The origin value of a frozen coefficient is square integrable in time** when the coefficient
is along the solution. -/
theorem memLp_origin {k : ℕ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    (hψm : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      ψ p.1 p.2.1 p.2.2)
    (hlip : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ x x' y y',
      ‖ψ t x y - ψ t x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖))
    {β : Fin k → Ω → ℝ → ℝ} (hβm : ∀ i, Measurable (Function.uncurry (β i)))
    (hβq : ∀ i, Brownian.Ito.energy P T (β i) ≠ ⊤)
    (hβ : ∀ i ω, ∀ t ∈ Set.Icc 0 T, ψ t (stateVec X t ω) (stateVec Y t ω) i = β i ω t)
    (hXm : ∀ i, Measurable (Function.uncurry fun ω s => X i s ω))
    (hYm : ∀ i, Measurable (Function.uncurry fun ω s => Y i s ω))
    (hXq : ∀ i, Brownian.Ito.energy P T (fun ω s => X i s ω) ≠ ⊤)
    (hYq : ∀ i, Brownian.Ito.energy P T (fun ω s => Y i s ω) ≠ ⊤) :
    MemLp (fun t => ψ t 0 0) 2 (volume.restrict (Set.Icc 0 T)) := by
  have hae : ∀ {g : Ω → ℝ → ℝ}, Measurable (Function.uncurry g) → Brownian.Ito.energy P T g ≠ ⊤ →
      ∀ᵐ ω ∂P, MemLp (g ω) 2 (volume.restrict (Set.Icc 0 T)) := by
    intro g hg hq
    filter_upwards [ae_lt_top (hg.enorm.pow_const 2).lintegral_prod_right' hq] with ω hω
    exact memLp_two_of_lintegral_enorm_sq_lt_top
      (hg.comp measurable_prodMk_left).aestronglyMeasurable hω
  obtain ⟨ω, h1, h2, h3⟩ := ((ae_all_iff.2 fun i => hae (hβm i) (hβq i)).and
    ((ae_all_iff.2 fun i => hae (hXm i) (hXq i)).and
      (ae_all_iff.2 fun i => hae (hYm i) (hYq i)))).exists
  have hX := memLp_toLp_of_forall (u := fun t i => X i t ω) h2
  have hY := memLp_toLp_of_forall (u := fun t i => Y i t ω) h3
  have hB := memLp_toLp_of_forall (u := fun t i => β i ω t) h1
  refine (hB.norm.add ((hX.norm.add hY.norm).const_mul L)).mono'
    (hψm.comp (measurable_id.prodMk (measurable_const (a := (0, 0))))).aestronglyMeasurable ?_
  filter_upwards [hlip, ae_restrict_mem measurableSet_Icc] with t ht htT
  have e : ψ t (stateVec X t ω) (stateVec Y t ω) = WithLp.toLp 2 fun i => β i ω t := by
    ext i
    exact hβ i ω t htT
  have h4 := ht 0 (stateVec X t ω) 0 (stateVec Y t ω)
  rw [zero_sub, zero_sub, norm_neg, norm_neg, e] at h4
  have h5 := norm_le_norm_add_norm_sub' (ψ t 0 0) (WithLp.toLp 2 fun i => β i ω t)
  exact h5.trans (add_le_add_right h4 _)

/-- **The data with the law flow of a solution frozen are admissible** under Assumptions 2.3 to
2.5. -/
theorem admissible_frozenData (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) (hT : 0 < T)
    (hJ : JointBorel T (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀))
    (h23 : Assumption23 ℱ P T L (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀))
    (hG : G.rank = min m n)
    (h25 : Assumption25 ℱ P T G α β₁ β₂ (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀))
    (h : Solves D ℱ hℱW hℱN T (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀) ξ X Y Z U γ) :
    (frozenData G κ (matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀) σ₀ H₀ T
      (fun s => lawP2 P (tupleAt ν X Y Z U s)) (lawP2 P (stateVec X T))).Admissible
        T L α β₁ β₂ := by
  set C := matchingLawCoeffs ν G κ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀ with hC
  have hT0 : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), t ∈ Set.Icc 0 T ∧ 0 < t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume 0)] with t ht h0
    exact ⟨ht, lt_of_le_of_ne ht.1 (Ne.symm h0)⟩
  have hsym := fun {t : ℝ} (ht : 0 < t) => exists_symmetric (hℱW ⟨0, hd⟩) ht
  have hXm := fun i => (Probability.measurable_uncurry_of_rightContinuous
    (h.linearFSDEJ i).X_adapted (h.linearFSDEJ i).X_rightCont).comp measurable_swap
  have hYl := fun k => (h.linearBSDEJ k).linearFSDEJ (EventuallyEq.refl _ _) hT.le
  have hYm := fun k => (Probability.measurable_uncurry_of_rightContinuous
    (hYl k).X_adapted (hYl k).X_rightCont).comp measurable_swap
  have hμ : Measurable fun s => (lawP2 P (tupleAt ν X Y Z U s)).toP2WH :=
    (measurable_lawP2_flow (Θ := fun ω s => tupleAt ν X Y Z U s ω)
      (measurable_uncurry_tupleAt hXm hYm (fun k j => (h.linearBSDEJ k).Z_meas j)
        fun k => (h.linearBSDEJ k).U_meas)).toP2WH
  have hbm := measurable_frozen hJ.b_meas hT.le hμ
  have hfm := measurable_frozen hJ.f_meas hT.le hμ
  have hlip : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ x x' y y',
      ‖(Set.Icc 0 T).indicator (fun t => C.b t (x, y, 0, 0) (lawP2 P (tupleAt ν X Y Z U t))) t
        - (Set.Icc 0 T).indicator (fun t => C.b t (x', y', 0, 0)
          (lawP2 P (tupleAt ν X Y Z U t))) t‖
      + ‖(Set.Icc 0 T).indicator (fun t => C.f t (x, y, 0, 0) (lawP2 P (tupleAt ν X Y Z U t))) t
        - (Set.Icc 0 T).indicator (fun t => C.f t (x', y', 0, 0)
          (lawP2 P (tupleAt ν X Y Z U t))) t‖ ≤ L * (‖x - x'‖ + ‖y - y'‖) := by
    filter_upwards [h23.interior, hT0] with t ht htT x x' y y'
    obtain ⟨w, hw, hs, hw0⟩ := hsym htT.2
    obtain ⟨μ, hμ⟩ := lipInteriorAt_pointwise ht hw hs hw0 (x, y, 0, 0) (x', y', 0, 0)
    simp only [Set.indicator_of_mem htT.1]
    simp only [hC, matchingLawCoeffs, add_sub_add_right_eq_sub, sub_self, norm_zero,
      add_zero] at hμ ⊢
    exact hμ
  have hGne : ∃ k i, G k i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : G = 0 := by ext k i; exact hcon k i
    rw [this, Matrix.rank_zero] at hG
    have := lt_min hm hn
    omega
  have hκ : β₁ ≤ κ := by
    haveI : (ae (volume.restrict (Set.Icc (0 : ℝ) T))).NeBot := by
      rw [ae_neBot, ne_eq, Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]
      linarith
    obtain ⟨t, ht, htT⟩ := (h25.interior.and hT0).exists
    obtain ⟨w, hw, hs, hw0⟩ := hsym htT.2
    obtain ⟨k, i, hki⟩ := hGne
    set z : EuclideanSpace ℝ (Fin m × Fin d) := EuclideanSpace.single (k, ⟨0, hd⟩) 1
    obtain ⟨μ, hμ⟩ := mono27At_pointwise ht hw hs hw0 (0, 0, z, 0) (0, 0, 0, 0)
    have hpos : 0 < ‖GZ Gᵀ z‖ ^ 2 := by
      have hne : GZ Gᵀ z ≠ 0 := by
        intro h0
        have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin n × Fin d) => q (i, ⟨0, hd⟩)) h0
        have h2 := GZ_toLp_apply Gᵀ (fun p => z p) i (⟨0, hd⟩ : Fin d)
        have h3 : (WithLp.toLp 2 fun p => z p) = z := rfl
        rw [h3] at h2
        dsimp only at h1
        rw [h2] at h1
        exact hki (by simpa [z, mulVec, dotProduct] using h1)
      positivity
    rw [pairing27_eq] at hμ
    simp only [interiorPairing, diagDiff, adjoint_GX, adjoint_GZ, adjoint_GU, hC,
      matchingLawCoeffs, sub_self, map_zero, inner_zero_right, sub_zero, smul_zero,
      norm_zero, neg_zero, sub_sub_cancel_left, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, zero_add, add_zero] at hμ
    nlinarith
  exact
    { n_pos := hn
      m_pos := hm
      d_pos := hd
      b_meas := hbm
      f_meas := hfm
      L_nonneg := h23.nonneg
      lip := hlip
      lip_g := fun x x' => by
        obtain ⟨w, hw, hs, hw0⟩ := hsym hT
        obtain ⟨ρ, hρ⟩ := lipTerminal_pointwise (C := C) h23.terminal hw hs hw0 x x'
        simpa only [hC, matchingLawCoeffs, frozenData, add_sub_add_right_eq_sub] using hρ
      b_sq := by
        refine memLp_origin (P := P) (X := X) (Y := Y) (L := L) hbm ?_
          (fun i => (h.linearFSDEJ i).b_meas) (fun i => (h.linearFSDEJ i).b_sq) ?_ hXm hYm
          (fun i => (h.linearFSDEJ i).energy_state_ne_top hT.le)
          (fun i => (hYl i).energy_state_ne_top hT.le)
        · filter_upwards [hlip] with t ht x x' y y'
          exact (le_add_of_nonneg_right (norm_nonneg _)).trans (ht x x' y y')
        · intro i ω t ht
          simp only [driftProc, frozenData, Set.indicator_of_mem ht]
          rfl
      f_sq := by
        refine memLp_origin (P := P) (X := X) (Y := Y) (L := L) hfm ?_
          (fun i => (h.linearBSDEJ i).φ_meas) (fun i => (h.linearBSDEJ i).φ_sq) ?_ hXm hYm
          (fun i => (h.linearFSDEJ i).energy_state_ne_top hT.le)
          (fun i => (hYl i).energy_state_ne_top hT.le)
        · filter_upwards [hlip] with t ht x x' y y'
          exact (le_add_of_nonneg_left (norm_nonneg _)).trans (ht x x' y y')
        · intro i ω t ht
          simp only [driverProc, frozenData, Set.indicator_of_mem ht]
          rfl
      le_κ := hκ
      mono := by
        filter_upwards [h25.interior, hT0] with t ht htT x x' y y'
        obtain ⟨w, hw, hs, hw0⟩ := hsym htT.2
        obtain ⟨μ, hμ⟩ := mono27At_pointwise ht hw hs hw0 (x, y, 0, 0) (x', y', 0, 0)
        rw [pairing27_eq] at hμ
        simp only [frozenData, Set.indicator_of_mem htT.1]
        simp only [interiorPairing, diagDiff, adjoint_GX, adjoint_GZ, adjoint_GU, hC,
          matchingLawCoeffs, add_sub_add_right_eq_sub, sub_self, map_zero, inner_zero_left,
          norm_zero, add_zero, inner_neg_left] at hμ ⊢
        linarith
      mono_g := fun x x' => by
        obtain ⟨w, hw, hs, hw0⟩ := hsym hT
        obtain ⟨ρ, hρ⟩ := monoTerminal_pointwise h25 hw hs hw0 x x'
        simpa only [hC, matchingLawCoeffs, frozenData, add_sub_add_right_eq_sub] using hρ
      rank := hG
      constants := h25.constants }

end Solution

end APosteriori
