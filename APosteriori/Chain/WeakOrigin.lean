/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.ChainEnergy
import APosteriori.FrozenLaw.Scheme

/-!
# The kicked chain for coefficients whose driver is bounded at the origin up to `τ^{-1/2}`

For law-dependent coefficients the zero candidate is at bounded distance of the exact discrete
solution, so that the node energies `E|X_j|²`, `E|Y_j|²` and `τ E‖(Z_i, U_i)‖²` are bounded
uniformly in the grid. The coefficients frozen along that solution therefore satisfy
`τ |f_i(0)|² ≤ K₁`, and under this weaker origin bound the discrete error of the kicked chain is
still of first order.

## Main statements

* `Epi_zeroCand_eq`, `dpi_zeroCand_le'` — the zero candidate for law-dependent coefficients.
* `MollifiedChain.integral_fTerm_le'`, `MollifiedChain.dpi_cand_le'` — the driver terms and the
  discrete error of the chain.
* `MollifiedChain.integral_field_residual_le` — `E|Y_j − v_j(X_j)|²` along an exact solution.
-/

open MeasureTheory ProbabilityTheory Filter WithLp Module MVFBSDEJ.Law MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
open scoped ENNReal

universe u v w

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.System StepConst APosteriori.FrozenLaw

/-! ### The zero candidate for law-dependent coefficients -/

section Zero

/-- The coefficients at the law `δ₀`. -/
noncomputable def atDirac {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
    (C : Coeffs ν n m d) : Coeffs ν n m d where
  b t θ _ := C.b t θ (P2.dirac 0)
  σ t θ _ := C.σ t θ (P2.dirac 0)
  h t θ _ := C.h t θ (P2.dirac 0)
  f t θ _ := C.f t θ (P2.dirac 0)
  g x _ := C.g x (P2.dirac 0)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n m : ℕ}
  (𝒟 : HGridDrivers P N (LevyL2Integrand d ν)) {C : Coeffs ν n m d} {T : ℝ}

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] [IsProbabilityMeasure P] in
theorem nodeState_zeroCand (i : Fin N) (ω : Ω) :
    (zeroCand 𝒟 n m).toTuple.nodeState i ω = 0 := by
  have e : (zeroCand 𝒟 n m).toTuple.zuAt i ω = 0 := by
    unfold HVecTuple.zuAt
    exact map_zero (integrandCoordEquiv ν (Fin m) (Fin d)).symm
  rw [HVecTuple.nodeState, e]
  rfl

/-- The estimator of the zero candidate reads the coefficients at the law `δ₀` only. -/
theorem Epi_zeroCand_eq [NeZero N] (ξ₀ : Fin n → Ω → ℝ) :
    (zeroCand 𝒟 n m).Epi C T ξ₀ = (zeroCand 𝒟 n m).Epi (atDirac C) T ξ₀ := by
  have h1 : ∀ i, lawP2 P ((zeroCand 𝒟 n m).toTuple.nodeState i) = P2.dirac 0 := fun i => by
    rw [show (zeroCand 𝒟 n m).toTuple.nodeState i = fun _ => 0 from
      funext (nodeState_zeroCand 𝒟 i), lawP2_const_zero]
  have h2 : lawP2 P ((zeroCand 𝒟 n m).toTuple.xAt (Fin.last N)) = P2.dirac 0 := by
    rw [show (zeroCand 𝒟 n m).toTuple.xAt (Fin.last N) = fun _ => 0 from rfl, lawP2_const_zero]
  have eB : (zeroCand 𝒟 n m).toTuple.evalB C T
      = (zeroCand 𝒟 n m).toTuple.evalB (atDirac C) T := by
    funext i a ω
    rw [HVecTuple.evalB, h1]; rfl
  have eS : (zeroCand 𝒟 n m).toTuple.evalS C T
      = (zeroCand 𝒟 n m).toTuple.evalS (atDirac C) T := by
    funext i a ω
    rw [HVecTuple.evalS, h1]; rfl
  have eF : (zeroCand 𝒟 n m).toTuple.evalF C T
      = (zeroCand 𝒟 n m).toTuple.evalF (atDirac C) T := by
    funext i a ω
    rw [HVecTuple.evalF, h1]; rfl
  have eG : (zeroCand 𝒟 n m).toTuple.evalG C = (zeroCand 𝒟 n m).toTuple.evalG (atDirac C) := by
    funext a ω
    rw [HVecTuple.evalG, h2]; rfl
  unfold HVecCand.Epi HVecCand.resX HVecCand.resY
  rw [eB, eS, eF, eG]

end Zero

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T : ℝ} {N : ℕ} {hτ : 0 < T / N} {n m : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {L α β₁ β₂ β γ a r K₀ K₁ : ℝ}
  {S : StepConst (4 * L ^ 2) L T β γ a} {C : Coeffs ν n m d}
  {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}

/-- **The zero candidate** is at bounded distance of the exact discrete solution, for
law-dependent coefficients. -/
theorem dpi_zeroCand_le' [NeZero N] (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : Constants n m α β₁ β₂)
    (hN : NodeHyps (enlJoint 𝒢₀ D h𝒢₀) P T N G L α β₁ β₂ C) (hJ : JointBorel T C)
    (h0 : OriginBound C T N K₀) (hmesh : T / N ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂)
    {Kξ : ℝ} (hKξ : ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P ≤ Kξ) (hξ : MemLp ξ₀ 2 P)
    {Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hπs : Θπ.IsScheme)
    (hπ : Θπ.Follows C T) (hπ0 : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) :
    (zeroCand _ n m).Dpi Θπ.cand ≤ solBound G L T α β₁ β₂ K₀ Kξ := by
  have hT := pos_of_div_pos_natCast hτ
  have hrel := constRelOfRank_pos (β₁ := β₁) hG hm hn (by positivity : 0 ≤ 10 * L ^ 2) hT.le
    hc.α_nonneg hc.β₂_nonneg
  refine (HVecCand.reliability_levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ hG hm hn hc
    hN hJ hmesh hπs hπ hπ0 _).trans (mul_le_mul_of_nonneg_left ?_ hrel.le)
  rw [Epi_zeroCand_eq]
  refine (Epi_zeroCand_le (C := atDirac C) _
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ => rfl⟩
    (natCast_mul_levyL2GridDriversEnl_τ 𝒢₀ D h𝒢₀ hind₀ hτ) h0.node h0.terminal _).trans ?_
  rw [sum_integral_sq_apply hξ]
  exact add_le_add_left hKξ _

namespace MollifiedChain

section Terms

variable (Q : MollifiedChain 𝒢₀ D h𝒢₀ hind₀ hτ S G C r ξ₀) (hξ : MemLp ξ₀ 2 P)
  (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀)
  (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
include hξ hξm

/-- **The energy of the driver terms** is of first order when `τ |f_i(0)|² ≤ K₁`. -/
theorem integral_fTerm_le' (hK₁ : 0 ≤ K₁)
    (hf0 : ∀ i < N, T / N * ‖C.f (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2 ≤ K₁) (hτ1 : T / N ≤ 1)
    (j : Fin (N + 1)) :
    MemLp (Q.Γ.fTerm j) 2 P ∧ ∫ ω, ‖Q.Γ.fTerm j ω‖ ^ 2 ∂P
      ≤ T / N * (2 * K₁ + 48 * L ^ 2 * ((Q.cand hξ hξm).Dpi Θ + (zeroCand _ n m).Dpi Θ)) := by
  obtain ⟨hX, hYZ⟩ := Q.integral_node_le hξ hξm Θ
  set DB := (Q.cand hξ hξm).Dpi Θ + (zeroCand _ n m).Dpi Θ
  have hDB : 0 ≤ 2 * DB := by
    have := (integral_nonneg fun _ => sq_nonneg _).trans (hX 0)
    linarith
  induction j using Fin.lastCases with
  | last =>
    have e : Q.Γ.fTerm (Fin.last N) = fun _ => 0 := funext fun ω => by
      simp [KickedChain.fTerm]
    rw [e]
    refine ⟨MemLp.zero, ?_⟩
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    exact mul_nonneg hτ.le (by nlinarith [sq_nonneg L])
  | cast i =>
    obtain ⟨hY, hZ⟩ := hYZ i
    obtain ⟨K, hK'⟩ := Q.stepBound i
    have hXm := Q.memLp_X hξ hξm i.castSucc
    have mY := memLp_comp_of_growth hK'.cont_y hK'.le_y hXm
    have mZ := memLp_comp_of_growth hK'.cont_k hK'.le_k hXm
    set c := nodeCoeffs C T N i
    have e : Q.Γ.fTerm i.castSucc = fun ω => (T / N) • c.f (Q.Γ.X i.castSucc ω)
        (Q.y i (Q.Γ.X i.castSucc ω)) (Q.k i (Q.Γ.X i.castSucc ω)) := funext fun ω => by
      simp [KickedChain.fTerm, c]
    set K₀ := ‖c.f 0 0 0‖ ^ 2 with hK₀
    have hK : 0 ≤ K₀ := sq_nonneg _
    have hf1 : T / N * K₀ ≤ K₁ := hf0 i i.isLt
    have hle : ∀ x y k, ‖c.f x y k‖ ^ 2
        ≤ 2 * K₀ + 8 * L ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖k‖ ^ 2) := fun x y k => by
      have h1 := (Q.step i).lipSq x 0 y 0 k 0
      simp only [sub_zero] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (c.f x y k) (c.f 0 0 0)) 2
      nlinarith [sq_nonneg (‖c.f x y k - c.f 0 0 0‖ - ‖c.f 0 0 0‖), hK₀,
        sq_nonneg ‖c.b x y k - c.b 0 0 0‖, sq_nonneg ‖c.s x y k - c.s 0 0 0‖]
    have hfc : Continuous fun x => c.f x (Q.y i x) (Q.k i x) := by
      have hy := hK'.cont_y
      have hk := hK'.cont_k
      have hg : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          4 * L ^ 2 * (‖p.1 - p.2‖ ^ 2 + ‖Q.y i p.1 - Q.y i p.2‖ ^ 2
            + ‖Q.k i p.1 - Q.k i p.2‖ ^ 2) := by fun_prop
      refine continuous_of_sq_norm_sub_le hg (fun x => by simp) fun x x' => ?_
      have h1 := (Q.step i).lipSq x x' (Q.y i x) (Q.y i x') (Q.k i x) (Q.k i x')
      linarith [sq_nonneg ‖c.b x (Q.y i x) (Q.k i x) - c.b x' (Q.y i x') (Q.k i x')‖,
        sq_nonneg ‖c.s x (Q.y i x) (Q.k i x) - c.s x' (Q.y i x') (Q.k i x')‖]
    set F := fun ω => c.f (Q.Γ.X i.castSucc ω) (Q.y i (Q.Γ.X i.castSucc ω))
      (Q.k i (Q.Γ.X i.castSucc ω)) with hF
    have iX := integrable_norm_sq_of_memLp hXm
    have iY := integrable_norm_sq_of_memLp mY
    have iZ := integrable_norm_sq_of_memLp mZ
    have iR : Integrable (fun ω => 2 * K₀ + 8 * L ^ 2 * (‖Q.Γ.X i.castSucc ω‖ ^ 2
        + ‖Q.y i (Q.Γ.X i.castSucc ω)‖ ^ 2 + ‖Q.k i (Q.Γ.X i.castSucc ω)‖ ^ 2)) P :=
      (integrable_const _).add (((iX.add iY).add iZ).const_mul _)
    have mF : MemLp F 2 P := by
      have hm : AEStronglyMeasurable F P := hfc.comp_aestronglyMeasurable hXm.1
      refine (memLp_two_iff_integrable_sq_norm hm).2 (iR.mono' (hm.norm.pow 2)
        (ae_of_all _ fun ω => ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle _ _ _
    rw [e]
    refine ⟨mF.const_smul (T / N), ?_⟩
    have h1 : ∫ ω, ‖F ω‖ ^ 2 ∂P ≤ 2 * K₀ + 8 * L ^ 2 * (∫ ω, ‖Q.Γ.X i.castSucc ω‖ ^ 2 ∂P
        + ∫ ω, ‖Q.y i (Q.Γ.X i.castSucc ω)‖ ^ 2 ∂P
        + ∫ ω, ‖Q.k i (Q.Γ.X i.castSucc ω)‖ ^ 2 ∂P) := by
      refine (integral_mono (integrable_norm_sq_of_memLp mF) iR fun ω => hle _ _ _).trans
        (le_of_eq ?_)
      have j1 : Integrable (fun ω => ‖Q.Γ.X i.castSucc ω‖ ^ 2
        + ‖Q.y i (Q.Γ.X i.castSucc ω)‖ ^ 2) P := iX.add iY
      have j2 : Integrable (fun ω => ‖Q.Γ.X i.castSucc ω‖ ^ 2
        + ‖Q.y i (Q.Γ.X i.castSucc ω)‖ ^ 2 + ‖Q.k i (Q.Γ.X i.castSucc ω)‖ ^ 2) P := j1.add iZ
      rw [integral_add (integrable_const _) (j2.const_mul _), integral_const_mul (8 * L ^ 2),
        integral_add j1 iZ, integral_add iX iY]
      simp
    have h2 : ∫ ω, ‖(T / N) • F ω‖ ^ 2 ∂P = T / N * (T / N * ∫ ω, ‖F ω‖ ^ 2 ∂P) := by
      simp only [norm_smul, mul_pow, integral_const_mul, Real.norm_eq_abs, sq_abs]
      ring
    change ∫ ω, ‖(T / N) • F ω‖ ^ 2 ∂P ≤ _
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ hτ.le
    have h3 := mul_le_mul_of_nonneg_left h1 hτ.le
    have hx := hX i.castSucc
    have e2 : 2 * (Q.cand hξ hξm).Dpi Θ + 2 * (zeroCand _ n m).Dpi Θ = 2 * DB := by
      simp only [DB]; ring
    rw [e2] at hx hY hZ
    set IX := ∫ ω, ‖Q.Γ.X i.castSucc ω‖ ^ 2 ∂P
    set IY := ∫ ω, ‖Q.y i (Q.Γ.X i.castSucc ω)‖ ^ 2 ∂P
    set IZ := ∫ ω, ‖Q.k i (Q.Γ.X i.castSucc ω)‖ ^ 2 ∂P
    have k1 : T / N * IX ≤ 2 * DB := (mul_le_mul hτ1 hx (integral_nonneg fun _ => sq_nonneg _)
      zero_le_one).trans (by linarith)
    have k2 : T / N * IY ≤ 2 * DB := (mul_le_mul hτ1 hY (integral_nonneg fun _ => sq_nonneg _)
      zero_le_one).trans (by linarith)
    have k3 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add k1 k2) hZ)
      (by positivity : 0 ≤ 8 * L ^ 2)
    nlinarith

omit hξ hξm in
/-- The value of the chain at a node is the field minus the driver term. -/
theorem yAt_eq (j : Fin (N + 1)) (ω : Ω) :
    KickedChain.yAt N Q.y (fun x => C.g x (P2.dirac 0)) j (Q.Γ.X j ω)
      = Q.v j (Q.Γ.X j ω) - Q.Γ.fTerm j ω := by
  unfold KickedChain.yAt KickedChain.fTerm
  split_ifs with hj
  · rw [Q.next ⟨j, hj⟩]
    exact (add_sub_cancel_right _ _).symm
  · have hjN : (j : ℕ) = N := by omega
    rw [hjN, Q.v_last, sub_zero]

/-- **The field along a candidate**: `E|Y_j − v_j(X_j)|² ≤ 3 (1 + C_v²) Dπ + 3 F` with `F` a bound
of the energies of the driver terms. -/
theorem integral_field_residual_le {F : ℝ} (hFm : ∀ j, MemLp (Q.Γ.fTerm j) 2 P)
    (hF : ∀ j, ∫ ω, ‖Q.Γ.fTerm j ω‖ ^ 2 ∂P ≤ F) (j : Fin (N + 1)) :
    ∫ ω, ‖Θ.toTuple.yAt j ω - Q.v j (Θ.toTuple.xAt j ω)‖ ^ 2 ∂P
      ≤ 3 * (1 + S.Cv (GX G) ^ 2) * (Q.cand hξ hξm).Dpi Θ + 3 * F := by
  set A := Q.cand hξ hξm
  have hg := Q.good j (Nat.le_of_lt_succ j.isLt)
  have mx := A.toTuple.memLp_xAt j
  have mx' := Θ.toTuple.memLp_xAt j
  have my := A.toTuple.memLp_yAt j
  have my' := Θ.toTuple.memLp_yAt j
  have m1 : MemLp (fun ω => A.toTuple.yAt j ω - Θ.toTuple.yAt j ω) 2 P := my.sub my'
  have m2 : MemLp (fun ω => A.toTuple.xAt j ω - Θ.toTuple.xAt j ω) 2 P := mx.sub mx'
  have eX : ∫ ω, ‖A.toTuple.xAt j ω - Θ.toTuple.xAt j ω‖ ^ 2 ∂P ≤ A.Dpi Θ := by
    rw [← sum_integral_sq_apply m2]
    exact HVecCand.sum_integral_X_sub_sq_le_Dpi A Θ j
  have eY : ∫ ω, ‖A.toTuple.yAt j ω - Θ.toTuple.yAt j ω‖ ^ 2 ∂P ≤ A.Dpi Θ := by
    rw [← sum_integral_sq_apply m1]
    exact HVecCand.sum_integral_Y_sub_sq_le_Dpi A Θ j
  have i1 := (integrable_norm_sq_of_memLp m1).const_mul 3
  have i2 := (integrable_norm_sq_of_memLp m2).const_mul (3 * S.Cv (GX G) ^ 2)
  have i3 := (integrable_norm_sq_of_memLp (hFm j)).const_mul 3
  have i12 := i1.add i2
  have hpt : ∀ ω, ‖Θ.toTuple.yAt j ω - Q.v j (Θ.toTuple.xAt j ω)‖ ^ 2
      ≤ 3 * ‖A.toTuple.yAt j ω - Θ.toTuple.yAt j ω‖ ^ 2
        + 3 * S.Cv (GX G) ^ 2 * ‖A.toTuple.xAt j ω - Θ.toTuple.xAt j ω‖ ^ 2
        + 3 * ‖Q.Γ.fTerm j ω‖ ^ 2 := fun ω => by
    have e : A.toTuple.yAt j ω = Q.v j (A.toTuple.xAt j ω) - Q.Γ.fTerm j ω := Q.yAt_eq j ω
    have h1 := hg.norm_sub_le (A.toTuple.xAt j ω) (Θ.toTuple.xAt j ω)
    have e2 : Θ.toTuple.yAt j ω - Q.v j (Θ.toTuple.xAt j ω)
        = -(A.toTuple.yAt j ω - Θ.toTuple.yAt j ω)
          + (Q.v j (A.toTuple.xAt j ω) - Q.v j (Θ.toTuple.xAt j ω)) - Q.Γ.fTerm j ω := by
      rw [e]; abel
    have h2 : ‖Θ.toTuple.yAt j ω - Q.v j (Θ.toTuple.xAt j ω)‖
        ≤ ‖A.toTuple.yAt j ω - Θ.toTuple.yAt j ω‖
          + S.Cv (GX G) * ‖A.toTuple.xAt j ω - Θ.toTuple.xAt j ω‖ + ‖Q.Γ.fTerm j ω‖ := by
      rw [e2]
      refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
      rw [norm_neg]
      exact add_le_add_right h1 _
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    set p := ‖A.toTuple.yAt j ω - Θ.toTuple.yAt j ω‖
    set q := S.Cv (GX G) * ‖A.toTuple.xAt j ω - Θ.toTuple.xAt j ω‖ with hq
    set s := ‖Q.Γ.fTerm j ω‖
    have h3 : 3 * S.Cv (GX G) ^ 2 * ‖A.toTuple.xAt j ω - Θ.toTuple.xAt j ω‖ ^ 2 = 3 * q ^ 2 := by
      rw [hq]; ring
    rw [h3]
    nlinarith [sq_nonneg (p - q), sq_nonneg (p - s), sq_nonneg (q - s)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (i12.add i3)
    (ae_of_all _ hpt)).trans ?_
  have e3 := integral_add i12 i3
  have e4 := integral_add i1 i2
  simp only [Pi.add_apply] at e3
  refine (le_of_eq e3).trans ?_
  rw [e4, integral_const_mul, integral_const_mul, integral_const_mul]
  have h4 := mul_le_mul_of_nonneg_left eX (by positivity : 0 ≤ 3 * S.Cv (GX G) ^ 2)
  linarith [hF j]

end Terms

/-- **The discrete error of the kicked chain** with kicks of size `τ²` is of first order when
`τ |f_i(0)|² ≤ K₁` and the zero candidate is at distance at most `B` of the exact solution. -/
theorem dpi_cand_le' [NeZero N] (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : Constants n m α β₁ β₂) (hL : 0 ≤ L) (hC : PointwiseHyps G L α β₁ β₂ C)
    (hJ : JointBorel T C) (hmesh : T / N ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂)
    (hξ : MemLp ξ₀ 2 P)
    {Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hπs : Θπ.IsScheme)
    (hπ : Θπ.Follows C T) (hπ0 : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a)
    (Q : MollifiedChain 𝒢₀ D h𝒢₀ hind₀ hτ S G C ((T / N) ^ 2) ξ₀)
    (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀)
    (hK₁ : 0 ≤ K₁) (hf0 : ∀ i < N, T / N * ‖C.f (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2 ≤ K₁)
    {B : ℝ} (hB : (zeroCand _ n m).Dpi Θπ.cand ≤ B) (hτ1 : T / N ≤ 1)
    (hs : 288 * L ^ 2 * constRelOfRank G (10 * L ^ 2) T α β₁ β₂ * (T / N) ≤ 1 / 2) :
    (Q.cand hξ hξm).Dpi Θπ.cand
      ≤ 2 * (constRelOfRank G (10 * L ^ 2) T α β₁ β₂ * (1 + T ^ 2
        + 12 * S.Cv (GX G) ^ 2 * T ^ 2 + 12 * K₁ + 288 * L ^ 2 * B)) * (T / N) := by
  have hT := pos_of_div_pos_natCast hτ
  have hrel := constRelOfRank_pos (β₁ := β₁) hG hm hn (by positivity : 0 ≤ 10 * L ^ 2) hT.le
    hc.α_nonneg hc.β₂_nonneg
  have h1 := HVecCand.reliability_levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ hG hm hn hc
    (hC.nodeHyps hL hJ hT N) hJ hmesh hπs hπ hπ0 (Q.cand hξ hξm)
  have hF := Q.integral_fTerm_le' hξ hξm Θπ.cand hK₁ hf0 hτ1
  have h2 := Q.Γ.Epi_cand_le (lawFree_of_pointwiseHyps hC) Q.step hξ hξm Q.lipschitz_g Q.next
    Q.v_last Q.kick_le Q.norm_kickDefect_le (Q.aestronglyMeasurable_kickDefect hξ hξm)
    (fun j => (hF j).1) fun j => (hF j).2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hrel.le)
  have hNT : (N : ℝ) * (T / N) = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 (NeZero.ne N))
  set DD := (Q.cand hξ hξm).Dpi Θπ.cand
  set R := constRelOfRank G (10 * L ^ 2) T α β₁ β₂
  set Cv := S.Cv (GX G)
  set z := (zeroCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m).Dpi Θπ.cand
  have hD : 0 ≤ DD :=
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _).trans
      (HVecCand.sum_integral_M_sub_sq_le_Dpi (Q.cand hξ hξm) Θπ.cand)
  set t := T / N
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have e1 : ((t ^ 2) ^ 2) ≤ t := by nlinarith [sq_nonneg t, mul_nonneg hτ.le (sub_nonneg.2 hτ1)]
  have e2 : (N * t ^ 2) ^ 2 ≤ T ^ 2 * t := by
    have : (N * t ^ 2) ^ 2 = T ^ 2 * t ^ 2 := by
      rw [show (N : ℝ) * t ^ 2 = (N * t) * t by ring, hNT]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left ht2 (sq_nonneg T)
  have e3 : (N * (2 * Cv * t ^ 2)) ^ 2 ≤ 4 * Cv ^ 2 * (T ^ 2 * t) := by
    have : (N * (2 * Cv * t ^ 2)) ^ 2 = 4 * Cv ^ 2 * (N * t ^ 2) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left e2 (by positivity)
  have e4 : t * (2 * K₁ + 48 * L ^ 2 * (DD + z)) ≤ t * (2 * K₁ + 48 * L ^ 2 * (DD + B)) := by
    gcongr
  have h4 : DD ≤ R * (t * (1 + T ^ 2 + 12 * Cv ^ 2 * T ^ 2 + 12 * K₁ + 288 * L ^ 2 * B)
      + 288 * L ^ 2 * t * DD) := by
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hrel.le)
    linarith
  have h5 := mul_le_mul_of_nonneg_right hs hD
  linarith

end MollifiedChain

end APosteriori.OneStep
