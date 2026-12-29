/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.KickedChain
import APosteriori.OneStep.LevyCoeffs
import APosteriori.OneStep.MollifiedField

/-!
# The residuals of the kicked chain

The coefficients of the scheme are evaluated along the kicked chain at its own states, so the
forward residual is the sum of the kicks, and the backward residual is the sum of the defects
`v_{j+1}(X_{j+1}) − ṽ_{j+1}(W_{j+1})` and two driver terms:

`Cˣ_i = −∑_{j ≤ i} s_{j+1}`,
`Cʸ_i = ∑_{j ≤ i} (v_{j+1}(X_{j+1}) − ṽ_{j+1}(W_{j+1})) + τ f_0(X_0) − τ f_{i+1}(X_{i+1})`,

with the last driver term absent at the terminal node. The terminal residual vanishes.

## Main statements

* `KickedChain.resX_cand`, `KickedChain.resY_cand` — the residuals.
* `KickedChain.Epi_cand_le` — the estimator of the chain.
-/

open MeasureTheory ProbabilityTheory Filter WithLp Module MVFBSDEJ.Law MVFBSDEJ.WellPosedness
open scoped ENNReal

universe u v w

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.System StepConst

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E]
  {d : ℕ} {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T : ℝ} {N : ℕ} {hτ : 0 < T / N} {n m : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {Λ L T₀ β γ a : ℝ} {S : StepConst Λ L T₀ β γ a}
  {C : Coeffs ν n m d}
  {y vt v : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {k : ℕ → EuclideanSpace ℝ (Fin n) →
    WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)}
  {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}

omit [MeasurableSpace.CountablyGenerated E] [SigmaFinite ν] [IsProbabilityMeasure P] mE in
/-- `∑_b E V_b² = E|V|²`. -/
theorem sum_integral_sq_apply {ι : Type*} [Fintype ι] {V : Ω → EuclideanSpace ℝ ι}
    (hV : MemLp V 2 P) : ∑ b, ∫ ω, V ω b ^ 2 ∂P = ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  rw [← integral_finsetSum _ fun b _ => (memLp_piLp_iff.1 hV b).integrable_sq]
  simp only [EuclideanSpace.real_norm_sq_eq]

/-- `E|A + f − g|² ≤ 3 R² + 6 M` when `|A| ≤ R` and `E|f|², E|g|² ≤ M`. -/
theorem memLp_and_integral_norm_sq_le {V : Type*} [NormedAddCommGroup V] {A f g : Ω → V}
    {R M : ℝ} (hA : AEStronglyMeasurable A P) (hR : ∀ ω, ‖A ω‖ ≤ R) (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) (hfM : ∫ ω, ‖f ω‖ ^ 2 ∂P ≤ M) (hgM : ∫ ω, ‖g ω‖ ^ 2 ∂P ≤ M) :
    MemLp (fun ω => A ω + f ω - g ω) 2 P ∧
      ∫ ω, ‖A ω + f ω - g ω‖ ^ 2 ∂P ≤ 3 * R ^ 2 + 6 * M := by
  have hV : MemLp (fun ω => A ω + f ω - g ω) 2 P :=
    ((MemLp.of_bound hA R (ae_of_all _ hR)).add hf).sub hg
  refine ⟨hV, ?_⟩
  have i1 := integrable_norm_sq_of_memLp hf
  have i2 := integrable_norm_sq_of_memLp hg
  have h1 : ∫ ω, ‖A ω + f ω - g ω‖ ^ 2 ∂P
      ≤ ∫ ω, (3 * R ^ 2 + 3 * ‖f ω‖ ^ 2 + 3 * ‖g ω‖ ^ 2) ∂P := by
    refine integral_mono (integrable_norm_sq_of_memLp hV)
      (((integrable_const _).add (i1.const_mul 3)).add (i2.const_mul 3)) fun ω => ?_
    have e1 : ‖A ω + f ω - g ω‖ ≤ R + ‖f ω‖ + ‖g ω‖ :=
      (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
        (add_le_add_left (hR ω) _)) _)
    refine (pow_le_pow_left₀ (norm_nonneg _) e1 2).trans ?_
    nlinarith [sq_nonneg (R - ‖f ω‖), sq_nonneg (R - ‖g ω‖), sq_nonneg (‖f ω‖ - ‖g ω‖)]
  have j1 : Integrable (fun ω => 3 * R ^ 2 + 3 * ‖f ω‖ ^ 2) P :=
    (integrable_const _).add (i1.const_mul 3)
  rw [integral_add j1 (i2.const_mul 3), integral_add (integrable_const _) (i1.const_mul 3)] at h1
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at h1
  linarith

/-- Coefficients without law dependence. -/
structure LawFree (C : Coeffs ν n m d) : Prop where
  b : ∀ t θ μ μ', C.b t θ μ = C.b t θ μ'
  σ : ∀ t θ μ μ', C.σ t θ μ = C.σ t θ μ'
  h : ∀ t θ μ μ', C.h t θ μ = C.h t θ μ'
  f : ∀ t θ μ μ', C.f t θ μ = C.f t θ μ'
  g : ∀ x μ μ', C.g x μ = C.g x μ'

/-- The one-step coefficients of the node `t_i`. -/
noncomputable def nodeCoeffs (C : Coeffs ν n m d) (T : ℝ) (N : ℕ) (i : ℕ) :=
  ptCoeffs C (gridPt T N i) (P2.dirac 0)

namespace KickedChain

variable (Γ : KickedChain (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) (nodeCoeffs C T N) y k ξ₀)

/-- The driver term `τ f_j(X_j)` at a node before the last one, and `0` at the last node. -/
noncomputable def fTerm (j : Fin (N + 1)) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  if (j : ℕ) < N then
    (T / N) • (nodeCoeffs C T N j).f (Γ.X j ω) (y j (Γ.X j ω)) (k j (Γ.X j ω)) else 0

/-- The defect `v_{j+1}(X_{j+1}) − ṽ_{j+1}(W_{j+1})` of a kick and a mollification. -/
noncomputable def kickDefect (v vt : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (j : Fin N) (ω : Ω) : EuclideanSpace ℝ (Fin m) := v (j + 1) (Γ.X j.succ ω) - vt j (Γ.W j.succ ω)

variable (hC : LawFree C)
  (hS : ∀ i : Fin N, S.IsStep (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) (nodeCoeffs C T N i) (vt i)
    (y i) (k i)) (hξ : MemLp ξ₀ 2 P)
  (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀)
  {ρ₀ : P2 (EuclideanSpace ℝ (Fin n))} {Kg : NNReal} (hg : LipschitzWith Kg fun x => C.g x ρ₀)
  (hv : ∀ i : Fin N, v i = nextField (nodeCoeffs C T N i) (T / N) (y i) (k i))
  (hvN : v N = fun x => C.g x ρ₀)

/-- The state before the kick is the Euler step of the chain. -/
theorem W_succ_apply (j : Fin N) (ω : Ω) (b : Fin n) : Γ.W j.succ ω b
    = Γ.X j.castSucc ω b + (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).τ
        * (nodeCoeffs C T N j).b (Γ.X j.castSucc ω) (y j (Γ.X j.castSucc ω))
          (k j (Γ.X j.castSucc ω)) b
      + (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j (fun ω' =>
          integrandCoordEquiv ν (Fin n) (Fin d) ((nodeCoeffs C T N j).s (Γ.X j.castSucc ω')
            (y j (Γ.X j.castSucc ω')) (k j (Γ.X j.castSucc ω'))) b) ω := by
  rw [Γ.W_succ]
  rfl

include hC

/-- **The forward residual** is the sum of the kicks. -/
theorem resX_cand (i : Fin N) (b : Fin n) (ω : Ω) :
    (Γ.cand hS hξ hξm hg).resX C T i b ω = -(cum (fun j => Γ.s j.succ) i.succ) b := by
  have h1 : ∀ j : Fin N, (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).τ
        * (Γ.cand hS hξ hξm hg).toTuple.evalB C T j b ω
      + (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j
        ((Γ.cand hS hξ hξm hg).toTuple.evalS C T j b) ω
      = (Γ.X j.succ ω b - Γ.X j.castSucc ω b) + Γ.s j.succ b := fun j => by
    have e1 : (Γ.cand hS hξ hξm hg).toTuple.evalB C T j b ω
        = (nodeCoeffs C T N j).b (Γ.X j.castSucc ω) (y j (Γ.X j.castSucc ω))
          (k j (Γ.X j.castSucc ω)) b := by
      rw [HVecTuple.evalB, nodeState_cand, hC.b _ _ _ (P2.dirac 0)]
      rfl
    have e2 : (Γ.cand hS hξ hξm hg).toTuple.evalS C T j b = fun ω' =>
        integrandCoordEquiv ν (Fin n) (Fin d) ((nodeCoeffs C T N j).s (Γ.X j.castSucc ω')
          (y j (Γ.X j.castSucc ω')) (k j (Γ.X j.castSucc ω'))) b := by
      funext ω'
      rw [HVecTuple.evalS, nodeState_cand, hC.σ _ _ _ (P2.dirac 0), hC.h _ _ _ (P2.dirac 0)]
      rfl
    have h2 := Γ.W_succ_apply j ω b
    have h3 : Γ.X j.succ ω b = Γ.W j.succ ω b - Γ.s j.succ b := rfl
    rw [e1, e2, h3, h2]
    ring
  have h2 : cum (fun j => Γ.s j.succ b) i.succ = (cum (fun j => Γ.s j.succ) i.succ) b := by
    simp only [cum, WithLp.ofLp_sum, Finset.sum_apply]
  rw [HVecCand.resX]
  simp only [h1]
  rw [cum_add, cum_telescope (fun j => Γ.X j ω b), h2]
  change Γ.X i.succ ω b - Γ.X 0 ω b - _ = _
  ring

include hv hvN

/-- **The backward residual**: the defects of the kicks and two driver terms. -/
theorem resY_cand (i : Fin N) (b : Fin m) (ω : Ω) :
    (Γ.cand hS hξ hξm hg).resY C T i b ω
      = (cum (fun j => Γ.kickDefect v vt j ω) i.succ + Γ.fTerm 0 ω - Γ.fTerm i.succ ω) b := by
  have hY : ∀ j : Fin (N + 1), yAt N y (fun x => C.g x ρ₀) j (Γ.X j ω)
      = v j (Γ.X j ω) - Γ.fTerm j ω := fun j => by
    unfold yAt fTerm
    split_ifs with hj
    · rw [hv ⟨j, hj⟩]
      exact (add_sub_cancel_right _ _).symm
    · have hjN : (j : ℕ) = N := by omega
      rw [hjN, hvN, sub_zero]
  have h1 : ∀ j : Fin N, (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).τ
        * (Γ.cand hS hξ hξm hg).toTuple.evalF C T j b ω
      - (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j ((Γ.cand hS hξ hξm hg).Z b j) ω
      = Γ.dM vt j ω b + (Γ.kickDefect v vt j ω b
        - (v j.succ (Γ.X j.succ ω) b - v j.castSucc (Γ.X j.castSucc ω) b)) := fun j => by
    have e1 : (Γ.cand hS hξ hξm hg).toTuple.evalF C T j b ω
        = (nodeCoeffs C T N j).f (Γ.X j.castSucc ω) (y j (Γ.X j.castSucc ω))
          (k j (Γ.X j.castSucc ω)) b := by
      rw [HVecTuple.evalF, nodeState_cand, hC.f _ _ _ (P2.dirac 0)]
      rfl
    have e2 : Γ.dM vt j ω b = vt j (Γ.W j.succ ω) b - y j (Γ.X j.castSucc ω) b
        - (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j ((Γ.cand hS hξ hξm hg).Z b j) ω := by
      rw [Γ.W_succ]
      rfl
    have e3 : v j.castSucc (Γ.X j.castSucc ω) b = y j (Γ.X j.castSucc ω) b
        + (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).τ
          * (nodeCoeffs C T N j).f (Γ.X j.castSucc ω) (y j (Γ.X j.castSucc ω))
            (k j (Γ.X j.castSucc ω)) b := by
      rw [Fin.val_castSucc, hv j]
      rfl
    have e4 : Γ.kickDefect v vt j ω b = v j.succ (Γ.X j.succ ω) b - vt j (Γ.W j.succ ω) b := rfl
    rw [e1, e2, e3, e4]
    ring
  have h2 : cum (fun j => Γ.kickDefect v vt j ω b) i.succ
      = (cum (fun j => Γ.kickDefect v vt j ω) i.succ) b := by
    simp only [cum, WithLp.ofLp_sum, Finset.sum_apply]
  rw [HVecCand.resY]
  simp only [h1]
  rw [cum_add, cum_sub, cum_telescope (fun j => v j (Γ.X j ω) b), h2]
  have h3 : (Γ.cand hS hξ hξm hg).Y b i.succ ω
      = v i.succ (Γ.X i.succ ω) b - Γ.fTerm i.succ ω b := congrArg (fun x => x b) (hY i.succ)
  have h4 : (Γ.cand hS hξ hξm hg).Y b 0 ω
      = v ((0 : Fin (N + 1)) : ℕ) (Γ.X 0 ω) b - Γ.fTerm 0 ω b := congrArg (fun x => x b) (hY 0)
  have h5 : (Γ.cand hS hξ hξm hg).M b i.succ ω = cum (fun j => Γ.dM vt j ω b) i.succ := rfl
  rw [h3, h4, h5]
  simp only [PiLp.add_apply, PiLp.sub_apply]
  ring

/-- **The estimator of the kicked chain** for kicks bounded by `r`, defects bounded by `r'` and
driver terms of energy at most `M`. -/
theorem Epi_cand_le [NeZero N] {r r' M : ℝ} (hr : ∀ j, ‖Γ.s j‖ ≤ r)
    (hr' : ∀ j ω, ‖Γ.kickDefect v vt j ω‖ ≤ r')
    (hkm : ∀ j, AEStronglyMeasurable (Γ.kickDefect v vt j) P)
    (hF : ∀ j, MemLp (Γ.fTerm j) 2 P) (hM : ∀ j, ∫ ω, ‖Γ.fTerm j ω‖ ^ 2 ∂P ≤ M) :
    (Γ.cand hS hξ hξm hg).Epi C T (fun b ω => ξ₀ ω b)
      ≤ r ^ 2 + (N * r) ^ 2 + (3 * (N * r') ^ 2 + 6 * M) := by
  have hcum : ∀ {W : Type} [NormedAddCommGroup W] (F : Fin N → W) (R : ℝ) (i : Fin N), 0 ≤ R →
      (∀ j, ‖F j‖ ≤ R) → ‖cum F i.succ‖ ≤ N * R := fun F R i hR hF => by
    unfold cum
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hF _).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 i.isLt) hR
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  have hr0' : 0 ≤ r' := (norm_nonneg _).trans (hr' ⟨0, NeZero.pos N⟩ ω₀)
  have hM0 : 0 ≤ M := (integral_nonneg fun _ => sq_nonneg _).trans (hM 0)
  have h1 : ∑ b, ∫ ω, ((Γ.cand hS hξ hξm hg).X b 0 ω - ξ₀ ω b) ^ 2 ∂P ≤ r ^ 2 := by
    have e : ∀ b ω, (Γ.cand hS hξ hξm hg).X b 0 ω - ξ₀ ω b = -(Γ.s 0 b) := fun b ω => by
      change (Γ.W 0 ω - Γ.s 0) b - ξ₀ ω b = _
      rw [Γ.W_zero, PiLp.sub_apply]
      ring
    simp only [e, neg_sq, integral_const, probReal_univ, one_smul]
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hr 0) 2
  have h2 : ∑ b, ∫ ω, ((Γ.cand hS hξ hξm hg).Y b (Fin.last N) ω
      - (Γ.cand hS hξ hξm hg).toTuple.evalG C b ω) ^ 2 ∂P = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    have e : ∀ ω, (Γ.cand hS hξ hξm hg).Y b (Fin.last N) ω
        - (Γ.cand hS hξ hξm hg).toTuple.evalG C b ω = 0 := fun ω => by
      rw [HVecTuple.evalG, xAt_cand, hC.g _ _ ρ₀]
      change yAt N y (fun x => C.g x ρ₀) (Fin.last N) _ b - _ = 0
      rw [yAt, if_neg (by simp), sub_self]
    simp [e]
  have h3 : ∀ i, ∑ b, ∫ ω, (Γ.cand hS hξ hξm hg).resX C T i b ω ^ 2 ∂P ≤ (N * r) ^ 2 := by
    intro i
    simp only [Γ.resX_cand hC hS hξ hξm hg, neg_sq, integral_const, probReal_univ, one_smul]
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcum _ r i hr0 fun j => hr _) 2
  have h4 : ∀ i, ∑ b, ∫ ω, (Γ.cand hS hξ hξm hg).resY C T i b ω ^ 2 ∂P
      ≤ 3 * (N * r') ^ 2 + 6 * M := by
    intro i
    obtain ⟨h5, h6⟩ := memLp_and_integral_norm_sq_le (P := P)
      (A := fun ω => cum (fun j => Γ.kickDefect v vt j ω) i.succ)
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ => hkm _)
      (fun ω => hcum _ r' i hr0' fun j => hr' j ω) (hF 0) (hF i.succ) (hM 0) (hM i.succ)
    simp only [Γ.resY_cand hC hS hξ hξm hg hv hvN]
    rw [sum_integral_sq_apply h5]
    exact h6
  unfold HVecCand.Epi
  rw [h2]
  have h5 := Finset.sup'_le Finset.univ_nonempty _ fun i _ => h3 i
  have h6 := Finset.sup'_le Finset.univ_nonempty _ fun i _ => h4 i
  linarith

end KickedChain

end APosteriori.OneStep
