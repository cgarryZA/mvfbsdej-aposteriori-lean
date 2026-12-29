/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.MollifiedChain
import APosteriori.Chain.ZeroCandidate
import APosteriori.FrozenLaw.Nodes
import APosteriori.HVecConstRel
import APosteriori.HVecEnlTheorems

/-!
# The distance of the kicked chain to the exact discrete solution

With kicks of size `τ²`, `τ = T / N`, the discrete error of the kicked chain against the exact
solution `Θπ` of the scheme is at most `C τ`: the estimator is bounded by `C τ (1 + E)` with `E` the
node energy of the chain, reliability bounds the error by the estimator, and the node energy by the
error and the node energy of `Θπ`, which the zero candidate controls.

## Main statements

* `MollifiedChain.integral_node_le` — the node energies of the chain.
* `MollifiedChain.integral_fTerm_le` — the energy of the driver terms.
* `MollifiedChain.dpi_cand_le` — the discrete error of the chain.
-/

open MeasureTheory ProbabilityTheory Filter WithLp Module MVFBSDEJ.Law MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
open scoped ENNReal

universe u v w

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.System StepConst APosteriori.FrozenLaw

/-- `E|f|² ≤ 2 E|f − g|² + 2 E|0 − g|²`. -/
theorem integral_norm_sq_le_two_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {V : Type*} [NormedAddCommGroup V] {f g : Ω → V} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, ‖f ω‖ ^ 2 ∂P ≤ 2 * ∫ ω, ‖f ω - g ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖0 - g ω‖ ^ 2 ∂P := by
  have i1 : Integrable (fun ω => ‖f ω - g ω‖ ^ 2) P := integrable_norm_sq_of_memLp (hf.sub hg)
  have i2 : Integrable (fun ω => ‖0 - g ω‖ ^ 2) P := by
    simpa only [zero_sub, norm_neg] using integrable_norm_sq_of_memLp hg
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine integral_mono (integrable_norm_sq_of_memLp hf) ((i1.const_mul 2).add (i2.const_mul 2))
    fun ω => ?_
  change ‖f ω‖ ^ 2 ≤ 2 * ‖f ω - g ω‖ ^ 2 + 2 * ‖0 - g ω‖ ^ 2
  rw [zero_sub, norm_neg]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (f ω) (g ω)) 2
  nlinarith [sq_nonneg (‖f ω - g ω‖ - ‖g ω‖)]

/-- The coefficient bounds at the origin of the nodes. -/
structure OriginBound {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
    (C : Coeffs ν n m d) (T : ℝ) (N : ℕ) (K₀ : ℝ) : Prop where
  node : ∀ i < N, ‖C.b (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2
      + ‖C.σ (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2 + ‖C.h (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2
      + ‖C.f (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2 ≤ K₀
  terminal : ‖C.g 0 (P2.dirac 0)‖ ^ 2 ≤ K₀

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T : ℝ} {N : ℕ} {hτ : 0 < T / N} {n m : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {L α β₁ β₂ β γ a r K₀ : ℝ}
  {S : StepConst (4 * L ^ 2) L T β γ a} {C : Coeffs ν n m d}
  {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}

namespace MollifiedChain

variable (Q : MollifiedChain 𝒢₀ D h𝒢₀ hind₀ hτ S G C r ξ₀) (hξ : MemLp ξ₀ 2 P)
  (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀)

include Q in
/-- The terminal function is Lipschitz with the constant of the good fields. -/
theorem lipschitz_g : LipschitzWith (Real.toNNReal (S.Cv (GX G))) fun x => C.g x (P2.dirac 0) := by
  have h := (Q.good N le_rfl).lipschitzWith
  rwa [Q.v_last] at h

/-- The chain as a bare candidate. -/
noncomputable def cand : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m :=
  Q.Γ.cand (vt := Q.vt) Q.step hξ hξm Q.lipschitz_g

theorem stepBound (i : Fin N) : ∃ K, StepBound (nodeCoeffs C T N i) (Q.y i) (Q.k i) K :=
  (Q.step i).exists_stepBound

include hξ hξm

theorem memLp_X (j : Fin (N + 1)) : MemLp (Q.Γ.X j) 2 P :=
  Q.Γ.memLp_X Q.stepBound hξ hξm j

theorem memLp_W (j : Fin (N + 1)) : MemLp (Q.Γ.W j) 2 P :=
  Q.Γ.memLp_W Q.stepBound hξ hξm j

variable (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)

/-- **The node energies of the chain** are bounded by its error against a candidate `Θ` and the
error of the zero candidate against `Θ`. -/
theorem integral_node_le :
    (∀ j, ∫ ω, ‖Q.Γ.X j ω‖ ^ 2 ∂P
      ≤ 2 * (Q.cand hξ hξm).Dpi Θ + 2 * (zeroCand _ n m).Dpi Θ) ∧
    ∀ i : Fin N, ∫ ω, ‖Q.y i (Q.Γ.X i.castSucc ω)‖ ^ 2 ∂P
        ≤ 2 * (Q.cand hξ hξm).Dpi Θ + 2 * (zeroCand _ n m).Dpi Θ ∧
      T / N * ∫ ω, ‖Q.k i (Q.Γ.X i.castSucc ω)‖ ^ 2 ∂P
        ≤ 2 * (Q.cand hξ hξm).Dpi Θ + 2 * (zeroCand _ n m).Dpi Θ := by
  set A := Q.cand hξ hξm
  set O : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m := zeroCand _ n m
  have key : ∀ {f g : Ω → ℝ}, MemLp f 2 P → MemLp g 2 P → ∫ ω, f ω ^ 2 ∂P
      ≤ 2 * ∫ ω, (f ω - g ω) ^ 2 ∂P + 2 * ∫ ω, (0 - g ω) ^ 2 ∂P := fun hf hg => by
    simpa only [Real.norm_eq_abs, sq_abs] using integral_norm_sq_le_two_mul hf hg
  refine ⟨fun j => ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [← sum_integral_sq_apply (Q.memLp_X hξ hξm j)]
    have h1 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
      key (A.memLp_X b j) (Θ.memLp_X b j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    exact h1.trans (add_le_add
      (mul_le_mul_of_nonneg_left (HVecCand.sum_integral_X_sub_sq_le_Dpi A Θ j) zero_le_two)
      (mul_le_mul_of_nonneg_left (HVecCand.sum_integral_X_sub_sq_le_Dpi O Θ j) zero_le_two))
  · obtain ⟨K, hK⟩ := Q.stepBound i
    rw [← sum_integral_sq_apply
      (memLp_comp_of_growth hK.cont_y hK.le_y (Q.memLp_X hξ hξm i.castSucc))]
    have h1 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
      key (A.memLp_Y b i.castSucc) (Θ.memLp_Y b i.castSucc)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have e : ∀ b ω, A.Y b i.castSucc ω = Q.y i (Q.Γ.X i.castSucc ω) b := fun b ω => by
      change KickedChain.yAt N Q.y _ (i.castSucc : Fin (N + 1)) _ b = _
      rw [KickedChain.yAt, if_pos (by simp), Fin.val_castSucc]
    refine le_trans (le_of_eq ?_) (h1.trans (add_le_add
      (mul_le_mul_of_nonneg_left (HVecCand.sum_integral_Y_sub_sq_le_Dpi A Θ _) zero_le_two)
      (mul_le_mul_of_nonneg_left (HVecCand.sum_integral_Y_sub_sq_le_Dpi O Θ _) zero_le_two)))
    simp only [e]
  · have e : ∫ ω, ‖Q.k i (Q.Γ.X i.castSucc ω)‖ ^ 2 ∂P = ∑ b, ∫ ω, ‖A.Z b i ω‖ ^ 2 ∂P := by
      rw [← integral_finsetSum _ fun b _ => integrable_norm_sq_of_memLp (A.memLp_Z b i)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      change _ = ∑ b, ‖integrandCoordEquiv ν (Fin m) (Fin d) (Q.k i (Q.Γ.X i.castSucc ω)) b‖ ^ 2
      rw [← PiLp.norm_sq_eq_of_L2, LinearIsometryEquiv.norm_map]
    have h1 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
      integral_norm_sq_le_two_mul (A.memLp_Z b i) (Θ.memLp_Z b i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 := HVecCand.mul_sum_integral_Z_sub_sq_le_Dpi A Θ i
    have h3 := HVecCand.mul_sum_integral_Z_sub_sq_le_Dpi O Θ i
    rw [e]
    have h4 := mul_le_mul_of_nonneg_left h1 hτ.le
    change T / N * ∑ b, ∫ ω, ‖A.Z b i ω - Θ.Z b i ω‖ ^ 2 ∂P ≤ _ at h2
    change T / N * ∑ b, ∫ ω, ‖0 - Θ.Z b i ω‖ ^ 2 ∂P ≤ _ at h3
    linarith

/-- **The energy of the driver terms** is of first order. -/
theorem integral_fTerm_le (h0 : OriginBound C T N K₀) (hτ1 : T / N ≤ 1) (j : Fin (N + 1)) :
    MemLp (Q.Γ.fTerm j) 2 P ∧ ∫ ω, ‖Q.Γ.fTerm j ω‖ ^ 2 ∂P
      ≤ T / N * (2 * K₀ + 48 * L ^ 2 * ((Q.cand hξ hξm).Dpi Θ + (zeroCand _ n m).Dpi Θ)) := by
  obtain ⟨hX, hYZ⟩ := Q.integral_node_le hξ hξm Θ
  set DB := (Q.cand hξ hξm).Dpi Θ + (zeroCand _ n m).Dpi Θ
  have hK : 0 ≤ K₀ := (sq_nonneg _).trans h0.terminal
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
    have hf0 : ‖c.f 0 0 0‖ ^ 2 ≤ K₀ := by
      have h1 := h0.node i i.isLt
      change ‖C.f (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2 ≤ K₀
      linarith [sq_nonneg ‖C.b (gridPt T N i) 0 (P2.dirac 0)‖,
        sq_nonneg ‖C.σ (gridPt T N i) 0 (P2.dirac 0)‖,
        sq_nonneg ‖C.h (gridPt T N i) 0 (P2.dirac 0)‖]
    have hle : ∀ x y k, ‖c.f x y k‖ ^ 2
        ≤ 2 * K₀ + 8 * L ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖k‖ ^ 2) := fun x y k => by
      have h1 := (Q.step i).lipSq x 0 y 0 k 0
      simp only [sub_zero] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (c.f x y k) (c.f 0 0 0)) 2
      nlinarith [sq_nonneg (‖c.f x y k - c.f 0 0 0‖ - ‖c.f 0 0 0‖),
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
    have k4 := mul_le_mul_of_nonneg_right hτ1 (by positivity : 0 ≤ 2 * K₀)
    nlinarith

omit hξ hξm in
/-- The defects of the kicks are measurable. -/
theorem aestronglyMeasurable_kickDefect (hξ : MemLp ξ₀ 2 P)
    (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀) (j : Fin N) :
    AEStronglyMeasurable (Q.Γ.kickDefect Q.v Q.vt j) P :=
  ((Q.good (j + 1) j.isLt).lipschitzWith.continuous.comp_aestronglyMeasurable
    (Q.memLp_X hξ hξm j.succ).1).sub
    (((Q.good (j + 1) j.isLt).mollify Q.φ).lipschitzWith.continuous.comp_aestronglyMeasurable
      (Q.memLp_W hξ hξm j.succ).1)

end MollifiedChain

/-! ### The discrete error of the chain -/

section Distance

/-- The bound of the node energies of the exact discrete solution. -/
noncomputable def solBound (G : Matrix (Fin m) (Fin n) ℝ) (L T α β₁ β₂ K₀ Kξ : ℝ) : ℝ :=
  constRelOfRank G (10 * L ^ 2) T α β₁ β₂ * (Kξ + (1 + 2 * T + 3 * T ^ 2) * K₀)

/-- The constant of the discrete error of the chain, with `C_v` the Lipschitz constant of the
fields. -/
noncomputable def distConst (G : Matrix (Fin m) (Fin n) ℝ) (L T α β₁ β₂ K₀ Kξ Cv : ℝ) : ℝ :=
  2 * (constRelOfRank G (10 * L ^ 2) T α β₁ β₂ * (1 + T ^ 2 + 12 * Cv ^ 2 * T ^ 2 + 12 * K₀
    + 288 * L ^ 2 * solBound G L T α β₁ β₂ K₀ Kξ))

variable [NeZero N] (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
  (hc : Constants n m α β₁ β₂) (hL : 0 ≤ L) (hC : PointwiseHyps G L α β₁ β₂ C)
  (hJ : JointBorel T C) (h0 : OriginBound C T N K₀)
  (hmesh : T / N ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂) {Kξ : ℝ}
  (hKξ : ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P ≤ Kξ) (hξ : MemLp ξ₀ 2 P)
  {Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hπs : Θπ.IsScheme)
  (hπ : Θπ.Follows C T) (hπ0 : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a)
include hG hm hn hc hL hC hJ h0 hmesh hKξ hξ hπs hπ hπ0

/-- **The zero candidate** is at bounded distance of the exact discrete solution. -/
theorem dpi_zeroCand_le :
    (zeroCand _ n m).Dpi Θπ.cand ≤ solBound G L T α β₁ β₂ K₀ Kξ := by
  have hT := pos_of_div_pos_natCast hτ
  have hrel := constRelOfRank_pos (β₁ := β₁) hG hm hn (by positivity : 0 ≤ 10 * L ^ 2) hT.le
    hc.α_nonneg hc.β₂_nonneg
  refine (HVecCand.reliability_levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ hG hm hn hc
    (hC.nodeHyps hL hJ hT N) hJ hmesh hπs hπ hπ0 _).trans (mul_le_mul_of_nonneg_left ?_ hrel.le)
  refine (Epi_zeroCand_le _ (lawFree_of_pointwiseHyps hC)
    (natCast_mul_levyL2GridDriversEnl_τ 𝒢₀ D h𝒢₀ hind₀ hτ) h0.node h0.terminal _).trans ?_
  rw [sum_integral_sq_apply hξ]
  exact add_le_add_left hKξ _

/-- **The discrete error of the kicked chain** with kicks of size `τ²` is of first order. -/
theorem MollifiedChain.dpi_cand_le (Q : MollifiedChain 𝒢₀ D h𝒢₀ hind₀ hτ S G C ((T / N) ^ 2) ξ₀)
    (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀)
    (hτ1 : T / N ≤ 1)
    (hs : 288 * L ^ 2 * constRelOfRank G (10 * L ^ 2) T α β₁ β₂ * (T / N) ≤ 1 / 2) :
    (Q.cand hξ hξm).Dpi Θπ.cand
      ≤ distConst G L T α β₁ β₂ K₀ Kξ (S.Cv (GX G)) * (T / N) := by
  have hT := pos_of_div_pos_natCast hτ
  have hB := dpi_zeroCand_le hG hm hn hc hL hC hJ h0 hmesh hKξ hξ hπs hπ hπ0
  have hrel := constRelOfRank_pos (β₁ := β₁) hG hm hn (by positivity : 0 ≤ 10 * L ^ 2) hT.le
    hc.α_nonneg hc.β₂_nonneg
  have h1 := HVecCand.reliability_levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ hG hm hn hc
    (hC.nodeHyps hL hJ hT N) hJ hmesh hπs hπ hπ0 (Q.cand hξ hξm)
  have hF := Q.integral_fTerm_le hξ hξm Θπ.cand h0 hτ1
  have h2 := Q.Γ.Epi_cand_le (lawFree_of_pointwiseHyps hC) Q.step hξ hξm Q.lipschitz_g Q.next
    Q.v_last Q.kick_le Q.norm_kickDefect_le (Q.aestronglyMeasurable_kickDefect hξ hξm)
    (fun j => (hF j).1) fun j => (hF j).2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hrel.le)
  have hNT : (N : ℝ) * (T / N) = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 (NeZero.ne N))
  unfold distConst
  set DD := (Q.cand hξ hξm).Dpi Θπ.cand
  set B := solBound G L T α β₁ β₂ K₀ Kξ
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
  have e4 : t * (2 * K₀ + 48 * L ^ 2 * (DD + z)) ≤ t * (2 * K₀ + 48 * L ^ 2 * (DD + B)) := by
    gcongr
  have h4 : DD ≤ R * (t * (1 + T ^ 2 + 12 * Cv ^ 2 * T ^ 2 + 12 * K₀ + 288 * L ^ 2 * B)
      + 288 * L ^ 2 * t * DD) := by
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hrel.le)
    linarith
  have h5 := mul_le_mul_of_nonneg_right hs hD
  linarith

end Distance

end APosteriori.OneStep
