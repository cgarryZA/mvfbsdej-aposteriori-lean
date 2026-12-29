/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.ChainEnergy
import APosteriori.Chain.NodeEnergy

/-!
# Telescoping the martingale increments of the kicked chain

The energy of the martingale of the kicked chain is the sum of the energies of its increments, and
these sum up to `C T / N` by telescoping the expected potentials of the mollified fields.

## Main statements

* `MollifiedChain.sum_integral_M_sq` — the energy of the martingale of the chain.
* `MollifiedChain.sum_integral_dM_sq_le` — the telescoping bound.
-/

open MeasureTheory ProbabilityTheory Filter WithLp Module MVFBSDEJ.Law MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
open scoped ENNReal

universe u v w

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.System StepConst APosteriori.FrozenLaw

namespace MollifiedChain

section Orthogonal

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T : ℝ} {N : ℕ} {hτ : 0 < T / N} {n m : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {L β γ a r : ℝ}
  {S : StepConst (4 * L ^ 2) L T β γ a} {C : Coeffs ν n m d}
  {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}

/-- **The energy of the martingale of the chain** is the sum of the energies of its increments. -/
theorem sum_integral_M_sq (Q : MollifiedChain 𝒢₀ D h𝒢₀ hind₀ hτ S G C r ξ₀) (hξ : MemLp ξ₀ 2 P)
    (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀) :
    ∑ b, ∫ ω, (Q.cand hξ hξm).M b (Fin.last N) ω ^ 2 ∂P
      = ∑ i : Fin N, ∫ ω, ‖Q.Γ.dM Q.vt i ω‖ ^ 2 ∂P := by
  have hl := fun i b => Q.Γ.memLp_dM_apply (vt := Q.vt) Q.step hξ hξm i b
  have hdiff : ∀ b : Fin m, IsNodeMartingaleDifference
      (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ fun i => (hl i b).toLp _ := fun b =>
    { orth := fun j A hA hAm => by
        have hle := (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient j.castSucc
        have hi := (hl j b).integrable one_le_two
        have hAi : Integrable (A * fun ω => Q.Γ.dM Q.vt j ω b) P := hA.integrable_mul (hl j b)
        have h1 := condExp_mul_of_stronglyMeasurable_left hAm hAi hi
        have h2 := Q.Γ.condExp_dM (vt := Q.vt) Q.step hξ hξm j b
        have h3 : ∫ ω, (A * fun ω => Q.Γ.dM Q.vt j ω b) ω ∂P = 0 := by
          rw [← integral_condExp hle, integral_congr_ae h1]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [h2] with ω h
          rw [Pi.mul_apply, h, Pi.zero_apply, mul_zero]
        rw [L2.inner_def, ← h3]
        refine integral_congr_ae ?_
        filter_upwards [hA.coeFn_toLp, (hl j b).coeFn_toLp] with ω h4 h5
        rw [h4, h5]
        simp [mul_comm]
      adapted := fun j => ⟨_, (PiLp.continuous_apply 2 _ b).comp_stronglyMeasurable
        (Q.Γ.stronglyMeasurable_dM (vt := Q.vt) Q.step hξ hξm j), (hl j b).coeFn_toLp⟩ }
  have hM : ∀ b, ∫ ω, (Q.cand hξ hξm).M b (Fin.last N) ω ^ 2 ∂P
      = ∑ i : Fin N, ∫ ω, Q.Γ.dM Q.vt i ω b ^ 2 ∂P := fun b => by
    have h1 := (hdiff b).norm_cum_sq (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).mono (Fin.last N)
    rw [cum_last, cum_last] at h1
    have h2 : (∑ i : Fin N, (hl i b).toLp _ : Lp ℝ 2 P)
        =ᵐ[P] fun ω => (Q.cand hξ hξm).M b (Fin.last N) ω := by
      have h3 : ∀ᵐ ω ∂P, ∀ i, (hl i b).toLp _ ω = Q.Γ.dM Q.vt i ω b :=
        ae_all_iff.2 fun i => (hl i b).coeFn_toLp
      filter_upwards [h3, Lp.coeFn_fun_finsetSum Finset.univ fun i : Fin N => (hl i b).toLp _]
        with ω h4 h5
      rw [h5]
      exact Finset.sum_congr rfl fun i _ => h4 i
    rw [← norm_sq_eq_integral_of_coeFn h2, h1]
    exact Finset.sum_congr rfl fun i _ => norm_sq_eq_integral_of_coeFn (hl i b).coeFn_toLp
  simp only [hM]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    sum_integral_sq_apply (Q.Γ.memLp_dM (vt := Q.vt) Q.step hξ hξm i)

end Orthogonal

section Telescope

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [IsFiniteMeasure ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T : ℝ} {N : ℕ} {hτ : 0 < T / N} {n m : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {L β γ a : ℝ}
  {S : StepConst (4 * L ^ 2) L T β γ a} {C : Coeffs ν n m d}
  {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}

/-- The constant of the telescoping bound, with `B` a bound of the second moments of the chain. -/
noncomputable def telConst (S : StepConst (4 * L ^ 2) L T β γ a) (G : Matrix (Fin m) (Fin n) ℝ)
    (Cg νE B : ℝ) : ℝ :=
  S.CG (GX G) * Cg * (finrank ℝ (EuclideanSpace ℝ (Fin n)) / S.cQ * (3 + 2 * B)) * (1 + T)
    + T * (S.CM G Cg νE * (1 + B))

/-- **The telescoping bound**: the energies of the martingale increments sum up to `C T / N`. -/
theorem sum_integral_dM_sq_le [NeZero N]
    (Q : MollifiedChain 𝒢₀ D h𝒢₀ hind₀ hτ S G C ((T / N) ^ 2) ξ₀) (hd : 0 < d)
    (hξ : MemLp ξ₀ 2 P)
    (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀)
    (hτ1 : T / N ≤ 1) {B Cg : ℝ} (hB : ∀ j, ∫ ω, ‖Q.Γ.X j ω‖ ^ 2 ∂P ≤ B) (hCg : 0 ≤ Cg)
    (hg : ∀ (i : Fin N) x, ‖Q.y i x‖ ^ 2 + ‖Q.k i x‖ ^ 2
      + (‖(nodeCoeffs C T N i).b x (Q.y i x) (Q.k i x)‖ ^ 2
        + ‖(nodeCoeffs C T N i).s x (Q.y i x) (Q.k i x)‖ ^ 2
        + ‖(nodeCoeffs C T N i).f x (Q.y i x) (Q.k i x)‖ ^ 2) ≤ Cg * (1 + ‖x‖ ^ 2)) :
    ∑ i : Fin N, ∫ ω, ‖Q.Γ.dM Q.vt i ω‖ ^ 2 ∂P
      ≤ telConst S G Cg (ν.real Set.univ) B * (T / N) := by
  have hT := pos_of_div_pos_natCast hτ
  have hNT : (N : ℝ) * (T / N) = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 (NeZero.ne N))
  have hcQ := S.cQ_pos
  have hB0 : 0 ≤ B := (integral_nonneg fun _ => sq_nonneg _).trans (hB 0)
  have hCG := S.CG_nonneg (G := GX G) (by positivity : (0 : ℝ) ≤ 4 * L ^ 2)
  have hCP := S.CP_nonneg (G := GX G) (by positivity : (0 : ℝ) ≤ 4 * L ^ 2) hCg
  have hCM : 0 ≤ S.CM G Cg (ν.real Set.univ) := by
    unfold StepConst.CM; positivity
  have hXl := Q.memLp_X hξ hξm
  have hWl := Q.memLp_W hξ hξm
  have ht2 : (T / N) ^ 2 ≤ 1 := by nlinarith [hτ.le]
  have hW : ∀ j, ∫ ω, ‖Q.Γ.W j ω‖ ^ 2 ∂P ≤ 2 + 2 * B := fun j => by
    have h1 : ∫ ω, ‖Q.Γ.W j ω‖ ^ 2 ∂P ≤ ∫ ω, (2 + 2 * ‖Q.Γ.X j ω‖ ^ 2) ∂P := by
      refine integral_mono (integrable_norm_sq_of_memLp (hWl j)) ((integrable_const _).add
        ((integrable_norm_sq_of_memLp (hXl j)).const_mul 2)) fun ω => ?_
      have e : Q.Γ.W j ω = Q.Γ.X j ω + Q.Γ.s j := (sub_add_cancel _ _).symm
      have h2 := norm_add_le (Q.Γ.X j ω) (Q.Γ.s j)
      have h3 := (Q.kick_le j).trans ht2
      rw [← e] at h2
      change ‖Q.Γ.W j ω‖ ^ 2 ≤ 2 + 2 * ‖Q.Γ.X j ω‖ ^ 2
      nlinarith [norm_nonneg (Q.Γ.W j ω), norm_nonneg (Q.Γ.X j ω), norm_nonneg (Q.Γ.s j),
        sq_nonneg (‖Q.Γ.X j ω‖ - 1)]
    rw [integral_add (integrable_const _) ((integrable_norm_sq_of_memLp (hXl j)).const_mul 2)] at h1
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at h1
    linarith [hB j]
  set cn := (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / S.cQ
  have hcn : 0 ≤ cn := by positivity
  set e := cn * (3 + 2 * B) with he
  have he0 : 0 ≤ e := by positivity
  -- the expected potentials
  set q : Fin (N + 1) → ℝ := fun j =>
    ∫ ω, S.potential (GX G) (mollify Q.φ (Q.v j)) (Q.Γ.W j ω) ∂P with hq
  have hgood : ∀ j : Fin (N + 1), S.IsGood (GX G) (Q.v j) := fun j =>
    Q.good j (Nat.le_of_lt_succ j.isLt)
  have hq0 : ∀ j, 0 ≤ q j := fun j => integral_nonneg fun ω =>
    S.potential_nonneg ((hgood j).mollify Q.φ) ((hgood j).differentiable_mollify Q.φ _)
  have hqe : ∀ j, q j ≤ e := fun j => by
    have hw : Integrable (fun ω => 1 + ‖Q.Γ.W j ω‖ ^ 2) P :=
      (integrable_const _).add (integrable_norm_sq_of_memLp (hWl j))
    have h1 : q j ≤ ∫ ω, cn * (1 + ‖Q.Γ.W j ω‖ ^ 2) ∂P := by
      refine integral_mono_of_nonneg (ae_of_all _ fun ω => S.potential_nonneg
        ((hgood j).mollify Q.φ) ((hgood j).differentiable_mollify Q.φ _)) (hw.const_mul cn)
        (ae_of_all _ fun ω => S.potential_le ((hgood j).mollify Q.φ)
          ((hgood j).differentiable_mollify Q.φ _))
    rw [integral_const_mul, integral_add (integrable_const _)
      (integrable_norm_sq_of_memLp (hWl j))] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hcn)
    linarith [hW j]
  have hstep : ∀ i : Fin N, ∫ ω, ‖Q.Γ.dM Q.vt i ω‖ ^ 2 ∂P
      ≤ (T / N) * (S.CG (GX G) * Cg) * (q i.succ - q i.castSucc)
        + (T / N) ^ 2 * ((T / N) * (S.CG (GX G) * Cg * e)
          + S.CM G Cg (ν.real Set.univ) * (1 + B)) := by
    intro i
    have hx : ∀ᵐ ω ∂P, DifferentiableAt ℝ (nextField (nodeCoeffs C T N i) (T / N) (Q.y i) (Q.k i))
        (Q.Γ.X i.castSucc ω) := by
      have h := Q.ae_diff i
      rwa [Q.next i] at h
    have h1 := integral_norm_stepM_sq_le 𝒢₀ D h𝒢₀ hind₀ hτ i hd (Q.good (i + 1) i.isLt) (Q.step i)
      hCg (hg i) (hXl i.castSucc)
      (Q.Γ.stronglyMeasurable_X Q.stepBound hξ hξm i.castSucc) hx
    have h2 := Q.potential_le i
    rw [Q.next i] at h2
    have e1 : ∫ ω, S.potential (GX G) (mollify Q.φ (Q.v (i + 1)))
        (stepX (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i (nodeCoeffs C T N i) (Q.y i) (Q.k i)
          (Q.Γ.X i.castSucc) ω) ∂P = q i.succ := by
      simp only [hq]
      rw [Q.Γ.W_succ]
      rfl
    have e2 : ∫ ω, S.potential (GX G) (mollify Q.φ (nextField (nodeCoeffs C T N i) (T / N) (Q.y i)
        (Q.k i))) (Q.Γ.W i.castSucc ω) ∂P = q i.castSucc := by
      simp only [hq]
      rw [Fin.val_castSucc, Q.next i]
    rw [e1] at h1
    rw [e2] at h2
    have h3 : (T / N) ^ 2 * cn * (1 + ∫ ω, ‖Q.Γ.W i.castSucc ω‖ ^ 2 ∂P) ≤ (T / N) ^ 2 * e := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hcn) (sq_nonneg (T / N))
      linarith [hW i.castSucc]
    have h4 : S.CM G Cg (ν.real Set.univ) * (1 + ∫ ω, ‖Q.Γ.X i.castSucc ω‖ ^ 2 ∂P)
        ≤ S.CM G Cg (ν.real Set.univ) * (1 + B) :=
      mul_le_mul_of_nonneg_left (by linarith [hB i.castSucc]) hCM
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (T / N))
    set A := ∫ ω, S.potential (GX G) (nextField (nodeCoeffs C T N i) (T / N) (Q.y i) (Q.k i))
      (Q.Γ.X i.castSucc ω) ∂P
    have h6 : q i.succ - A ≤ (q i.succ - q i.castSucc) + (T / N) ^ 2 * e := by linarith
    have h7 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h6 (mul_nonneg hCG hCg)) hτ.le
    refine h1.trans ((add_le_add h7 h5).trans (le_of_eq ?_))
    ring
  refine (Finset.sum_le_sum fun i _ => hstep i).trans ?_
  have h8 := cum_telescope q (Fin.last N)
  rw [cum_last] at h8
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h8, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h9 : q (Fin.last N) - q 0 ≤ e := by linarith [hq0 0, hqe (Fin.last N)]
  have h10 := mul_le_mul_of_nonneg_left h9 (mul_nonneg hτ.le (mul_nonneg hCG hCg))
  set K := S.CM G Cg (ν.real Set.univ) * (1 + B)
  set K' := S.CG (GX G) * Cg * e with hK'
  have hK0 : 0 ≤ K' := mul_nonneg (mul_nonneg hCG hCg) he0
  have h11 : (N : ℝ) * ((T / N) ^ 2 * (T / N * K' + K)) = T * (T / N) * (T / N * K' + K) := by
    linear_combination (T / N * (T / N * K' + K)) * hNT
  have h12 : T * (T / N) * (T / N * K') ≤ T * (T / N) * (1 * K') := by
    gcongr
  rw [h11]
  unfold telConst
  rw [← he, ← hK']
  linarith

end Telescope

end MollifiedChain

end APosteriori.OneStep
