/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.NodeStep
import APosteriori.HVecBare

/-!
# The kicked chain

Along the grid the chain starts from `W_0 = ξ₀`, moves each `W_j` by a deterministic kick to
`X_j = W_j − s_j`, and takes the step from `X_i` to `W_{i+1}`; the last kick is zero. With
`Y_i = y_i(X_i)`, `Z_i = k_i(X_i)` and the sums `M` of the martingale increments of the steps it is
a bare candidate of the discrete scheme.

## Main definitions

* `KickedChain` — the chain; `KickedChain.X` its kicked states.
* `KickedChain.dM` — the martingale increments.
* `KickedChain.cand` — the candidate.

## Main statements

* `KickedChain.exists_of_kicks` — the chain with kicks depending on the unkicked states.
* `KickedChain.memLp_W`, `KickedChain.stronglyMeasurable_W` — integrability and adaptedness.
-/

open MeasureTheory ProbabilityTheory Filter WithLp Module
open scoped ENNReal

universe u v w

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.System StepConst

section Chain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Type*} [MeasurableSpace E]
  {ν : Measure E} {N d n m : ℕ} (𝒟 : HGridDrivers P N (LevyL2Integrand d ν))
  (c : ℕ → PtCoeffs (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
    (WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
    (WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)))
  (y : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (k : ℕ → EuclideanSpace ℝ (Fin n) →
    WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν))
  (ξ₀ : Ω → EuclideanSpace ℝ (Fin n))

/-- The chain with deterministic kicks: `W_0 = ξ₀` and `W_{i+1}` is the state after the step from
`W_i − s_i`; the last kick is zero. -/
structure KickedChain where
  /-- The states before the kick. -/
  W : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin n)
  /-- The kicks. -/
  s : Fin (N + 1) → EuclideanSpace ℝ (Fin n)
  W_zero : W 0 = ξ₀
  W_succ : ∀ i : Fin N, W i.succ
    = stepX 𝒟 i (c i) (y i) (k i) fun ω => W i.castSucc ω - s i.castSucc
  s_last : s (Fin.last N) = 0

namespace KickedChain

/-- For kicks prescribed as functions of the state before the kick there is a chain. -/
theorem exists_of_kicks
    (sh : Fin (N + 1) → (Ω → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (h0 : ∀ U, sh (Fin.last N) U = 0) :
    ∃ Γ : KickedChain 𝒟 c y k ξ₀, ∀ j, Γ.s j = sh j (Γ.W j) := by
  set W : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin n) :=
    Fin.induction (motive := fun _ => Ω → EuclideanSpace ℝ (Fin n)) ξ₀ fun i U =>
      stepX 𝒟 i (c i) (y i) (k i) fun ω => U ω - sh i.castSucc U with hW
  exact ⟨⟨W, fun j => sh j (W j), Fin.induction_zero _ _, fun i => Fin.induction_succ _ _ i,
    h0 _⟩, fun j => rfl⟩

variable {𝒟 c y k ξ₀} (Γ : KickedChain 𝒟 c y k ξ₀)

/-- The kicked state `X_j = W_j − s_j`. -/
def X (j : Fin (N + 1)) (ω : Ω) : EuclideanSpace ℝ (Fin n) := Γ.W j ω - Γ.s j

variable [IsProbabilityMeasure P] (hc : ∀ i : Fin N, ∃ K, StepBound (c i) (y i) (k i) K)
  (hξ : MemLp ξ₀ 2 P) (hξm : StronglyMeasurable[𝒟.ℱ 0] ξ₀)
include hc hξ hξm

theorem memLp_stronglyMeasurable_W (j : Fin (N + 1)) :
    MemLp (Γ.W j) 2 P ∧ StronglyMeasurable[𝒟.ℱ j] (Γ.W j) := by
  induction j using Fin.induction with
  | zero => rw [Γ.W_zero]; exact ⟨hξ, hξm⟩
  | succ i ih =>
    obtain ⟨K, hK⟩ := hc i
    have h1 := ih.1.sub (memLp_const (Γ.s i.castSucc))
    have h2 := ih.2.sub (stronglyMeasurable_const (b := Γ.s i.castSucc))
    rw [Γ.W_succ]
    exact ⟨memLp_stepX hK h1 h2, stronglyMeasurable_stepX hK h1 h2⟩

theorem memLp_W (j : Fin (N + 1)) : MemLp (Γ.W j) 2 P :=
  (Γ.memLp_stronglyMeasurable_W hc hξ hξm j).1

theorem stronglyMeasurable_W (j : Fin (N + 1)) : StronglyMeasurable[𝒟.ℱ j] (Γ.W j) :=
  (Γ.memLp_stronglyMeasurable_W hc hξ hξm j).2

theorem memLp_X (j : Fin (N + 1)) : MemLp (Γ.X j) 2 P :=
  (Γ.memLp_W hc hξ hξm j).sub (memLp_const _)

theorem stronglyMeasurable_X (j : Fin (N + 1)) : StronglyMeasurable[𝒟.ℱ j] (Γ.X j) :=
  (Γ.stronglyMeasurable_W hc hξ hξm j).sub stronglyMeasurable_const

end KickedChain

end Chain

/-! ### The candidate -/

section Levy

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {d : ℕ} {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {τ : ℝ} {hτ : 0 < τ} {N : ℕ} {n m : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {Λ L T₀ β γ a : ℝ} {S : StepConst Λ L T₀ β γ a}
  {c : ℕ → PtCoeffs (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
    (WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
    (WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν))}
  {y vt : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {k : ℕ → EuclideanSpace ℝ (Fin n) →
    WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)}
  {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}

namespace KickedChain

variable (Γ : KickedChain (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c y k ξ₀)

/-- The martingale increment `v_{i+1}(W_{i+1}) − y_i(X_i) − N_Y k_i(X_i)` of the cell `i`. -/
noncomputable def dM (vt : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (i : Fin N) :
    Ω → EuclideanSpace ℝ (Fin m) :=
  stepM (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i (c i) (y i) (k i) (vt i) (Γ.X i.castSucc)

/-- The backward field at a node: `y_j` before the last node and `g` at the last node. -/
noncomputable def yAt (N : ℕ) (y : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := if j < N then y j else g

variable (hS : ∀ i : Fin N, S.IsStep (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i) (c i) (vt i) (y i)
  (k i)) (hξ : MemLp ξ₀ 2 P)
  (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀)

section Increments
include hS hξ hξm

theorem memLp_dM (i : Fin N) : MemLp (Γ.dM vt i) 2 P := by
  obtain ⟨K, hK⟩ := (hS i).exists_stepBound
  have hc := fun i => (hS i).exists_stepBound
  exact memLp_stepM hK (Γ.memLp_X hc hξ hξm _) (Γ.stronglyMeasurable_X hc hξ hξm _)
    (hS i).good.lipschitzWith

theorem stronglyMeasurable_dM (i : Fin N) : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀
    hτ N).ℱ i.succ] (Γ.dM vt i) := by
  obtain ⟨K, hK⟩ := (hS i).exists_stepBound
  have hc := fun i => (hS i).exists_stepBound
  exact stronglyMeasurable_stepM hK (Γ.memLp_X hc hξ hξm _) (Γ.stronglyMeasurable_X hc hξ hξm _)
    (hS i).good.lipschitzWith

theorem memLp_dM_apply (i : Fin N) (b : Fin m) : MemLp (fun ω => Γ.dM vt i ω b) 2 P :=
  memLp_piLp_iff.1 (Γ.memLp_dM hS hξ hξm i) b

/-- The increments are centred given the past. -/
theorem condExp_dM (i : Fin N) (b : Fin m) :
    P[fun ω => Γ.dM vt i ω b | (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc]
      =ᵐ[P] 0 := by
  have hc := fun i => (hS i).exists_stepBound
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _)
    ((Γ.memLp_dM_apply hS hξ hξm i b).integrable one_le_two)
    (fun _ _ _ => integrableOn_zero) (fun B hB _ => ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  rw [dM, setIntegral_stepM 𝒢₀ D h𝒢₀ hind₀ hτ i (hS i) (Γ.memLp_X hc hξ hξm _)
    (Γ.stronglyMeasurable_X hc hξ hξm _) b hB]
  simp

/-- The increments are orthogonal to the increments of the driver. -/
theorem inner_step_I_dM (i : Fin N) (b : Fin m) (U : lpMeas (LevyL2Integrand d ν) ℝ
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc) 2 P) :
    inner ℝ (((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).I U)
      ((Γ.memLp_dM_apply hS hξ hξm i b).toLp _) = 0 :=
  have hc := fun i => (hS i).exists_stepBound
  inner_step_I_stepM 𝒢₀ D h𝒢₀ hind₀ hτ i (hS i) (Γ.memLp_X hc hξ hξm _)
    (Γ.stronglyMeasurable_X hc hξ hξm _) b _ U

end Increments

/-- **The kicked chain as a bare candidate**: `(X, y(X), k(X), M)` with `M` the sum of the
martingale increments, and `g(X_N)` at the last node. -/
noncomputable def cand {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {Kg : NNReal}
    (hg : LipschitzWith Kg g) :
    HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m :=
  have hc : ∀ i : Fin N, ∃ K, StepBound (c i) (y i) (k i) K := fun i => (hS i).exists_stepBound
  have hX := Γ.memLp_X hc hξ hξm
  have hXm := Γ.stronglyMeasurable_X hc hξ hξm
  have hY : ∀ j : Fin (N + 1), MemLp (fun ω => yAt N y g j (Γ.X j ω)) 2 P ∧
      StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ j]
        fun ω => yAt N y g j (Γ.X j ω) := fun j => by
    unfold yAt
    split_ifs with hj
    · obtain ⟨K, hK⟩ := hc ⟨j, hj⟩
      exact ⟨memLp_comp_of_growth hK.cont_y hK.le_y (hX j),
        hK.cont_y.comp_stronglyMeasurable (hXm j)⟩
    · refine ⟨(memLp_comp_of_lipschitz hg ((hX j).toLp _)).ae_eq ?_,
        hg.continuous.comp_stronglyMeasurable (hXm j)⟩
      filter_upwards [(hX j).coeFn_toLp] with ω h
      rw [h]
  have hZ : ∀ i : Fin N, MemLp (fun ω => k i (Γ.X i.castSucc ω)) 2 P ∧
      StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc]
        fun ω => k i (Γ.X i.castSucc ω) := fun i => by
    obtain ⟨K, hK⟩ := hc i
    exact ⟨memLp_comp_of_growth hK.cont_k hK.le_k (hX _), hK.cont_k.comp_stronglyMeasurable (hXm _)⟩
  have hdiff : ∀ (b : Fin m) (i : Fin N) (ω : Ω), cum (fun i => Γ.dM vt i ω b) i.succ
      - cum (fun i => Γ.dM vt i ω b) i.castSucc = Γ.dM vt i ω b := fun b i ω => by
    rw [cum_succ, add_sub_cancel_left]
  have hMl : ∀ (b : Fin m) (j : Fin (N + 1)),
      MemLp (fun ω => cum (fun i => Γ.dM vt i ω b) j) 2 P := fun b j =>
    memLp_finsetSum _ fun i _ => Γ.memLp_dM_apply hS hξ hξm _ b
  { X := fun a j ω => Γ.X j ω a
    Y := fun b j ω => yAt N y g j (Γ.X j ω) b
    Z := fun b i ω => integrandCoordEquiv ν (Fin m) (Fin d) (k i (Γ.X i.castSucc ω)) b
    M := fun b j ω => cum (fun i => Γ.dM vt i ω b) j
    memLp_X := fun a j => memLp_piLp_iff.1 (hX j) a
    adapted_X := fun a j => (PiLp.continuous_apply 2 _ a).comp_stronglyMeasurable (hXm j)
    memLp_Y := fun b j => memLp_piLp_iff.1 (hY j).1 b
    adapted_Y := fun b j => (PiLp.continuous_apply 2 _ b).comp_stronglyMeasurable (hY j).2
    memLp_Z := fun b i => memLp_integrandCoord (hZ i).1 b
    adapted_Z := fun b i => stronglyMeasurable_integrandCoord (hZ i).2 b
    memLp_M := hMl
    adapted_M := fun b j => by
      refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
      exact (PiLp.continuous_apply 2 _ b).comp_stronglyMeasurable
        ((Γ.stronglyMeasurable_dM hS hξ hξm _).mono
          ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).mono (Fin.le_def.2 i.isLt)))
    M_zero := fun b => ae_of_all _ fun ω => by simp
    M_mart := fun b i => by
      simp only [hdiff]
      exact Γ.condExp_dM hS hξ hξm i b
    M_orth := fun b i U => by
      rw [← MemLp.toLp_sub]
      refine Eq.trans ?_ (Γ.inner_step_I_dM hS hξ hξm i b U)
      congr 1
      exact MemLp.toLp_congr _ _ (ae_of_all _ fun ω => hdiff b i ω) }

variable {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {Kg : NNReal}
  (hg : LipschitzWith Kg g)

theorem xAt_cand (j : Fin (N + 1)) (ω : Ω) :
    (Γ.cand hS hξ hξm hg).toTuple.xAt j ω = Γ.X j ω := rfl

theorem yAt_cand (j : Fin (N + 1)) (ω : Ω) :
    (Γ.cand hS hξ hξm hg).toTuple.yAt j ω = yAt N y g j (Γ.X j ω) := rfl

theorem zuAt_cand (i : Fin N) (ω : Ω) :
    (Γ.cand hS hξ hξm hg).toTuple.zuAt i ω = k i (Γ.X i.castSucc ω) :=
  (integrandCoordEquiv ν (Fin m) (Fin d)).symm_apply_apply _

theorem nodeState_cand (i : Fin N) (ω : Ω) :
    (Γ.cand hS hξ hξm hg).toTuple.nodeState i ω = (Γ.X i.castSucc ω, y i (Γ.X i.castSucc ω),
      (k i (Γ.X i.castSucc ω)).fst, (k i (Γ.X i.castSucc ω)).snd) := by
  rw [HVecTuple.nodeState, zuAt_cand, yAt_cand, xAt_cand, yAt, if_pos (by simp)]
  rfl

end KickedChain

end Levy

end APosteriori.OneStep
