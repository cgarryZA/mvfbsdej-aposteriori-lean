/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridVectorSources
import APosteriori.CoupledFBSDEJ.HGridExistence

/-!
# The state space of the vector continuation

Let `H` be a real inner product space, with an `L²` increment step `Iᵢ` at each node. The
continuation step of Lemma A.2 is a Banach fixed point on the discrete state space: at every node
the forward state `Xₖ ∈ L²(ℱₖ; ℝⁿ)` and the backward value `Yₖ ∈ L²(ℱₖ; ℝᵐ)`, at every step the
integrands `Zᵢ ∈ L²(ℱᵢ; H)^m`, with the norm of `𝒮_π` without its martingale channel,

`‖σ‖² = max_k E|Xₖ|² + max_k E|Yₖ|² + ∑ᵢ τ ∑_c E‖Z_{c,i}‖²`.

It is realised as an `L²` product of the three channels: the sup over the nodes of the `L²` product
over the coordinates for `X` and `Y`, and the `L²` product over the steps and the coordinates of
`√τ Z` for the integrands; it is complete when `H` is. A state is read as a vector tuple with no
martingale part and no coefficient values, and a vector tuple as a state. The distance of the
states of two vector tuples is bounded by their stability left-hand side,
`dist² ≤ max E|δXₖ|² + max E|δYₖ|² + ∑ᵢ τ ∑_c E‖δZ_{c,i}‖²`, and for the tuples read from two states
the error energies are bounded by the distance: `E|δXₖ|², E|δYₖ|²` by the squared distance of the
channel, and `∑ᵢ τ ∑_c E‖δZ_{c,i}‖²` equals the squared distance of the integrand channel.

## Main definitions

* `HVecTuple.StateAEEq` — two vector tuples with almost everywhere equal states.
* `HVecStateSpace`, `HVecTuple.stateTuple`, `HVecTuple.stateOf` — the state space, a state as a
  vector tuple and a vector tuple as a state.

## Main statements

* `HVecPert.data_add_sub` — the data of the difference of two sources with a common part.
* `HVecTuple.eX_stateTuple_le`, `HVecTuple.eY_stateTuple_le`, `HVecTuple.SZU_stateTuple` — the
  error energies of the tuples read from two states.
* `HVecTuple.sum_errNode_stateTuple_le` — `∑ᵢ τ E|δΘᵢ|² ≤ T (‖δX‖² + ‖δY‖²) + ‖δZ‖²`.
* `HVecTuple.dist_stateOf_sq_le` — the distance of the states of two vector tuples.
* `HVecTuple.stateAEEq_of_stateOf_eq` — a tuple whose state is `σ` has the state of the tuple read
  from `σ`, almost everywhere.
-/

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep WithLp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-! ### States almost everywhere and sources with a common part -/

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ}

/-- Two vector tuples with almost everywhere equal states: the forward and backward components at
every node and the integrands at every step, on every coordinate. -/
structure StateAEEq (Θ Θ' : HVecTuple D n m) : Prop where
  X : ∀ a k, (Θ.fwd a).X k =ᵐ[μ] (Θ'.fwd a).X k
  Y : ∀ c k, (Θ.bwd c).Y k =ᵐ[μ] (Θ'.bwd c).Y k
  Z : ∀ c i, (Θ.bwd c).Z i =ᵐ[μ] (Θ'.bwd c).Z i

end HVecTuple

namespace HVecPert
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ}

/-- The data `E|ζ|² + P` of the difference of two sources with a common part `s` is that of the
difference of the other parts. -/
theorem data_add_sub (s p q : HVecPert D n m) :
    ((s + q) - (s + p)).pζ + ((s + q) - (s + p)).normSq = (q - p).pζ + (q - p).normSq := by
  have hχ : ∀ a i, ‖(((s + q) - (s + p)).fwdPert a).χv i‖ = ‖((q - p).fwdPert a).χv i‖ :=
    fun a i => congrArg norm (MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun ω => by
      change (s.fwd a).χ i ω + (q.fwd a).χ i ω - ((s.fwd a).χ i ω + (p.fwd a).χ i ω)
        = (q.fwd a).χ i ω - (p.fwd a).χ i ω
      ring))
  have hφ : ∀ c i, ‖(((s + q) - (s + p)).bwdPert c).φv i‖ = ‖((q - p).bwdPert c).φv i‖ :=
    fun c i => congrArg norm (MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun ω => by
      change (s.bwd c).φ i ω + (q.bwd c).φ i ω - ((s.bwd c).φ i ω + (p.bwd c).φ i ω)
        = (q.bwd c).φ i ω - (p.bwd c).φ i ω
      ring))
  have hζ : ∀ c, ‖(((s + q) - (s + p)).bwdPert c).ζv‖ = ‖((q - p).bwdPert c).ζv‖ :=
    fun c => congrArg norm (MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun ω => by
      change (s.bwd c).ζ ω + (q.bwd c).ζ ω - ((s.bwd c).ζ ω + (p.bwd c).ζ ω)
        = (q.bwd c).ζ ω - (p.bwd c).ζ ω
      ring))
  have hγ : ∀ a i, (((s + q) - (s + p)).fwdPert a).eγ i = ((q - p).fwdPert a).eγ i :=
    fun a i => integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      change ‖(s.fwd a).γ i ω + (q.fwd a).γ i ω - ((s.fwd a).γ i ω + (p.fwd a).γ i ω)‖ ^ 2
        = ‖(q.fwd a).γ i ω - (p.fwd a).γ i ω‖ ^ 2
      rw [add_sub_add_left_eq_sub])
  unfold pζ normSq pnode pχ pγ pφ
  simp only [hχ, hφ, hζ, hγ]

end HVecPert

/-! ### The state space -/

section StateSpace

variable (D : HGridDrivers μ N H) (n m : ℕ)

/-- The state space of the vector continuation: the forward states and the backward values at
every node, in `L²(ℱₖ)` on every coordinate with the sup over the nodes of the `L²` product over
the coordinates, and the integrands at every step scaled by `√τ`, with the `L²` product over the
steps and the coordinates; the three channels are combined in `L²`. -/
abbrev HVecStateSpace : Type _ :=
  WithLp 2 ((∀ k : Fin (N + 1), PiLp 2 fun _ : Fin n => lpMeas ℝ ℝ (D.ℱ k) 2 μ) ×
    WithLp 2 ((∀ k : Fin (N + 1), PiLp 2 fun _ : Fin m => lpMeas ℝ ℝ (D.ℱ k) 2 μ) ×
      PiLp 2 fun i : Fin N => PiLp 2 fun _ : Fin m => lpMeas H ℝ (D.ℱ i.castSucc) 2 μ))

variable {n m}

/-- A state as a vector tuple: strongly measurable representatives of the forward and backward
components and of the integrands `τ^{-1/2} (√τ Z)`, no martingale part and no coefficient
values. -/
noncomputable def HVecTuple.stateTuple (σ : HVecStateSpace D n m) : HVecTuple D n m where
  fwd a :=
    ⟨fun k => (lpMeas.aestronglyMeasurable (σ.fst k a)).mk _, fun _ _ => 0, fun _ _ => 0,
      fun k => (Lp.memLp _).ae_eq (lpMeas.aestronglyMeasurable (σ.fst k a)).ae_eq_mk,
      fun k => (lpMeas.aestronglyMeasurable (σ.fst k a)).stronglyMeasurable_mk,
      fun _ => MemLp.zero, fun _ => stronglyMeasurable_const, fun _ => MemLp.zero,
      fun _ => stronglyMeasurable_const⟩
  bwd c :=
    { Y := fun k => (lpMeas.aestronglyMeasurable (σ.snd.fst k c)).mk _
      Z := fun i ω => (Real.sqrt D.τ)⁻¹ • (lpMeas.aestronglyMeasurable (σ.snd.snd i c)).mk _ ω
      M := fun _ _ => 0
      f := fun _ _ => 0
      g := fun _ => 0
      memLp_Y := fun k => (Lp.memLp _).ae_eq (lpMeas.aestronglyMeasurable (σ.snd.fst k c)).ae_eq_mk
      adapted_Y := fun k => (lpMeas.aestronglyMeasurable (σ.snd.fst k c)).stronglyMeasurable_mk
      memLp_Z := fun i => ((Lp.memLp _).ae_eq
        (lpMeas.aestronglyMeasurable (σ.snd.snd i c)).ae_eq_mk).const_smul _
      adapted_Z := fun i =>
        (lpMeas.aestronglyMeasurable (σ.snd.snd i c)).stronglyMeasurable_mk.const_smul _
      memLp_M := fun _ => MemLp.zero
      adapted_M := fun _ => stronglyMeasurable_const
      memLp_f := fun _ => MemLp.zero
      adapted_f := fun _ => stronglyMeasurable_const
      memLp_g := MemLp.zero
      adapted_g := stronglyMeasurable_const
      M_zero := Filter.EventuallyEq.rfl
      M_mart := fun _ => by
        have h : (fun _ : Ω => (0 : ℝ) - 0) = (0 : Ω → ℝ) := by funext; simp
        rw [h, condExp_zero]
      M_orth := fun _ _ => by simp }

/-- The state of a vector tuple: its forward and backward components as elements of `L²(ℱₖ)`, and
its integrands scaled by `√τ` as elements of `L²(ℱᵢ; H)`. -/
noncomputable def HVecTuple.stateOf (Θ : HVecTuple D n m) : HVecStateSpace D n m :=
  toLp 2 (fun k => toLp 2 fun a => toLpMeas _ ((Θ.fwd a).memLp_X k) ((Θ.fwd a).adapted_X k),
    toLp 2 (fun k => toLp 2 fun c => toLpMeas _ ((Θ.bwd c).memLp_Y k) ((Θ.bwd c).adapted_Y k),
      toLp 2 fun i => toLp 2 fun c => Real.sqrt D.τ • (Θ.bwd c).Zv i))

end StateSpace

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ}

/-! ### The tuples read from states -/

section StateTuple

variable (σ σ' : HVecStateSpace D n m)

theorem stateTuple_Xv (a : Fin n) (k : Fin (N + 1)) :
    ((stateTuple D σ).fwdTuple a).Xv k = (σ.fst k a : Lp ℝ 2 μ) := by
  dsimp only [HGridTuple.Xv, fwdTuple, HGridTuple.ofHalves, stateTuple]
  rw [MemLp.toLp_congr _ (Lp.memLp _) (lpMeas.aestronglyMeasurable (σ.fst k a)).ae_eq_mk.symm,
    Lp.toLp_coeFn]

theorem stateTuple_Yv (c : Fin m) (k : Fin (N + 1)) :
    ((stateTuple D σ).bwdTuple c).Yv k = (σ.snd.fst k c : Lp ℝ 2 μ) := by
  dsimp only [HGridTuple.Yv, bwdTuple, HGridTuple.ofHalves, stateTuple]
  rw [MemLp.toLp_congr _ (Lp.memLp _) (lpMeas.aestronglyMeasurable (σ.snd.fst k c)).ae_eq_mk.symm,
    Lp.toLp_coeFn]

theorem stateTuple_Zv (c : Fin m) (i : Fin N) :
    ((stateTuple D σ).bwd c).Zv i = (Real.sqrt D.τ)⁻¹ • σ.snd.snd i c := by
  have h1 : MemLp (lpMeas.aestronglyMeasurable (σ.snd.snd i c)).mk 2 μ :=
    (Lp.memLp _).ae_eq (lpMeas.aestronglyMeasurable (σ.snd.snd i c)).ae_eq_mk
  have e : σ.snd.snd i c = toLpMeas _ h1
      (lpMeas.aestronglyMeasurable (σ.snd.snd i c)).stronglyMeasurable_mk :=
    eq_toLpMeas_of_ae_eq _ _ _ (lpMeas.aestronglyMeasurable (σ.snd.snd i c)).ae_eq_mk
  rw [e, ← toLpMeas_smul]
  rfl

/-- The forward error energy of the tuples read from two states is the squared distance of the
forward channel at the node. -/
theorem eX_stateTuple (k : Fin (N + 1)) :
    (stateTuple D σ).eX (stateTuple D σ') k = ‖σ.fst k - σ'.fst k‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [HGridTuple.dX, stateTuple_Xv, stateTuple_Xv, PiLp.sub_apply, ← Submodule.coe_sub,
    Submodule.coe_norm]

/-- The backward error energy of the tuples read from two states is the squared distance of the
backward channel at the node. -/
theorem eY_stateTuple (k : Fin (N + 1)) :
    (stateTuple D σ).eY (stateTuple D σ') k = ‖σ.snd.fst k - σ'.snd.fst k‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [HGridTuple.dY, stateTuple_Yv, stateTuple_Yv, PiLp.sub_apply, ← Submodule.coe_sub,
    Submodule.coe_norm]

/-- The mesh-weighted integrand energy of the tuples read from two states at a step is the squared
distance of the integrand channel at that step. -/
theorem mul_eZU_stateTuple (i : Fin N) :
    D.τ * (stateTuple D σ).eZU (stateTuple D σ') i = ‖σ.snd.snd i - σ'.snd.snd i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, eZU, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [HGridTuple.eδZ_eq_norm_Zv_sub_sq]
  change D.τ * ‖((stateTuple D σ).bwd c).Zv i - ((stateTuple D σ').bwd c).Zv i‖ ^ 2 = _
  rw [stateTuple_Zv, stateTuple_Zv, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inv_pow, Real.sq_sqrt D.τ_nonneg, PiLp.sub_apply, ← mul_assoc,
    mul_inv_cancel₀ D.τ_pos.ne', one_mul]

/-- The forward error energy of the tuples read from two states is at most the squared distance
of their forward channels. -/
theorem eX_stateTuple_le (k : Fin (N + 1)) :
    (stateTuple D σ).eX (stateTuple D σ') k ≤ ‖(σ - σ').fst‖ ^ 2 := by
  rw [eX_stateTuple, sub_fst]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (σ.fst - σ'.fst) k) 2

/-- The backward error energy of the tuples read from two states is at most the squared distance
of their backward channels. -/
theorem eY_stateTuple_le (k : Fin (N + 1)) :
    (stateTuple D σ).eY (stateTuple D σ') k ≤ ‖(σ - σ').snd.fst‖ ^ 2 := by
  rw [eY_stateTuple, sub_snd, sub_fst]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (σ.snd.fst - σ'.snd.fst) k) 2

/-- The mesh-weighted integrand energy of the tuples read from two states is the squared distance
of the integrand channel. -/
theorem SZU_stateTuple :
    (stateTuple D σ).SZU (stateTuple D σ') = ‖(σ - σ').snd.snd‖ ^ 2 := by
  rw [SZU, sub_snd, sub_snd, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_eZU_stateTuple, PiLp.sub_apply]

/-- The squared distance of two states is the sum of the squared distances of the channels. -/
theorem dist_sq_eq (σ σ' : HVecStateSpace D n m) :
    dist σ σ' ^ 2 = ‖(σ - σ').fst‖ ^ 2 + ‖(σ - σ').snd.fst‖ ^ 2 + ‖(σ - σ').snd.snd‖ ^ 2 := by
  rw [dist_eq_norm, prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2, add_assoc]

/-- The node error energies of the tuples read from two states, on a grid of horizon `N τ ≤ T`:
`∑ᵢ τ E|δΘᵢ|² ≤ T (‖δX‖² + ‖δY‖²) + ‖δZ‖²`. -/
theorem sum_errNode_stateTuple_le {T : ℝ} (hNT : (N : ℝ) * D.τ ≤ T) :
    ∑ i, D.τ * (stateTuple D σ).errNode (stateTuple D σ') i
      ≤ T * (‖(σ - σ').fst‖ ^ 2 + ‖(σ - σ').snd.fst‖ ^ 2) + ‖(σ - σ').snd.snd‖ ^ 2 := by
  have hτ := D.τ_nonneg
  have hsplit : ∑ i, D.τ * (stateTuple D σ).errNode (stateTuple D σ') i
      = ∑ i : Fin N, D.τ * ((stateTuple D σ).eX (stateTuple D σ') i.castSucc
          + (stateTuple D σ).eY (stateTuple D σ') i.castSucc)
        + (stateTuple D σ).SZU (stateTuple D σ') := by
    rw [SZU, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold errNode; ring
  have hle : ∑ i : Fin N, D.τ * ((stateTuple D σ).eX (stateTuple D σ') i.castSucc
      + (stateTuple D σ).eY (stateTuple D σ') i.castSucc)
      ≤ ∑ _i : Fin N, D.τ * (‖(σ - σ').fst‖ ^ 2 + ‖(σ - σ').snd.fst‖ ^ 2) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (add_le_add (eX_stateTuple_le σ σ' _) (eY_stateTuple_le σ σ' _)) hτ
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at hle
  have h0 : 0 ≤ ‖(σ - σ').fst‖ ^ 2 + ‖(σ - σ').snd.fst‖ ^ 2 := by positivity
  rw [hsplit, SZU_stateTuple]
  nlinarith [mul_le_mul_of_nonneg_right hNT h0]

end StateTuple

/-! ### The states of tuples -/

section StateOf

variable (Θ Θ' : HVecTuple D n m)

/-- **The distance of the states of two vector tuples**:
`dist² ≤ max E|δXₖ|² + max E|δYₖ|² + ∑ᵢ τ ∑_c E‖δZ_{c,i}‖²`. -/
theorem dist_stateOf_sq_le :
    dist (stateOf D Θ) (stateOf D Θ') ^ 2 ≤ Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' := by
  rw [dist_sq_eq]
  have hX : ‖(stateOf D Θ - stateOf D Θ').fst‖ ^ 2 ≤ Θ.Xmax Θ' := by
    have hr : 0 ≤ Real.sqrt (Θ.Xmax Θ') := Real.sqrt_nonneg _
    have h : ‖(stateOf D Θ - stateOf D Θ').fst‖ ≤ Real.sqrt (Θ.Xmax Θ') := by
      refine (pi_norm_le_iff_of_nonneg hr).mpr fun k => ?_
      rw [← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt (le_of_eq_of_le ?_ (Θ.le_Xmax Θ' k))
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun a _ => ?_
      change ‖toLpMeas _ ((Θ.fwd a).memLp_X k) ((Θ.fwd a).adapted_X k)
        - toLpMeas _ ((Θ'.fwd a).memLp_X k) ((Θ'.fwd a).adapted_X k)‖ ^ 2 = _
      rfl
    calc ‖(stateOf D Θ - stateOf D Θ').fst‖ ^ 2 ≤ Real.sqrt (Θ.Xmax Θ') ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = Θ.Xmax Θ' := Real.sq_sqrt (Θ.Xmax_nonneg Θ')
  have hY : ‖(stateOf D Θ - stateOf D Θ').snd.fst‖ ^ 2 ≤ Θ.Ymax Θ' := by
    have hr : 0 ≤ Real.sqrt (Θ.Ymax Θ') := Real.sqrt_nonneg _
    have h : ‖(stateOf D Θ - stateOf D Θ').snd.fst‖ ≤ Real.sqrt (Θ.Ymax Θ') := by
      refine (pi_norm_le_iff_of_nonneg hr).mpr fun k => ?_
      rw [← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt (le_of_eq_of_le ?_ (Θ.le_Ymax Θ' k))
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun c _ => ?_
      change ‖toLpMeas _ ((Θ.bwd c).memLp_Y k) ((Θ.bwd c).adapted_Y k)
        - toLpMeas _ ((Θ'.bwd c).memLp_Y k) ((Θ'.bwd c).adapted_Y k)‖ ^ 2 = _
      rfl
    calc ‖(stateOf D Θ - stateOf D Θ').snd.fst‖ ^ 2 ≤ Real.sqrt (Θ.Ymax Θ') ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = Θ.Ymax Θ' := Real.sq_sqrt (Θ.Ymax_nonneg Θ')
  have hZ : ‖(stateOf D Θ - stateOf D Θ').snd.snd‖ ^ 2 = Θ.SZU Θ' := by
    rw [PiLp.norm_sq_eq_of_L2, SZU]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.norm_sq_eq_of_L2, eZU, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    change ‖Real.sqrt D.τ • (Θ.bwd c).Zv i - Real.sqrt D.τ • (Θ'.bwd c).Zv i‖ ^ 2 = _
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt D.τ_nonneg]
    congr 1
    exact ((Θ.bwdTuple c).eδZ_eq_norm_Zv_sub_sq (Θ'.bwdTuple c) i).symm
  linarith

/-- A vector tuple whose state is `σ` has, almost everywhere, the state of the tuple read from
`σ`. -/
theorem stateAEEq_of_stateOf_eq {σ : HVecStateSpace D n m} (h : stateOf D Θ = σ) :
    Θ.StateAEEq (stateTuple D σ) := by
  subst h
  refine ⟨fun a k => ?_, fun c k => ?_, fun c i => ?_⟩
  · exact ((Θ.fwd a).memLp_X k).coeFn_toLp.symm.trans
      (lpMeas.aestronglyMeasurable ((stateOf D Θ).fst k a)).ae_eq_mk
  · exact ((Θ.bwd c).memLp_Y k).coeFn_toLp.symm.trans
      (lpMeas.aestronglyMeasurable ((stateOf D Θ).snd.fst k c)).ae_eq_mk
  · have hτ : Real.sqrt D.τ ≠ 0 := (Real.sqrt_pos.mpr D.τ_pos).ne'
    have h1 : (((stateOf D Θ).snd.snd i c : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ) : Ω → H)
        =ᵐ[μ] fun ω => Real.sqrt D.τ • (Θ.bwd c).Z i ω := by
      change (((Real.sqrt D.τ • (Θ.bwd c).Zv i : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ)
        : Lp H 2 μ) : Ω → H) =ᵐ[μ] _
      rw [Submodule.coe_smul]
      filter_upwards [Lp.coeFn_smul (Real.sqrt D.τ) ((Θ.bwd c).Zv i : Lp H 2 μ),
        ((Θ.bwd c).memLp_Z i).coeFn_toLp] with ω h1 h2
      rw [h1, Pi.smul_apply, HBackwardData.Zv, coe_toLpMeas, h2]
    filter_upwards [h1, (lpMeas.aestronglyMeasurable ((stateOf D Θ).snd.snd i c)).ae_eq_mk]
      with ω h2 h3
    change (Θ.bwd c).Z i ω = (Real.sqrt D.τ)⁻¹ • _
    rw [← h3, h2, smul_smul, inv_mul_cancel₀ hτ, one_smul]

end StateOf

end HVecTuple

end APosteriori.CoupledFBSDEJ
