/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecCoords
import APosteriori.CoupledFBSDEJ.HGridCoefficients
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The node state of a vector tuple in the tuple space

Let the drivers of the discrete scheme carry integrands in `ℝᵈ ⊕₂ L²(ν)`, the integrand space of
one backward coordinate at a Lévy driver. A vector tuple with `n` forward and `m` backward
coordinates then has, at the node `i`, the state

`Θᵢ = (Xᵢ, Yᵢ, Zᵢ, Uᵢ) ∈ H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`,

with `Xᵢ = (X_{a,i})ₐ`, `Yᵢ = (Y_{c,i})_c`, and `(Zᵢ, Uᵢ)` the point of `ℝ^{m×d} ⊕₂ L²(ν; ℝᵐ)`
whose coordinate `c` under `integrandCoordEquiv` is the integrand `(Z_{c·,i}, U_{c,i})` of the
backward coordinate `c`: the row `c` of `Zᵢ` and the coordinate `c` of `Uᵢ`. The squared
Hilbert norm of the difference of two node states is therefore the pointwise error energy,

`|δXᵢ|² + |δYᵢ|² + |δZᵢ|²_F + ‖δUᵢ‖²_{L²(ν; ℝᵐ)} = ∑ₐ δX_{a,i}² + ∑_c δY_{c,i}² + ∑_c ‖δZ_{c,i}‖²`,

whose expectation is the node error energy `E|δXᵢ|² + E|δYᵢ|² + ∑_c E‖δZ_{c,i}‖²` of the vector
model. The node state is `ℱᵢ`-strongly measurable and square integrable, and the synchronous
coupling bound (Lemma 2.6) at the node reads `W₂(Law Θᵢ, Law Θ'ᵢ)² ≤ E|Θᵢ − Θ'ᵢ|²_H`, with `W₂` for
the Hilbert norm of `H`; likewise `W₂(Law X_N, Law X'_N)² ≤ E|δX_N|²` at the terminal node.

## Main definitions

* `HVecTuple.xAt`, `HVecTuple.yAt` — the forward and backward states in `ℝⁿ` and `ℝᵐ`.
* `HVecTuple.zuAt` — the integrand state in `ℝ^{m×d} ⊕₂ L²(ν; ℝᵐ)`.
* `HVecTuple.nodeState` — the node state `Θᵢ ∈ H`.

## Main statements

* `stronglyMeasurable_toLp_pi` — a finite family of strongly measurable functions is strongly
  measurable into the `L²` product.
* `HVecTuple.integrandCoordEquiv_nodeState` — the coordinates of the integrand state.
* `HVecTuple.channelSq_nodeState_sub` — the squared Hilbert norm of `δΘᵢ` in coordinates.
* `HVecTuple.stronglyMeasurable_nodeState`, `HVecTuple.memLp_nodeState` — adaptedness and square
  integrability of the node state.
* `HVecTuple.integral_channelSq_nodeState_sub`, `HVecTuple.integral_norm_xAt_sub_sq` — the node
  and forward error energies, with `HVecTuple.integrable_channelSq_nodeState_sub`.
* `HVecTuple.w2H_nodeState_sq_le`, `HVecTuple.w2P_xAt_sq_le` — Lemma 2.6 at the nodes.
-/

open MeasureTheory WithLp MVFBSDEJ.Law MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-- A finite family of strongly measurable functions with values in a normed space is strongly
measurable as a function into the `L²` product. -/
theorem stronglyMeasurable_toLp_pi {Ω : Type*} {m : MeasurableSpace Ω} {ι : Type*} [Finite ι]
    {V : Type*} [NormedAddCommGroup V] {F : ι → Ω → V} (hF : ∀ c, StronglyMeasurable[m] (F c)) :
    StronglyMeasurable[m] fun ω => (toLp 2 fun c => F c ω : PiLp 2 fun _ : ι => V) := by
  classical
  have := Fintype.ofFinite ι
  have h : (fun ω => (toLp 2 fun c => F c ω : PiLp 2 fun _ : ι => V))
      = fun ω => ∑ c, (toLp 2 (Pi.single c (F c ω) : ι → V) : PiLp 2 fun _ : ι => V) := by
    funext ω
    rw [← WithLp.toLp_sum, Finset.univ_sum_single]
  rw [h]
  refine Finset.stronglyMeasurable_fun_sum _ fun c _ => ?_
  exact ((PiLp.continuous_toLp 2 fun _ : ι => V).comp (continuous_single c)).comp_stronglyMeasurable
    (hF c)

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {E : Type*} [MeasurableSpace E]
  {ν : Measure E} {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  (Θ Θ' : HVecTuple D n m)

/-! ### The node state -/

/-- The forward state `Xₖ = (X_{a,k})ₐ ∈ ℝⁿ` at the node `k`. -/
def xAt (k : Fin (N + 1)) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun a => (Θ.fwd a).X k ω

/-- The backward state `Yₖ = (Y_{c,k})_c ∈ ℝᵐ` at the node `k`. -/
def yAt (k : Fin (N + 1)) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  toLp 2 fun c => (Θ.bwd c).Y k ω

/-- The integrand state `(Zᵢ, Uᵢ) ∈ ℝ^{m×d} ⊕₂ L²(ν; ℝᵐ)` at the node `i`: the point whose
coordinate `c` is the integrand `(Z_{c·,i}, U_{c,i})` of the backward coordinate `c`. -/
noncomputable def zuAt (i : Fin N) (ω : Ω) :
    WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν) :=
  (integrandCoordEquiv ν (Fin m) (Fin d)).symm (toLp 2 fun c => (Θ.bwd c).Z i ω)

/-- The node state `Θᵢ = (Xᵢ, Yᵢ, Zᵢ, Uᵢ) ∈ H` at the node `i`. -/
noncomputable def nodeState (i : Fin N) (ω : Ω) : TupleH ν n m d :=
  (Θ.xAt i.castSucc ω, Θ.yAt i.castSucc ω, (Θ.zuAt i ω).fst, (Θ.zuAt i ω).snd)

@[simp]
theorem xAt_apply (k : Fin (N + 1)) (ω : Ω) (a : Fin n) : Θ.xAt k ω a = (Θ.fwd a).X k ω :=
  rfl

@[simp]
theorem yAt_apply (k : Fin (N + 1)) (ω : Ω) (c : Fin m) : Θ.yAt k ω c = (Θ.bwd c).Y k ω :=
  rfl

/-- The coordinate `c` of the integrand state is the integrand of the backward coordinate `c`. -/
theorem integrandCoordEquiv_zuAt (i : Fin N) (ω : Ω) (c : Fin m) :
    integrandCoordEquiv ν (Fin m) (Fin d) (Θ.zuAt i ω) c = (Θ.bwd c).Z i ω := by
  rw [zuAt, LinearIsometryEquiv.apply_symm_apply]

/-- The coordinate `c` of the integrand channels `(Zᵢ, Uᵢ)` of the node state is the integrand
`(Z_{c·,i}, U_{c,i})` of the backward coordinate `c`. -/
theorem integrandCoordEquiv_nodeState (i : Fin N) (ω : Ω) (c : Fin m) :
    integrandCoordEquiv ν (Fin m) (Fin d)
      (toLp 2 ((Θ.nodeState i ω).2.2.1, (Θ.nodeState i ω).2.2.2)) c = (Θ.bwd c).Z i ω :=
  Θ.integrandCoordEquiv_zuAt i ω c

/-- The squared norm of the difference of two forward states is `∑ₐ δX_{a,k}²`. -/
theorem norm_xAt_sub_sq (k : Fin (N + 1)) (ω : Ω) :
    ‖Θ.xAt k ω - Θ'.xAt k ω‖ ^ 2 = ∑ a, ((Θ.fwd a).X k ω - (Θ'.fwd a).X k ω) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- The squared norm of the difference of two backward states is `∑_c δY_{c,k}²`. -/
theorem norm_yAt_sub_sq (k : Fin (N + 1)) (ω : Ω) :
    ‖Θ.yAt k ω - Θ'.yAt k ω‖ ^ 2 = ∑ c, ((Θ.bwd c).Y k ω - (Θ'.bwd c).Y k ω) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- The squared norm of the difference of two integrand states is `∑_c ‖δZ_{c,i}‖²`. -/
theorem norm_zuAt_sub_sq (i : Fin N) (ω : Ω) :
    ‖(Θ.zuAt i ω - Θ'.zuAt i ω).fst‖ ^ 2 + ‖(Θ.zuAt i ω - Θ'.zuAt i ω).snd‖ ^ 2
      = ∑ c, ‖(Θ.bwd c).Z i ω - (Θ'.bwd c).Z i ω‖ ^ 2 := by
  rw [← WithLp.prod_norm_sq_eq_of_L2,
    ← LinearIsometryEquiv.norm_map (integrandCoordEquiv ν (Fin m) (Fin d)),
    PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_sub, PiLp.sub_apply, integrandCoordEquiv_zuAt, integrandCoordEquiv_zuAt]

/-- **The squared Hilbert norm of the difference of two node states in coordinates**:
`|δXᵢ|² + |δYᵢ|² + |δZᵢ|²_F + ‖δUᵢ‖² = ∑ₐ δX_{a,i}² + ∑_c δY_{c,i}² + ∑_c ‖δZ_{c,i}‖²`. -/
theorem channelSq_nodeState_sub (i : Fin N) (ω : Ω) :
    channelSq (Θ.nodeState i ω - Θ'.nodeState i ω)
      = ∑ a, ((Θ.fwd a).X i.castSucc ω - (Θ'.fwd a).X i.castSucc ω) ^ 2
        + ∑ c, ((Θ.bwd c).Y i.castSucc ω - (Θ'.bwd c).Y i.castSucc ω) ^ 2
        + ∑ c, ‖(Θ.bwd c).Z i ω - (Θ'.bwd c).Z i ω‖ ^ 2 := by
  have h := Θ.norm_zuAt_sub_sq Θ' i ω
  rw [← Θ.norm_xAt_sub_sq Θ', ← Θ.norm_yAt_sub_sq Θ', ← h]
  unfold channelSq nodeState
  simp only [Prod.fst_sub, Prod.snd_sub, WithLp.sub_fst, WithLp.sub_snd]
  ring

/-! ### Adaptedness and square integrability -/

theorem stronglyMeasurable_xAt (k : Fin (N + 1)) : StronglyMeasurable[D.ℱ k] (Θ.xAt k) :=
  stronglyMeasurable_toLp_pi fun a => (Θ.fwd a).adapted_X k

theorem stronglyMeasurable_yAt (k : Fin (N + 1)) : StronglyMeasurable[D.ℱ k] (Θ.yAt k) :=
  stronglyMeasurable_toLp_pi fun c => (Θ.bwd c).adapted_Y k

theorem stronglyMeasurable_zuAt (i : Fin N) : StronglyMeasurable[D.ℱ i.castSucc] (Θ.zuAt i) :=
  (integrandCoordEquiv ν (Fin m) (Fin d)).symm.continuous.comp_stronglyMeasurable
    (stronglyMeasurable_toLp_pi fun c => (Θ.bwd c).adapted_Z i)

/-- The node state is `ℱᵢ`-strongly measurable. -/
theorem stronglyMeasurable_nodeState (i : Fin N) :
    StronglyMeasurable[D.ℱ i.castSucc] (Θ.nodeState i) :=
  (Θ.stronglyMeasurable_xAt i.castSucc).prodMk ((Θ.stronglyMeasurable_yAt i.castSucc).prodMk
    (((WithLp.continuous_fst ..).comp_stronglyMeasurable (Θ.stronglyMeasurable_zuAt i)).prodMk
      ((WithLp.continuous_snd ..).comp_stronglyMeasurable (Θ.stronglyMeasurable_zuAt i))))

theorem memLp_xAt (k : Fin (N + 1)) : MemLp (Θ.xAt k) 2 μ :=
  memLp_piLp_iff.mpr fun a => (Θ.fwd a).memLp_X k

theorem memLp_yAt (k : Fin (N + 1)) : MemLp (Θ.yAt k) 2 μ :=
  memLp_piLp_iff.mpr fun c => (Θ.bwd c).memLp_Y k

theorem memLp_zuAt (i : Fin N) : MemLp (Θ.zuAt i) 2 μ :=
  (integrandCoordEquiv ν (Fin m) (Fin d)).symm.lipschitz.comp_memLp (map_zero _)
    (memLp_piLp_iff.mpr fun c => (Θ.bwd c).memLp_Z i)

/-- The node state is square integrable. -/
theorem memLp_nodeState (i : Fin N) : MemLp (Θ.nodeState i) 2 μ :=
  memLp_prod_iff.mpr ⟨Θ.memLp_xAt i.castSucc, memLp_prod_iff.mpr ⟨Θ.memLp_yAt i.castSucc,
    memLp_prod_iff.mpr ⟨(Θ.memLp_zuAt i).prodLp_fst, (Θ.memLp_zuAt i).prodLp_snd⟩⟩⟩

/-! ### The error energies -/

/-- **The forward error energy** is the expectation of the squared norm of the difference of the
forward states: `E|δX_k|² = Θ.eX Θ' k`. -/
theorem integral_norm_xAt_sub_sq (k : Fin (N + 1)) :
    ∫ ω, ‖Θ.xAt k ω - Θ'.xAt k ω‖ ^ 2 ∂μ = Θ.eX Θ' k := by
  have hI : ∀ a, Integrable (fun ω => ((Θ.fwd a).X k ω - (Θ'.fwd a).X k ω) ^ 2) μ := fun a =>
    (((Θ.fwd a).memLp_X k).sub ((Θ'.fwd a).memLp_X k)).integrable_sq
  simp_rw [Θ.norm_xAt_sub_sq Θ']
  rw [integral_finsetSum _ fun a _ => hI a]
  exact Finset.sum_congr rfl fun a _ => ((Θ.fwdTuple a).norm_dX_sq (Θ'.fwdTuple a) k).symm

/-- The squared Hilbert norm of the difference of two node states is integrable. -/
theorem integrable_channelSq_nodeState_sub (i : Fin N) :
    Integrable (fun ω => channelSq (Θ.nodeState i ω - Θ'.nodeState i ω)) μ := by
  simp_rw [Θ.channelSq_nodeState_sub Θ']
  refine ((integrable_finsetSum Finset.univ fun a _ => ?_).add
    (integrable_finsetSum Finset.univ fun c _ => ?_)).add
    (integrable_finsetSum Finset.univ fun c _ => ?_)
  · exact (((Θ.fwd a).memLp_X _).sub ((Θ'.fwd a).memLp_X _)).integrable_sq
  · exact (((Θ.bwd c).memLp_Y _).sub ((Θ'.bwd c).memLp_Y _)).integrable_sq
  · exact integrable_norm_sq_of_memLp (((Θ.bwd c).memLp_Z i).sub ((Θ'.bwd c).memLp_Z i))

/-- **The node error energy** is the expectation of the squared Hilbert norm of the difference of
the node states: `E|Θᵢ − Θ'ᵢ|²_H = E|δXᵢ|² + E|δYᵢ|² + ∑_c E‖δZ_{c,i}‖²`. -/
theorem integral_channelSq_nodeState_sub (i : Fin N) :
    ∫ ω, channelSq (Θ.nodeState i ω - Θ'.nodeState i ω) ∂μ = Θ.errNode Θ' i := by
  have hX : ∀ a, Integrable
      (fun ω => ((Θ.fwd a).X i.castSucc ω - (Θ'.fwd a).X i.castSucc ω) ^ 2) μ := fun a =>
    (((Θ.fwd a).memLp_X _).sub ((Θ'.fwd a).memLp_X _)).integrable_sq
  have hY : ∀ c, Integrable
      (fun ω => ((Θ.bwd c).Y i.castSucc ω - (Θ'.bwd c).Y i.castSucc ω) ^ 2) μ := fun c =>
    (((Θ.bwd c).memLp_Y _).sub ((Θ'.bwd c).memLp_Y _)).integrable_sq
  have hZ : ∀ c, Integrable (fun ω => ‖(Θ.bwd c).Z i ω - (Θ'.bwd c).Z i ω‖ ^ 2) μ := fun c =>
    integrable_norm_sq_of_memLp (((Θ.bwd c).memLp_Z i).sub ((Θ'.bwd c).memLp_Z i))
  have hXs : Integrable (fun ω =>
      ∑ a, ((Θ.fwd a).X i.castSucc ω - (Θ'.fwd a).X i.castSucc ω) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun a _ => hX a
  have hYs : Integrable (fun ω =>
      ∑ c, ((Θ.bwd c).Y i.castSucc ω - (Θ'.bwd c).Y i.castSucc ω) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun c _ => hY c
  have hZs : Integrable (fun ω => ∑ c, ‖(Θ.bwd c).Z i ω - (Θ'.bwd c).Z i ω‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun c _ => hZ c
  have hXY : Integrable (fun ω =>
      ∑ a, ((Θ.fwd a).X i.castSucc ω - (Θ'.fwd a).X i.castSucc ω) ^ 2
        + ∑ c, ((Θ.bwd c).Y i.castSucc ω - (Θ'.bwd c).Y i.castSucc ω) ^ 2) μ := hXs.add hYs
  simp_rw [Θ.channelSq_nodeState_sub Θ']
  rw [integral_add hXY hZs, integral_add hXs hYs, integral_finsetSum _ fun a _ => hX a,
    integral_finsetSum _ fun c _ => hY c, integral_finsetSum _ fun c _ => hZ c]
  unfold errNode eX eY eZU
  congr 2
  · exact Finset.sum_congr rfl fun a _ =>
      ((Θ.fwdTuple a).norm_dX_sq (Θ'.fwdTuple a) _).symm
  · exact Finset.sum_congr rfl fun c _ =>
      ((Θ.bwdTuple c).norm_dY_sq (Θ'.bwdTuple c) _).symm

/-! ### Lemma 2.6 at the nodes -/

variable [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **Lemma 2.6 at a node**: the squared Hilbert-norm `W₂` distance of the laws of two node states
is at most the node error energy, `W₂(Law Θᵢ, Law Θ'ᵢ)² ≤ E|δXᵢ|² + E|δYᵢ|² + ∑_c E‖δZ_{c,i}‖²`. -/
theorem w2H_nodeState_sq_le (i : Fin N) :
    w2H (lawP2 μ (Θ.nodeState i)) (lawP2 μ (Θ'.nodeState i)) ^ 2 ≤ Θ.errNode Θ' i :=
  (w2H_lawP2_sq_le (Θ.memLp_nodeState i) (Θ'.memLp_nodeState i)).trans_eq
    (Θ.integral_channelSq_nodeState_sub Θ' i)

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **Lemma 2.6 at the forward states**: `W₂(Law X_k, Law X'_k)² ≤ E|δX_k|²`. -/
theorem w2P_xAt_sq_le (k : Fin (N + 1)) :
    w2P (lawP2 μ (Θ.xAt k)) (lawP2 μ (Θ'.xAt k)) ^ 2 ≤ Θ.eX Θ' k :=
  (w2P_lawP2_sq_le (Θ.memLp_xAt k) (Θ'.memLp_xAt k)).trans_eq (Θ.integral_norm_xAt_sub_sq Θ' k)

end HVecTuple

end APosteriori.CoupledFBSDEJ
