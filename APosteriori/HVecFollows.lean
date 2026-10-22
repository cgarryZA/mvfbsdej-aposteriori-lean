/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecNodeState
import APosteriori.NodeHyps
import MVFBSDEJ.WellPosedness.Spec.Bridge23
import APosteriori.CoupledFBSDEJ.HGridVectorReliabilityAux
import APosteriori.WellPosedness.Stability.Sub
import APosteriori.WellPosedness.Stability.ForcingYoung
import APosteriori.Law.Triangle

/-!
# Vector tuples following the coefficients of the model

Let the drivers of the discrete scheme carry integrands in `ℝᵈ ⊕₂ L²(ν)` and let
`C = (b, σ, h, f, g)` be coefficients on the tuple space `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`. On
the uniform grid `t_i = i T / N` the scheme evaluates the interior coefficients at the node `t_i`,
the node state `Θᵢ` of the tuple and its law `μᵢ = Law(Θᵢ) ∈ P₂(H)`, the law of the whole tuple:

`b_{a,i} = b(tᵢ, Θᵢ, μᵢ)_a`,   `s_{a,i} = (σ_{a·}, h_a)(tᵢ, Θᵢ, μᵢ) ∈ ℝᵈ ⊕₂ L²(ν)`,
`f_{c,i} = f(tᵢ, Θᵢ, μᵢ)_c`,   `g_c = g(X_N, Law X_N)_c`,

the forward integrand of the forward coordinate `a` being the row `a` of `σ` together with the
coordinate `a` of `h ∈ L²(ν; ℝⁿ)`. A vector tuple follows `C` when its coefficient fields are
these evaluations.

The node σ-algebras of the drivers are compared with a filtration `ℱ` on the sample space through
`HGridDrivers.LeFiltration`: `ℱ_k ≤ ℱ_{t_k}` for every node `k ≤ N`. Under it the node state is a
diagonal input of Assumption 2.3 at `t_i`, and so is the zero tuple, with law `δ₀`. The node
Lipschitz bound against `(0, δ₀)` then dominates each coefficient along the node state by a
constant plus `|L|` times the sum of the channel norms of `Θᵢ`, and the terminal bound of Assumption
2.3 does the same for `g`; with the joint Borel measurability of §2.3 the evaluations are adapted
and square integrable. Every vector tuple therefore has a follower with the same state, and the
scheme-following tuple of a candidate can be read with `C` along its own state.

## Main definitions

* `HGridDrivers.LeFiltration` — the node σ-algebras lie inside the filtration at the nodes.
* `HVecTuple.evalB`, `HVecTuple.evalS`, `HVecTuple.evalF`, `HVecTuple.evalG` — the coefficients
  evaluated along the node states and their laws.
* `HVecTuple.Follows` — the coefficient fields of the tuple are these evaluations.
* `HVecTuple.EvalMemLp` — the evaluations are square integrable.
* `HVecTuple.evalAlong`, `HVecTuple.withCoeff`, `HVecTuple.following`,
  `HVecTuple.auxFollowing` — the follower with a given state and the scheme-following tuple of a
  candidate read with the coefficients.

## Main statements

* `measurable_section_of_borelW2` — the sections of a coefficient under the joint Borel
  measurability of §2.3 are measurable.
* `HVecTuple.adapted_evalB`, …, `HVecTuple.memLp_evalG` — the evaluations are adapted and square
  integrable.
* `HVecTuple.evalMemLp_of_ae_le`, `HVecTuple.evalMemLp_of_lipschitzAt` — evaluations dominated by
  a square-integrable function, in particular under Assumption 2.3 at the nodes, are square
  integrable.
* `HVecTuple.follows_following` — every vector tuple has a follower with the same state.
* `HVecTuple.follows_auxFollowing` — the scheme-following tuple read with the coefficients
  follows them.
-/

open MeasureTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### The drivers against a filtration -/

section LeFiltration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N : ℕ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The node σ-algebras of the drivers lie inside the filtration `ℱ` at the nodes `t_k = k T / N`
of the uniform grid: `ℱ_k ≤ ℱ_{t_k}` for every node `k ≤ N`. -/
def HGridDrivers.LeFiltration (D : HGridDrivers μ N H) (ℱ : Filtration ℝ mΩ) (T : ℝ) : Prop :=
  ∀ k : Fin (N + 1), D.ℱ k ≤ ℱ (gridPt T N k)

variable {D : HGridDrivers μ N H} {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- At an interior node, `ℱ_i ≤ ℱ_{t_i}`. -/
theorem HGridDrivers.LeFiltration.le_node (hD : D.LeFiltration ℱ T) (i : Fin N) :
    D.ℱ i.castSucc ≤ ℱ (gridPt T N i) := by
  have h := hD i.castSucc
  rwa [Fin.val_castSucc] at h

/-- At the terminal node, `ℱ_N ≤ ℱ_T` for `T ≥ 0`. -/
theorem HGridDrivers.LeFiltration.le_terminal (hD : D.LeFiltration ℱ T) (hT : 0 ≤ T) :
    D.ℱ (Fin.last N) ≤ ℱ T := by
  have h := hD (Fin.last N)
  rw [Fin.val_last] at h
  exact h.trans (ℱ.mono (gridPt_le hT le_rfl))

end LeFiltration

/-! ### Sections of the coefficients -/

section Sections

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}

/-- **The sections of a coefficient under the joint Borel measurability of §2.3 are measurable**: if
`(t, θ, μ) ↦ ψ(t, θ, μ)` is Borel on `[0, T] × H × P₂(H)`, then `θ ↦ ψ(t, θ, μ)` is measurable for
every `t ∈ [0, T]` and every law `μ`. -/
theorem measurable_section_of_borelW2 {T : ℝ} {W : Type*} [TopologicalSpace W]
    [MeasurableSpace W] [BorelSpace W] {ψ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → W}
    (hψ : Measurable[borel (Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d), borel W]
      fun p => ψ p.1 p.2.1 p.2.2.toP2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (μ₀ : P2 (TupleH ν n m d)) : Measurable fun θ => ψ t θ μ₀ := by
  rw [← BorelSpace.measurable_eq (α := W),
    ← BorelSpace.measurable_eq (α := Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d)]
    at hψ
  exact hψ.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const) :
    Measurable fun θ : TupleH ν n m d => ((⟨t, ht⟩ : Set.Icc (0 : ℝ) T), θ, μ₀.toP2WH))

end Sections

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  (Θ : HVecTuple D n m) (C : Coeffs ν n m d) (T : ℝ)

/-! ### The coefficients along the node states -/

/-- The drift `b(tᵢ, Θᵢ, Law Θᵢ)_a` on the forward coordinate `a` at the node `i`. -/
noncomputable def evalB (i : Fin N) (a : Fin n) (ω : Ω) : ℝ :=
  C.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i)) a

/-- The forward integrand `(σ_{a·}, h_a)(tᵢ, Θᵢ, Law Θᵢ) ∈ ℝᵈ ⊕₂ L²(ν)` on the forward coordinate
`a` at the node `i`: the row `a` of the diffusion and the coordinate `a` of the jump coefficient. -/
noncomputable def evalS (i : Fin N) (a : Fin n) (ω : Ω) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν) :=
  integrandCoordEquiv ν (Fin n) (Fin d)
    (toLp 2 (C.σ (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i)),
      C.h (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i)))) a

/-- The driver `f(tᵢ, Θᵢ, Law Θᵢ)_c` on the backward coordinate `c` at the node `i`. -/
noncomputable def evalF (i : Fin N) (c : Fin m) (ω : Ω) : ℝ :=
  C.f (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i)) c

/-- The terminal value `g(X_N, Law X_N)_c` on the backward coordinate `c`. -/
noncomputable def evalG (c : Fin m) (ω : Ω) : ℝ :=
  C.g (Θ.xAt (Fin.last N) ω) (lawP2 μ (Θ.xAt (Fin.last N))) c

/-- **A vector tuple follows the coefficients `C` on the grid `t_i = i T / N`**: its drift,
forward integrand and driver at the node `i` are `b`, `(σ, h)` and `f` evaluated at `t_i`, its
node state `Θᵢ` and the law `Law Θᵢ ∈ P₂(H)`, and its terminal value is `g(X_N, Law X_N)`, on
every coordinate. -/
structure Follows : Prop where
  b : ∀ i a, (Θ.fwd a).b i = Θ.evalB C T i a
  s : ∀ i a, (Θ.fwd a).s i = Θ.evalS C T i a
  f : ∀ i c, (Θ.bwd c).f i = Θ.evalF C T i c
  g : ∀ c, (Θ.bwd c).g = Θ.evalG C c

/-- **The coefficients along the node states are square integrable**: at every node `i` the drift
`b(tᵢ, Θᵢ, Law Θᵢ)`, the forward integrand `(σ, h)(tᵢ, Θᵢ, Law Θᵢ)` and the driver
`f(tᵢ, Θᵢ, Law Θᵢ)` are square integrable, on every coordinate. -/
structure EvalMemLp : Prop where
  b : ∀ i a, MemLp (Θ.evalB C T i a) 2 μ
  s : ∀ i a, MemLp (Θ.evalS C T i a) 2 μ
  f : ∀ i c, MemLp (Θ.evalF C T i c) 2 μ

/-! ### Adaptedness -/

section Adapted

variable {Θ C T}

omit [IsProbabilityMeasure μ] in
/-- A measurable function of the node state is `ℱᵢ`-strongly measurable. -/
theorem stronglyMeasurable_comp_nodeState {W : Type*} [TopologicalSpace W]
    [TopologicalSpace.PseudoMetrizableSpace W] [SecondCountableTopology W] [MeasurableSpace W]
    [OpensMeasurableSpace W] {ψ : TupleH ν n m d → W} (hψ : Measurable ψ) (i : Fin N) :
    StronglyMeasurable[D.ℱ i.castSucc] fun ω => ψ (Θ.nodeState i ω) :=
  (hψ.comp (Θ.stronglyMeasurable_nodeState i).measurable).stronglyMeasurable

variable (hT : 0 ≤ T) (hJ : JointBorel T C)
include hT hJ

/-- The drift along the node state is `ℱᵢ`-measurable. -/
theorem adapted_evalB (i : Fin N) (a : Fin n) :
    StronglyMeasurable[D.ℱ i.castSucc] (Θ.evalB C T i a) :=
  (PiLp.continuous_apply 2 _ a).comp_stronglyMeasurable
    (stronglyMeasurable_comp_nodeState (measurable_section_of_borelW2 hJ.b_meas
      ⟨gridPt_nonneg hT N i, gridPt_le hT i.isLt.le⟩ _) i)

theorem adapted_evalS (i : Fin N) (a : Fin n) :
    StronglyMeasurable[D.ℱ i.castSucc] (Θ.evalS C T i a) := by
  have ht : gridPt T N i ∈ Set.Icc (0 : ℝ) T := ⟨gridPt_nonneg hT N i, gridPt_le hT i.isLt.le⟩
  have hσ := stronglyMeasurable_comp_nodeState (Θ := Θ)
    (measurable_section_of_borelW2 hJ.σ_meas ht (lawP2 μ (Θ.nodeState i))) i
  have hh := stronglyMeasurable_comp_nodeState (Θ := Θ)
    (measurable_section_of_borelW2 hJ.h_meas ht (lawP2 μ (Θ.nodeState i))) i
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin n × Fin d)
      × Lp (EuclideanSpace ℝ (Fin n)) 2 ν => integrandCoordEquiv ν (Fin n) (Fin d) (toLp 2 p) a :=
    (PiLp.continuous_apply 2 _ a).comp ((integrandCoordEquiv ν (Fin n) (Fin d)).continuous.comp
      (WithLp.prod_continuous_toLp 2 _ _))
  exact hc.comp_stronglyMeasurable (hσ.prodMk hh)

theorem adapted_evalF (i : Fin N) (c : Fin m) :
    StronglyMeasurable[D.ℱ i.castSucc] (Θ.evalF C T i c) :=
  (PiLp.continuous_apply 2 _ c).comp_stronglyMeasurable
    (stronglyMeasurable_comp_nodeState (measurable_section_of_borelW2 hJ.f_meas
      ⟨gridPt_nonneg hT N i, gridPt_le hT i.isLt.le⟩ _) i)

omit hT in
theorem adapted_evalG (c : Fin m) : StronglyMeasurable[D.ℱ (Fin.last N)] (Θ.evalG C c) :=
  (PiLp.continuous_apply 2 _ c).comp_stronglyMeasurable
    (((hJ.measurable_g_section _).comp
      (Θ.stronglyMeasurable_xAt (Fin.last N)).measurable).stronglyMeasurable)

end Adapted

/-! ### Square integrability -/

section MemLp

variable {Θ C T}

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The sum of the channel norms of the node state is square integrable. -/
theorem memLp_tupleNorm_nodeState (i : Fin N) :
    MemLp (fun ω => tupleNorm (Θ.nodeState i ω)) 2 μ :=
  (((Θ.memLp_xAt i.castSucc).norm.add (Θ.memLp_yAt i.castSucc).norm).add
    (Θ.memLp_zuAt i).prodLp_fst.norm).add (Θ.memLp_zuAt i).prodLp_snd.norm

variable {ℱ : Filtration ℝ mΩ} {L : ℝ}

/-- **The coefficients along the node state are dominated**: under Assumption 2.3, interior, at
`t_i`, applied to the node state and the zero tuple, almost surely
`|b| + |σ|_F + ‖h‖_{L²(ν)} + |f| ≤ K + |L| (|Xᵢ| + |Yᵢ| + |Zᵢ|_F + ‖Uᵢ‖_{L²(ν)})` along
`(tᵢ, Θᵢ, Law Θᵢ)`, with `K` the sum of the norms of the coefficients at `(tᵢ, 0, δ₀)` plus
`|L| W₂(Law Θᵢ, δ₀)`. -/
theorem ae_sum_norm_le (hD : D.LeFiltration ℱ T) (i : Fin N)
    (hL : DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C) :
    ∃ K, ∀ᵐ ω ∂μ, ‖C.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))‖
        + ‖C.σ (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))‖
        + ‖C.h (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))‖
        + ‖C.f (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))‖
      ≤ K + |L| * tupleNorm (Θ.nodeState i ω) := by
  set t := gridPt T N i
  set μ₀ := lawP2 μ (fun _ : Ω => (0 : TupleH ν n m d))
  set μi := lawP2 μ (Θ.nodeState i)
  refine ⟨‖C.b t 0 μ₀‖ + ‖C.σ t 0 μ₀‖ + ‖C.h t 0 μ₀‖ + ‖C.f t 0 μ₀‖ + |L| * w2H μi μ₀, ?_⟩
  filter_upwards [hL (Θ.nodeState i) (fun _ => 0)
    ((Θ.stronglyMeasurable_nodeState i).mono (hD.le_node i)) stronglyMeasurable_const
    (Θ.memLp_nodeState i) (memLp_const 0)] with ω hω
  simp only [sub_zero] at hω
  have hb := norm_le_insert' (C.b t (Θ.nodeState i ω) μi) (C.b t 0 μ₀)
  have hσ := norm_le_insert' (C.σ t (Θ.nodeState i ω) μi) (C.σ t 0 μ₀)
  have hh := norm_le_insert' (C.h t (Θ.nodeState i ω) μi) (C.h t 0 μ₀)
  have hf := norm_le_insert' (C.f t (Θ.nodeState i ω) μi) (C.f t 0 μ₀)
  have h0 : 0 ≤ tupleNorm (Θ.nodeState i ω) + w2H μi μ₀ := by
    have := w2H_nonneg μi μ₀
    unfold tupleNorm
    positivity
  have hL' : L * (tupleNorm (Θ.nodeState i ω) + w2H μi μ₀)
      ≤ |L| * tupleNorm (Θ.nodeState i ω) + |L| * w2H μi μ₀ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right (le_abs_self L) h0
  linarith

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The terminal value along the terminal state is dominated**: under the terminal bound of
Assumption 2.3, applied to `X_N` and `0`, almost surely `|g(X_N, Law X_N)| ≤ K + |L| |X_N|`. -/
theorem ae_norm_g_le (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T) (hLT : TerminalLipschitz ℱ μ T L C.g) :
    ∃ K, ∀ᵐ ω ∂μ, ‖C.g (Θ.xAt (Fin.last N) ω) (lawP2 μ (Θ.xAt (Fin.last N)))‖
      ≤ K + |L| * ‖Θ.xAt (Fin.last N) ω‖ := by
  set ρ₀ := lawP2 μ (fun _ : Ω => (0 : EuclideanSpace ℝ (Fin n)))
  set ρ := lawP2 μ (Θ.xAt (Fin.last N))
  refine ⟨‖C.g 0 ρ₀‖ + |L| * w2P ρ ρ₀, ?_⟩
  filter_upwards [hLT (Θ.xAt (Fin.last N)) (fun _ => 0)
    ((Θ.stronglyMeasurable_xAt _).mono (hD.le_terminal hT)) stronglyMeasurable_const
    (Θ.memLp_xAt _) (memLp_const 0)] with ω hω
  simp only [sub_zero] at hω
  have hg := norm_le_insert' (C.g (Θ.xAt (Fin.last N) ω) ρ) (C.g 0 ρ₀)
  have h0 : 0 ≤ ‖Θ.xAt (Fin.last N) ω‖ + w2P ρ ρ₀ := by
    have := w2P_nonneg ρ ρ₀
    positivity
  have hL' : L * (‖Θ.xAt (Fin.last N) ω‖ + w2P ρ ρ₀)
      ≤ |L| * ‖Θ.xAt (Fin.last N) ω‖ + |L| * w2P ρ ρ₀ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right (le_abs_self L) h0
  linarith

/-- **Dominated coefficients along the node states are square integrable**: if at every node `i`
the sum `|b| + |σ|_F + ‖h‖_{L²(ν)} + |f|` along `(tᵢ, Θᵢ, Law Θᵢ)` is dominated almost surely by a
square-integrable function, the coefficients along the node states are square integrable. -/
theorem evalMemLp_of_ae_le (hT : 0 ≤ T) (hJ : JointBorel T C)
    (h : ∀ i : Fin N, ∃ F : Ω → ℝ, MemLp F 2 μ ∧ ∀ᵐ ω ∂μ,
      ‖C.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))‖
        + ‖C.σ (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))‖
        + ‖C.h (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))‖
        + ‖C.f (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))‖ ≤ F ω) :
    Θ.EvalMemLp C T := by
  refine ⟨fun i a => ?_, fun i a => ?_, fun i c => ?_⟩ <;> obtain ⟨F, hF, hle⟩ := h i
  · refine hF.of_le ((adapted_evalB (Θ := Θ) hT hJ i a).mono (D.le_ambient _)).aestronglyMeasurable
      ?_
    filter_upwards [hle] with ω hω
    have h1 := PiLp.norm_apply_le
      (C.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))) a
    have h2 := norm_nonneg (C.σ (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i)))
    have h3 := norm_nonneg (C.h (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i)))
    have h4 := norm_nonneg (C.f (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i)))
    exact h1.trans (by linarith [Real.le_norm_self (F ω)])
  · refine hF.of_le ((adapted_evalS (Θ := Θ) hT hJ i a).mono (D.le_ambient _)).aestronglyMeasurable
      ?_
    filter_upwards [hle] with ω hω
    set σω := C.σ (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
    set hω' := C.h (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
    have h1 : ‖Θ.evalS C T i a ω‖ ≤ ‖(toLp 2 (σω, hω') : WithLp 2 _)‖ := by
      rw [← LinearIsometryEquiv.norm_map (integrandCoordEquiv ν (Fin n) (Fin d))]
      exact PiLp.norm_apply_le _ a
    have h2 : ‖(toLp 2 (σω, hω') : WithLp 2 _)‖ ≤ ‖σω‖ + ‖hω'‖ := by
      have hsq := WithLp.prod_norm_sq_eq_of_L2 (toLp 2 (σω, hω') : WithLp 2 _)
      simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hsq
      have ha := norm_nonneg σω
      have hb := norm_nonneg hω'
      have hx := norm_nonneg (toLp 2 (σω, hω') : WithLp 2 (_ × _))
      nlinarith [mul_nonneg ha hb]
    have hb := norm_nonneg (C.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i)))
    have hf := norm_nonneg (C.f (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i)))
    linarith [Real.le_norm_self (F ω)]
  · refine hF.of_le ((adapted_evalF (Θ := Θ) hT hJ i c).mono (D.le_ambient _)).aestronglyMeasurable
      ?_
    filter_upwards [hle] with ω hω
    have h1 := PiLp.norm_apply_le
      (C.f (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))) c
    have h2 := norm_nonneg (C.σ (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i)))
    have h3 := norm_nonneg (C.h (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i)))
    have h4 := norm_nonneg (C.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i)))
    exact h1.trans (by linarith [Real.le_norm_self (F ω)])

variable (hT : 0 ≤ T) (hJ : JointBorel T C) (hD : D.LeFiltration ℱ T)
include hT hJ hD

/-- **Assumption 2.3 at the nodes makes the coefficients along the node states square
integrable**: by `ae_sum_norm_le` they are dominated by a constant plus `|L|` times the sum of the
channel norms of the node state. -/
theorem evalMemLp_of_lipschitzAt (hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C) :
    Θ.EvalMemLp C T :=
  evalMemLp_of_ae_le hT hJ fun i => by
    obtain ⟨K, hK⟩ := ae_sum_norm_le (Θ := Θ) hD i (hL i i.isLt)
    exact ⟨_, (memLp_const K).add ((memLp_tupleNorm_nodeState (Θ := Θ) i).const_mul |L|), hK⟩

theorem memLp_evalB (hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C) (i : Fin N)
    (a : Fin n) : MemLp (Θ.evalB C T i a) 2 μ :=
  (evalMemLp_of_lipschitzAt hT hJ hD hL).b i a

theorem memLp_evalS (hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C) (i : Fin N)
    (a : Fin n) : MemLp (Θ.evalS C T i a) 2 μ :=
  (evalMemLp_of_lipschitzAt hT hJ hD hL).s i a

theorem memLp_evalF (hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C) (i : Fin N)
    (c : Fin m) : MemLp (Θ.evalF C T i c) 2 μ :=
  (evalMemLp_of_lipschitzAt hT hJ hD hL).f i c

/-- Under the terminal bound of Assumption 2.3 the terminal value along the terminal state is square
integrable. -/
theorem memLp_evalG (hLT : TerminalLipschitz ℱ μ T L C.g) (c : Fin m) :
    MemLp (Θ.evalG C c) 2 μ := by
  obtain ⟨K, hK⟩ := ae_norm_g_le (Θ := Θ) hT hD hLT
  refine (((memLp_const |K|).add ((Θ.memLp_xAt (Fin.last N)).norm.const_mul |L|))).of_le
    ((adapted_evalG (Θ := Θ) hJ c).mono (D.le_ambient _)).aestronglyMeasurable ?_
  filter_upwards [hK] with ω hω
  have h1 := PiLp.norm_apply_le
    (C.g (Θ.xAt (Fin.last N) ω) (lawP2 μ (Θ.xAt (Fin.last N)))) c
  calc ‖Θ.evalG C c ω‖ ≤ |K| + |L| * ‖Θ.xAt (Fin.last N) ω‖ := h1.trans (hω.trans (by
        linarith [le_abs_self K]))
    _ ≤ _ := Real.le_norm_self _

/-! ### Followers -/

variable {L : ℝ} (hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C)
  (hLT : TerminalLipschitz ℱ μ T L C.g)
include hL hLT

variable (Θ) in
/-- The coefficient values of `C` along the node states of `Θ` and their laws. -/
noncomputable def evalAlong : HVecCoeffData D n m where
  fwd a := ⟨fun i => Θ.evalB C T i a, fun i => Θ.evalS C T i a,
    fun i => memLp_evalB hT hJ hD hL i a, fun i => adapted_evalB hT hJ i a,
    fun i => memLp_evalS hT hJ hD hL i a, fun i => adapted_evalS hT hJ i a⟩
  bwd c := ⟨fun i => Θ.evalF C T i c, Θ.evalG C c, fun i => memLp_evalF hT hJ hD hL i c,
    fun i => adapted_evalF hT hJ i c, memLp_evalG hT hJ hD hLT c, adapted_evalG hJ c⟩

end MemLp

/-! ### The tuple with given coefficient values -/

section WithCoeff

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- The coefficient values of a vector tuple. -/
def _root_.APosteriori.CoupledFBSDEJ.HVecCoeffData.ofTuple : HVecCoeffData D n m :=
  ⟨fun a => ⟨(Θ.fwd a).b, (Θ.fwd a).s, (Θ.fwd a).memLp_b, (Θ.fwd a).adapted_b,
      (Θ.fwd a).memLp_s, (Θ.fwd a).adapted_s⟩,
    fun c => ⟨(Θ.bwd c).f, (Θ.bwd c).g, (Θ.bwd c).memLp_f, (Θ.bwd c).adapted_f,
      (Θ.bwd c).memLp_g, (Θ.bwd c).adapted_g⟩⟩

/-- The vector tuple with the state `(X, Y, Z, M)` of `Θ` and the coefficient values `cd`. -/
def withCoeff (cd : HVecCoeffData D n m) : HVecTuple D n m where
  fwd a := { Θ.fwd a with
    b := (cd.fwd a).b
    s := (cd.fwd a).s
    memLp_b := (cd.fwd a).memLp_b
    adapted_b := (cd.fwd a).adapted_b
    memLp_s := (cd.fwd a).memLp_s
    adapted_s := (cd.fwd a).adapted_s }
  bwd c := { Θ.bwd c with
    f := (cd.bwd c).f
    g := (cd.bwd c).g
    memLp_f := (cd.bwd c).memLp_f
    adapted_f := (cd.bwd c).adapted_f
    memLp_g := (cd.bwd c).memLp_g
    adapted_g := (cd.bwd c).adapted_g }

end WithCoeff

section Following

variable {C T} {ℱ : Filtration ℝ mΩ} {L : ℝ} (hT : 0 ≤ T) (hJ : JointBorel T C)
  (hD : D.LeFiltration ℱ T) (hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C)
  (hLT : TerminalLipschitz ℱ μ T L C.g)

/-- The vector tuple with the state of `Θ` and the coefficients `C` read along it. -/
noncomputable def following : HVecTuple D n m :=
  Θ.withCoeff (evalAlong Θ hT hJ hD hL hLT)

/-- The follower of `Θ` follows `C`. -/
theorem follows_following : (Θ.following hT hJ hD hL hLT).Follows C T where
  b _ _ := rfl
  s _ _ := rfl
  f _ _ := rfl
  g _ := rfl

/-- The scheme-following tuple of a vector candidate, read with the coefficients `C` along its
own node states. -/
noncomputable def auxFollowing : HVecTuple D n m :=
  Θ.aux (evalAlong (Θ.aux (HVecCoeffData.ofTuple Θ)) hT hJ hD hL hLT)

/-- The scheme-following tuple read with the coefficients follows them. -/
theorem follows_auxFollowing : (Θ.auxFollowing hT hJ hD hL hLT).Follows C T where
  b _ _ := rfl
  s _ _ := rfl
  f _ _ := rfl
  g _ := rfl

end Following

end HVecTuple

end APosteriori.CoupledFBSDEJ
