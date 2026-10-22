/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecFollows

/-!
# The squared Lipschitz bounds of the vector model from Assumption 2.3 at the nodes

Let two vector tuples with integrands in `ℝᵈ ⊕₂ L²(ν)` follow the coefficients `C` on the grid
`t_i = i T / N`, and let the node σ-algebras of the drivers lie inside the filtration `ℱ` at the
nodes. Then the node states `Θᵢ, Θ'ᵢ` are diagonal inputs at `t_i`, and Assumption 2.3, interior,
at `t_i` bounds the sum of the coefficient differences almost surely,

`S = |δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)} + W₂(μᵢ, μ'ᵢ))`,

with `μᵢ, μ'ᵢ` the laws of the node states and `W₂` for the Hilbert norm of `H`. Squaring, with
`(|δX| + |δY| + |δZ|_F + ‖δU‖)² ≤ 4 |δΘᵢ|²_H` and `(x + w)² ≤ 2x² + 2w²`,

`S² ≤ L² (8 |δΘᵢ|²_H + 2 W₂(μᵢ, μ'ᵢ)²)`,

and Lemma 2.6, `W₂(μᵢ, μ'ᵢ)² ≤ E|δΘᵢ|²_H`, gives `E S² ≤ 10 L² E|δΘᵢ|²_H`. The drift energy
`∑ₐ E|δb_{a,i}|² = E|δb|²`, the forward-integrand energy
`∑ₐ E‖δs_{a,i}‖² = E(|δσ|²_F + ‖δh‖²_{L²(ν; ℝⁿ)})` and the driver energy `∑_c E|δf_{c,i}|² = E|δf|²`
are each at most `E S²`, and `E|δΘᵢ|²_H` is the node error energy of the vector model. At the
terminal node, the terminal bound of Assumption 2.3 and `W₂(Law X_N, Law X'_N)² ≤ E|δX_N|²` give
`∑_c E|δg_c|² ≤ 4 L² E|δX_N|²`. So the squared Lipschitz bounds of the vector model hold with the
constant `10 L²`, which also covers the terminal constant `4 L²`.

## Main definitions

* `HVecTuple.coeffDiffSum` — the sum `|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf|` along two node states.

## Main statements

* `sq_le_of_le_mul_add`, `sq_le_of_le_mul_add_terminal` — the squared form of the bounds.
* `HVecTuple.sum_sq_evalB_sub`, `HVecTuple.sum_norm_sq_evalS_sub`, `HVecTuple.sum_sq_evalF_sub`,
  `HVecTuple.sum_sq_evalG_sub` — the coefficient energies of the coordinates.
* `HVecTuple.integral_le_of_le_coeffDiffSum_sq` — `E F ≤ 10 L² E|δΘᵢ|²_H` for `F ≤ S²`.
* `HVecTuple.sum_norm_dg_sq_le_of_follows` — the terminal bound with constant `4 L²`.
* `HVecTuple.lipschitzDiff_of_follows` — the squared Lipschitz bounds with constant `10 L²` for
  tuples following `C`, from Assumption 2.3 at the nodes and the terminal bound of Assumption 2.3.
-/

open MeasureTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### The squared form of the bounds -/

/-- **The interior bound squared**: `X ≤ S²`, `0 ≤ S ≤ L (t + w)` and `t² ≤ 4 c` give
`X ≤ L² (8 c + 2 w²)`. -/
theorem sq_le_of_le_mul_add {X S L t w c : ℝ} (hX : X ≤ S ^ 2) (hS0 : 0 ≤ S)
    (hS : S ≤ L * (t + w)) (htc : t ^ 2 ≤ 4 * c) :
    X ≤ L ^ 2 * (8 * c + 2 * w ^ 2) := by
  have h1 : S ^ 2 ≤ (L * (t + w)) ^ 2 := pow_le_pow_left₀ hS0 hS 2
  have h2 : (t + w) ^ 2 ≤ 8 * c + 2 * w ^ 2 := by nlinarith [sq_nonneg (t - w)]
  calc X ≤ (L * (t + w)) ^ 2 := hX.trans h1
    _ = L ^ 2 * (t + w) ^ 2 := by ring
    _ ≤ L ^ 2 * (8 * c + 2 * w ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg L)

/-- **The terminal bound squared**: `X ≤ S²` and `0 ≤ S ≤ L (t + w)` give
`X ≤ L² (2 t² + 2 w²)`. -/
theorem sq_le_of_le_mul_add_terminal {X S L t w : ℝ} (hX : X ≤ S ^ 2) (hS0 : 0 ≤ S)
    (hS : S ≤ L * (t + w)) :
    X ≤ L ^ 2 * (2 * t ^ 2 + 2 * w ^ 2) := by
  have h1 : S ^ 2 ≤ (L * (t + w)) ^ 2 := pow_le_pow_left₀ hS0 hS 2
  have h2 : (t + w) ^ 2 ≤ 2 * t ^ 2 + 2 * w ^ 2 := by nlinarith [sq_nonneg (t - w)]
  calc X ≤ (L * (t + w)) ^ 2 := hX.trans h1
    _ = L ^ 2 * (t + w) ^ 2 := by ring
    _ ≤ L ^ 2 * (2 * t ^ 2 + 2 * w ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg L)

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  (Θ Θ' : HVecTuple D n m) (C : Coeffs ν n m d) (T : ℝ)

/-! ### The coefficient energies of the coordinates -/

/-- The sum `|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf|` of the coefficient differences at `t_i` along
the node states `Θᵢ, Θ'ᵢ` and their laws. -/
noncomputable def coeffDiffSum (i : Fin N) (ω : Ω) : ℝ :=
  ‖C.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      - C.b (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖
    + ‖C.σ (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      - C.σ (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖
    + ‖C.h (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      - C.h (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖
    + ‖C.f (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      - C.f (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖

theorem coeffDiffSum_nonneg (i : Fin N) (ω : Ω) : 0 ≤ Θ.coeffDiffSum Θ' C T i ω := by
  unfold coeffDiffSum
  positivity

/-- The drift energy of the coordinates is the squared norm of the drift difference:
`∑ₐ (b_a − b'_a)² = |δb|²`. -/
theorem sum_sq_evalB_sub (i : Fin N) (ω : Ω) :
    ∑ a, (Θ.evalB C T i a ω - Θ'.evalB C T i a ω) ^ 2
      = ‖C.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
        - C.b (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [evalB, Real.norm_eq_abs, sq_abs]

/-- The driver energy of the coordinates is the squared norm of the driver difference:
`∑_c (f_c − f'_c)² = |δf|²`. -/
theorem sum_sq_evalF_sub (i : Fin N) (ω : Ω) :
    ∑ c, (Θ.evalF C T i c ω - Θ'.evalF C T i c ω) ^ 2
      = ‖C.f (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
        - C.f (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [evalF, Real.norm_eq_abs, sq_abs]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The terminal energy of the coordinates is the squared norm of the terminal difference:
`∑_c (g_c − g'_c)² = |δg_T|²`. -/
theorem sum_sq_evalG_sub (ω : Ω) :
    ∑ c, (Θ.evalG C c ω - Θ'.evalG C c ω) ^ 2
      = ‖C.g (Θ.xAt (Fin.last N) ω) (lawP2 μ (Θ.xAt (Fin.last N)))
        - C.g (Θ'.xAt (Fin.last N) ω) (lawP2 μ (Θ'.xAt (Fin.last N)))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [evalG, Real.norm_eq_abs, sq_abs]

/-- The forward-integrand energy of the coordinates is the energy of the diffusion and jump
differences: `∑ₐ ‖s_a − s'_a‖² = |δσ|²_F + ‖δh‖²_{L²(ν; ℝⁿ)}`. -/
theorem sum_norm_sq_evalS_sub (i : Fin N) (ω : Ω) :
    ∑ a, ‖Θ.evalS C T i a ω - Θ'.evalS C T i a ω‖ ^ 2
      = ‖C.σ (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
          - C.σ (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖ ^ 2
        + ‖C.h (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
          - C.h (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖ ^ 2 := by
  rw [norm_sq_add_norm_sq_eq_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [evalS, evalS, integrandCoord_sub]

/-! ### Integration against the node error energy -/

variable {Θ Θ' C T} {ℱ : Filtration ℝ mΩ} {L : ℝ}

/-- **The node Lipschitz bound integrated**: under Assumption 2.3, interior, at `t_i` and with the
node σ-algebra inside `ℱ_{t_i}`, an integrable `F ≤ S²`, `S = |δb| + |δσ|_F + ‖δh‖ + |δf|` along
the node states, has `E F ≤ 10 L² (E|δXᵢ|² + E|δYᵢ|² + ∑_c E‖δZ_{c,i}‖²)`. -/
theorem integral_le_of_le_coeffDiffSum_sq (hD : D.LeFiltration ℱ T) (i : Fin N)
    (hL : DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C) {F : Ω → ℝ} (hF : Integrable F μ)
    (h : ∀ ω, F ω ≤ Θ.coeffDiffSum Θ' C T i ω ^ 2) :
    ∫ ω, F ω ∂μ ≤ 10 * L ^ 2 * Θ.errNode Θ' i := by
  set w := w2H (lawP2 μ (Θ.nodeState i)) (lawP2 μ (Θ'.nodeState i)) with hw_def
  have hw := w2H_nonneg (lawP2 μ (Θ.nodeState i)) (lawP2 μ (Θ'.nodeState i))
  have hae : ∀ᵐ ω ∂μ, F ω
      ≤ L ^ 2 * (8 * channelSq (Θ.nodeState i ω - Θ'.nodeState i ω) + 2 * w ^ 2) := by
    filter_upwards [hL (Θ.nodeState i) (Θ'.nodeState i)
      ((Θ.stronglyMeasurable_nodeState i).mono (hD.le_node i))
      ((Θ'.stronglyMeasurable_nodeState i).mono (hD.le_node i)) (Θ.memLp_nodeState i)
      (Θ'.memLp_nodeState i)] with ω hω
    exact sq_le_of_le_mul_add (h ω) (Θ.coeffDiffSum_nonneg Θ' C T i ω) hω (tupleNorm_sq_le _)
  have hcs := Θ.integrable_channelSq_nodeState_sub Θ' i
  have hR : Integrable (fun ω =>
      L ^ 2 * (8 * channelSq (Θ.nodeState i ω - Θ'.nodeState i ω) + 2 * w ^ 2)) μ :=
    ((hcs.const_mul 8).add (integrable_const _)).const_mul _
  have hint : ∫ ω, L ^ 2 * (8 * channelSq (Θ.nodeState i ω - Θ'.nodeState i ω) + 2 * w ^ 2) ∂μ
      = L ^ 2 * (8 * Θ.errNode Θ' i + 2 * w ^ 2) := by
    rw [integral_const_mul, integral_add (hcs.const_mul 8) (integrable_const _),
      integral_const_mul, Θ.integral_channelSq_nodeState_sub Θ' i, integral_const]
    simp
  have hW := Θ.w2H_nodeState_sq_le Θ' i
  rw [← hw_def] at hW
  calc ∫ ω, F ω ∂μ ≤ L ^ 2 * (8 * Θ.errNode Θ' i + 2 * w ^ 2) :=
        (integral_mono_ae hF hR hae).trans hint.le
    _ ≤ 10 * L ^ 2 * Θ.errNode Θ' i := by nlinarith [sq_nonneg L]

/-! ### The squared Lipschitz bounds -/

/-- **The terminal bound of Assumption 2.3 gives the terminal squared Lipschitz bound with constant
`4 L²`**: for two vector tuples following `C`, `T ≥ 0`, with the terminal σ-algebra of the drivers
inside `ℱ_T`, `∑_c E|δg_c|² ≤ 4 L² E|δX_N|²`. -/
theorem sum_norm_dg_sq_le_of_follows (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)
    (hLT : TerminalLipschitz ℱ μ T L C.g) (h₁ : Θ.Follows C T) (h₂ : Θ'.Follows C T) :
    ∑ c, ‖(Θ.bwdTuple c).dg (Θ'.bwdTuple c)‖ ^ 2 ≤ 4 * L ^ 2 * Θ.eX Θ' (Fin.last N) := by
  have hI : ∀ c, Integrable (fun ω => ((Θ.bwd c).g ω - (Θ'.bwd c).g ω) ^ 2) μ := fun c =>
    ((Θ.bwd c).memLp_g.sub (Θ'.bwd c).memLp_g).integrable_sq
  have heq : ∑ c, ‖(Θ.bwdTuple c).dg (Θ'.bwdTuple c)‖ ^ 2
      = ∫ ω, ∑ c, ((Θ.bwd c).g ω - (Θ'.bwd c).g ω) ^ 2 ∂μ := by
    rw [integral_finsetSum _ fun c _ => hI c]
    exact Finset.sum_congr rfl fun c _ => (Θ.bwdTuple c).norm_dg_sq (Θ'.bwdTuple c)
  rw [heq]
  set w := w2P (lawP2 μ (Θ.xAt (Fin.last N))) (lawP2 μ (Θ'.xAt (Fin.last N))) with hw_def
  have hw := w2P_nonneg (lawP2 μ (Θ.xAt (Fin.last N))) (lawP2 μ (Θ'.xAt (Fin.last N)))
  have hae : ∀ᵐ ω ∂μ, ∑ c, ((Θ.bwd c).g ω - (Θ'.bwd c).g ω) ^ 2
      ≤ L ^ 2 * (2 * ‖Θ.xAt (Fin.last N) ω - Θ'.xAt (Fin.last N) ω‖ ^ 2 + 2 * w ^ 2) := by
    filter_upwards [hLT (Θ.xAt (Fin.last N)) (Θ'.xAt (Fin.last N))
      ((Θ.stronglyMeasurable_xAt _).mono (hD.le_terminal hT))
      ((Θ'.stronglyMeasurable_xAt _).mono (hD.le_terminal hT)) (Θ.memLp_xAt _)
      (Θ'.memLp_xAt _)] with ω hω
    simp only [h₁.g, h₂.g]
    rw [Θ.sum_sq_evalG_sub Θ']
    exact sq_le_of_le_mul_add_terminal le_rfl (norm_nonneg _) hω
  have hX : Integrable (fun ω => ‖Θ.xAt (Fin.last N) ω - Θ'.xAt (Fin.last N) ω‖ ^ 2) μ :=
    integrable_norm_sq_of_memLp ((Θ.memLp_xAt _).sub (Θ'.memLp_xAt _))
  have hR : Integrable (fun ω =>
      L ^ 2 * (2 * ‖Θ.xAt (Fin.last N) ω - Θ'.xAt (Fin.last N) ω‖ ^ 2 + 2 * w ^ 2)) μ :=
    ((hX.const_mul 2).add (integrable_const _)).const_mul _
  have hint : ∫ ω, L ^ 2 * (2 * ‖Θ.xAt (Fin.last N) ω - Θ'.xAt (Fin.last N) ω‖ ^ 2
      + 2 * w ^ 2) ∂μ = L ^ 2 * (2 * Θ.eX Θ' (Fin.last N) + 2 * w ^ 2) := by
    rw [integral_const_mul, integral_add (hX.const_mul 2) (integrable_const _),
      integral_const_mul, Θ.integral_norm_xAt_sub_sq Θ', integral_const]
    simp
  have hW := Θ.w2P_xAt_sq_le Θ' (Fin.last N)
  rw [← hw_def] at hW
  have hX0 := Θ.eX_nonneg Θ' (Fin.last N)
  calc ∫ ω, ∑ c, ((Θ.bwd c).g ω - (Θ'.bwd c).g ω) ^ 2 ∂μ
      ≤ L ^ 2 * (2 * Θ.eX Θ' (Fin.last N) + 2 * w ^ 2) :=
        (integral_mono_ae (integrable_finsetSum _ fun c _ => hI c) hR hae).trans hint.le
    _ ≤ 4 * L ^ 2 * Θ.eX Θ' (Fin.last N) := by nlinarith [sq_nonneg L]

/-- **Assumption 2.3 at the nodes gives the squared Lipschitz bounds of the vector model**: for
two vector tuples following `C` on the grid `t_i = i T / N`, `T ≥ 0`, with the node σ-algebras of
the drivers inside `ℱ`, the interior bound of Assumption 2.3 with constant `L` at every node
`t_i`, `i < N`, and the terminal bound of Assumption 2.3 with constant `L` give the squared
Lipschitz bounds of the vector model with the constant `10 L²`: the drift, forward-integrand and
driver energies at the node `i` are at most `10 L²` times the node error energy, and the terminal
energy at most `10 L²` times the terminal forward error energy. -/
theorem lipschitzDiff_of_follows (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)
    (hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C)
    (hLT : TerminalLipschitz ℱ μ T L C.g) (h₁ : Θ.Follows C T) (h₂ : Θ'.Follows C T) :
    Θ.LipschitzDiff Θ' (10 * L ^ 2) where
  b i := by
    have hI : ∀ a, Integrable (fun ω => ((Θ.fwd a).b i ω - (Θ'.fwd a).b i ω) ^ 2) μ := fun a =>
      (((Θ.fwd a).memLp_b i).sub ((Θ'.fwd a).memLp_b i)).integrable_sq
    have heq : ∑ a, ‖(Θ.fwdTuple a).db (Θ'.fwdTuple a) i‖ ^ 2
        = ∫ ω, ∑ a, ((Θ.fwd a).b i ω - (Θ'.fwd a).b i ω) ^ 2 ∂μ := by
      rw [integral_finsetSum _ fun a _ => hI a]
      exact Finset.sum_congr rfl fun a _ => (Θ.fwdTuple a).norm_db_sq (Θ'.fwdTuple a) i
    rw [heq]
    refine integral_le_of_le_coeffDiffSum_sq hD i (hL i i.isLt)
      (integrable_finsetSum _ fun a _ => hI a) fun ω => ?_
    simp only [h₁.b, h₂.b]
    rw [Θ.sum_sq_evalB_sub Θ']
    unfold coeffDiffSum
    have := norm_nonneg (C.σ (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      - C.σ (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i)))
    have := norm_nonneg (C.h (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      - C.h (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i)))
    have := norm_nonneg (C.f (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      - C.f (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i)))
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  s i := by
    have hI : ∀ a, Integrable (fun ω => ‖(Θ.fwd a).s i ω - (Θ'.fwd a).s i ω‖ ^ 2) μ := fun a =>
      integrable_norm_sq_of_memLp (((Θ.fwd a).memLp_s i).sub ((Θ'.fwd a).memLp_s i))
    have heq : ∑ a, (Θ.fwdTuple a).eδs (Θ'.fwdTuple a) i
        = ∫ ω, ∑ a, ‖(Θ.fwd a).s i ω - (Θ'.fwd a).s i ω‖ ^ 2 ∂μ := by
      rw [integral_finsetSum _ fun a _ => hI a]
      rfl
    rw [heq]
    refine integral_le_of_le_coeffDiffSum_sq hD i (hL i i.isLt)
      (integrable_finsetSum _ fun a _ => hI a) fun ω => ?_
    simp only [h₁.s, h₂.s]
    rw [Θ.sum_norm_sq_evalS_sub Θ']
    unfold coeffDiffSum
    set b := ‖C.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      - C.b (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖
    set σ := ‖C.σ (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      - C.σ (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖
    set h := ‖C.h (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      - C.h (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖
    set f := ‖C.f (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      - C.f (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖
    have hb : 0 ≤ b := norm_nonneg _
    have hσ : 0 ≤ σ := norm_nonneg _
    have hh : 0 ≤ h := norm_nonneg _
    have hf : 0 ≤ f := norm_nonneg _
    nlinarith [mul_nonneg hσ hh, mul_nonneg hb hσ, mul_nonneg hb hh, mul_nonneg hb hf,
      mul_nonneg hσ hf, mul_nonneg hh hf]
  f i := by
    have hI : ∀ c, Integrable (fun ω => ((Θ.bwd c).f i ω - (Θ'.bwd c).f i ω) ^ 2) μ := fun c =>
      (((Θ.bwd c).memLp_f i).sub ((Θ'.bwd c).memLp_f i)).integrable_sq
    have heq : ∑ c, ‖(Θ.bwdTuple c).df (Θ'.bwdTuple c) i‖ ^ 2
        = ∫ ω, ∑ c, ((Θ.bwd c).f i ω - (Θ'.bwd c).f i ω) ^ 2 ∂μ := by
      rw [integral_finsetSum _ fun c _ => hI c]
      exact Finset.sum_congr rfl fun c _ => (Θ.bwdTuple c).norm_df_sq (Θ'.bwdTuple c) i
    rw [heq]
    refine integral_le_of_le_coeffDiffSum_sq hD i (hL i i.isLt)
      (integrable_finsetSum _ fun c _ => hI c) fun ω => ?_
    simp only [h₁.f, h₂.f]
    rw [Θ.sum_sq_evalF_sub Θ']
    unfold coeffDiffSum
    have := norm_nonneg (C.σ (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      - C.σ (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i)))
    have := norm_nonneg (C.h (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      - C.h (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i)))
    have := norm_nonneg (C.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      - C.b (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i)))
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  g := (sum_norm_dg_sq_le_of_follows hT hD hLT h₁ h₂).trans (mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg L]) (Θ.eX_nonneg Θ' (Fin.last N)))

end HVecTuple

end APosteriori.CoupledFBSDEJ
