/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecLipschitz
import APosteriori.HVecHomotopy
import APosteriori.CoupledFBSDEJ.HGridVectorStateSpace
import APosteriori.CoupledFBSDEJ.HGridHomotopy

/-!
# The scheme of the coefficients with a source, and the continuation identity

Let the drivers of the discrete scheme carry integrands in `ℝᵈ ⊕₂ L²(ν)` and let `C` be
coefficients on the tuple space `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`. A vector tuple `Θ` solves the
scheme of `C` on the grid `t_i = i T / N` with a source `s` — square-integrable adapted
perturbation data `(χ, γ, φ, ζ)` — when the Euler relations (3.1)–(3.2) hold with the coefficients
evaluated at the nodes along the node states of `Θ` and their laws, and the source in the
perturbation slots of (3.3)–(3.4):

`ΔX_{a,i} = (b_{a,i} + χ_{a,i}) τ + Iᵢ (s_{a,i} + γ_{a,i})`,
`ΔY_{c,i} = −(f_{c,i} − φ_{c,i}) τ + Iᵢ Z_{c,i} + ΔM_{c,i}`,   `Y_{c,N} = g_c + ζ_c`.

The relation only sees the state `(X, Y, Z, M)` of `Θ`, not its coefficient fields. Under the joint
Borel measurability of §2.3 and the Lipschitz halves of the node conditions it is the perturbed
scheme of the follower of `Θ`, and with the zero source it makes the follower an exact solution
following `C`.

The source of the continuation step is read from coefficients `C'` along the state of a tuple: the
drift and forward integrand of `C'` in the forward slots, the negated driver and the terminal value
in the backward slots. For the homotopy `C_λ = (1 − λ) C₀ + λ C₁` and `C' = κ (C₁ − C₀)`,

`Θ` solves `C_{λ+κ}` with source `s`  ⟺  `Θ` solves `C_λ` with source `s + κ δG(Θ)`,

the continuation identity of Lemma A.2. The source seen along two tuples differs by at most the
Lipschitz constant `L'` of `C'` times the state difference: at the node `i` the defect energy is at
most `10 L'² E|δΘᵢ|²_H` (Assumption 2.3 at `t_i` with Lemma 2.6), and the terminal energy at most
`4 L'² E|δX_N|²`.

## Main definitions

* `HVecTuple.Solves` — the scheme of `C` with a source.
* `HVecTuple.sourceOf` — the source read from coefficients along the state of a tuple.
* `HVecPert.AEEq` — sources almost everywhere.

## Main statements

* `HVecTuple.solves_iff` — the scheme with a source is the perturbed scheme of the follower.
* `HVecTuple.isScheme_following_of_solves_zero` — with the zero source, the follower is an exact
  solution.
* `HVecTuple.solves_of_isPerturbedScheme` — a perturbed tuple following `C` solves the scheme of
  `C` with its perturbation data as source.
* `HVecTuple.evalB_lincomb`, `HVecTuple.evalS_lincomb`, `HVecTuple.evalF_lincomb`,
  `HVecTuple.evalG_lincomb` — the evaluations are linear in the coefficients.
* `HVecTuple.solves_interp_add_iff` — the continuation identity.
* `HVecTuple.Solves.congr_source`, `HVecTuple.sourceOf_congr` — the scheme and the source along
  almost everywhere equal data.
* `HVecTuple.pnode_sourceOf_sub_le`, `HVecTuple.pζ_sourceOf_sub_le` — the source difference
  through the error energies.
-/

open MeasureTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec APosteriori APosteriori.OneStep

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### Sources almost everywhere -/

namespace HVecPert
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N n m : ℕ} {D : HGridDrivers μ N H}

/-- Two vector perturbations agree almost everywhere in every slot. -/
structure AEEq (p q : HVecPert D n m) : Prop where
  χ : ∀ a i, (p.fwd a).χ i =ᵐ[μ] (q.fwd a).χ i
  γ : ∀ a i, (p.fwd a).γ i =ᵐ[μ] (q.fwd a).γ i
  φ : ∀ c i, (p.bwd c).φ i =ᵐ[μ] (q.bwd c).φ i
  ζ : ∀ c, (p.bwd c).ζ =ᵐ[μ] (q.bwd c).ζ

theorem AEEq.symm {p q : HVecPert D n m} (h : p.AEEq q) : q.AEEq p :=
  ⟨fun a i => (h.χ a i).symm, fun a i => (h.γ a i).symm, fun c i => (h.φ c i).symm,
    fun c => (h.ζ c).symm⟩

theorem AEEq.add_left {p q : HVecPert D n m} (h : p.AEEq q) (s : HVecPert D n m) :
    (s + p).AEEq (s + q) where
  χ a i := by filter_upwards [h.χ a i] with ω hω; simp [hω]
  γ a i := by filter_upwards [h.γ a i] with ω hω; simp [hω]
  φ c i := by filter_upwards [h.φ c i] with ω hω; simp [hω]
  ζ c := by filter_upwards [h.ζ c] with ω hω; simp [hω]

/-- Almost everywhere equal integrand defects are equal as integrands in `L²`. -/
theorem AEEq.γv_eq {p q : HVecPert D n m} (h : p.AEEq q) (a : Fin n) (i : Fin N) :
    (p.fwd a).γv i = (q.fwd a).γv i :=
  toLpMeas_congr _ _ _ _ _ (h.γ a i)

end HVecPert

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}

/-! ### The scheme with a source -/

/-- **`Θ` solves the scheme of the coefficients `C` on the grid `t_i = i T / N` with the source
`s`**: on every coordinate the Euler relations with the coefficients evaluated at the nodes along
the node states of `Θ` and their laws, and the source in the perturbation slots. The forward
increment of the coordinate `a` is `Iᵢ (Sᵢ + γ_{a,i})`, where `Sᵢ` is the square-integrable
`ℱᵢ`-measurable integrand almost everywhere equal to the evaluated forward integrand. -/
structure Solves (C : Coeffs ν n m d) (T : ℝ) (s : HVecPert D n m) (Θ : HVecTuple D n m) :
    Prop where
  forward : ∀ i a, ∃ S : lpMeas (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)) ℝ
      (D.ℱ i.castSucc) 2 μ,
    ((S : Lp (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)) 2 μ) : Ω → _) =ᵐ[μ]
      Θ.evalS C T i a ∧
      (Θ.fwd a).X i.succ =ᵐ[μ] fun ω => (Θ.fwd a).X i.castSucc ω
        + D.τ * (Θ.evalB C T i a ω + (s.fwd a).χ i ω)
        + (D.step i).incrFun (S + (s.fwd a).γv i) ω
  backward : ∀ i c, (Θ.bwd c).Y i.succ =ᵐ[μ] fun ω => (Θ.bwd c).Y i.castSucc ω
      - D.τ * (Θ.evalF C T i c ω - (s.bwd c).φ i ω) + (D.step i).incrFun ((Θ.bwd c).Zv i) ω
      + ((Θ.bwd c).M i.succ ω - (Θ.bwd c).M i.castSucc ω)
  terminal : ∀ c, (Θ.bwd c).Y (Fin.last N) =ᵐ[μ] fun ω => Θ.evalG C c ω + (s.bwd c).ζ ω

variable {C : Coeffs ν n m d} {T L : ℝ} {ℱ : Filtration ℝ mΩ} {Θ : HVecTuple D n m}
  {s : HVecPert D n m}

/-- **The scheme with a source is the perturbed scheme of the follower**: under the joint Borel
measurability of §2.3 and the Lipschitz halves of the node conditions, `Θ` solves the scheme of `C`
with source `s` if and only if the tuple with the state of `Θ` and the coefficients `C` read along
it solves the scheme perturbed by `s`. -/
theorem solves_iff (hT : 0 ≤ T) (hC : NodeLipschitz ℱ μ T N L C) (hD : D.LeFiltration ℱ T) :
    Θ.Solves C T s ↔ (Θ.following hT hC.jointBorel hD hC.lipschitz
      hC.terminalLipschitz).IsPerturbedScheme s := by
  constructor
  · intro h
    refine ⟨fun a i => ?_, fun c => ⟨fun i => h.backward i c, h.terminal c⟩⟩
    obtain ⟨S, hS, hX⟩ := h.forward i a
    have e : ((Θ.following hT hC.jointBorel hD hC.lipschitz hC.terminalLipschitz).fwd a).sv i
        = S := (eq_toLpMeas_of_ae_eq S (memLp_evalS hT hC.jointBorel hD hC.lipschitz i a)
          (adapted_evalS hT hC.jointBorel i a) hS).symm
    change _ =ᵐ[μ] fun ω => _ + D.τ * (Θ.evalB C T i a ω + _) + _
    rw [e]
    exact hX
  · intro h
    exact ⟨fun i a => ⟨_, (memLp_evalS (Θ := Θ) hT hC.jointBorel hD hC.lipschitz i a).coeFn_toLp,
      h.fwd a i⟩, fun i c => (h.bwd c).backward i, fun c => (h.bwd c).terminal⟩

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- A vector tuple solving the scheme with the zero perturbation data is an exact solution. -/
theorem IsPerturbedScheme.isScheme_of_zero {Θ' : HVecTuple D n m}
    (h : Θ'.IsPerturbedScheme HVecPert.zero) : Θ'.IsScheme :=
  ⟨fun a => (Θ'.fwd a).isPerturbed_zero_iff.mp (h.fwd a),
    fun c => (Θ'.bwd c).isPerturbed_zero_iff.mp (h.bwd c)⟩

/-- **With the zero source, the follower is an exact solution following `C`.** -/
theorem isScheme_following_of_solves_zero (hT : 0 ≤ T) (hC : NodeLipschitz ℱ μ T N L C)
    (hD : D.LeFiltration ℱ T) (h : Θ.Solves C T HVecPert.zero) :
    (Θ.following hT hC.jointBorel hD hC.lipschitz hC.terminalLipschitz).IsScheme
      ∧ (Θ.following hT hC.jointBorel hD hC.lipschitz hC.terminalLipschitz).Follows C T :=
  ⟨((solves_iff hT hC hD).mp h).isScheme_of_zero, Θ.follows_following _ _ _ _ _⟩

/-- **A perturbed tuple following `C` solves the scheme of `C` with its perturbation data as
source.** -/
theorem solves_of_isPerturbedScheme {Θ' : HVecTuple D n m} (h : Θ'.IsPerturbedScheme s)
    (hf : Θ'.Follows C T) : Θ'.Solves C T s where
  forward i a := ⟨(Θ'.fwd a).sv i, by rw [← hf.s i a]; exact ((Θ'.fwd a).memLp_s i).coeFn_toLp,
    by
      filter_upwards [h.fwd a i] with ω hω
      rw [hω, hf.b i a]⟩
  backward i c := by
    filter_upwards [(h.bwd c).backward i] with ω hω
    rw [hω, hf.f i c]
  terminal c := by
    filter_upwards [(h.bwd c).terminal] with ω hω
    rw [hω, hf.g c]

/-! ### The evaluations of a linear combination -/

section Lincomb

variable (Θ) (C₀ C₁ : Coeffs ν n m d) (a₀ a₁ : ℝ) (T)

/-- The drift of a linear combination of coefficients is the linear combination of the drifts. -/
theorem evalB_lincomb (i : Fin N) (a : Fin n) (ω : Ω) :
    Θ.evalB (C₀.lincomb C₁ a₀ a₁) T i a ω = a₀ * Θ.evalB C₀ T i a ω + a₁ * Θ.evalB C₁ T i a ω :=
  rfl

/-- The driver of a linear combination of coefficients is the linear combination of the drivers. -/
theorem evalF_lincomb (i : Fin N) (c : Fin m) (ω : Ω) :
    Θ.evalF (C₀.lincomb C₁ a₀ a₁) T i c ω = a₀ * Θ.evalF C₀ T i c ω + a₁ * Θ.evalF C₁ T i c ω :=
  rfl

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The terminal value of a linear combination of coefficients is the linear combination of the
terminal values. -/
theorem evalG_lincomb (c : Fin m) (ω : Ω) :
    Θ.evalG (C₀.lincomb C₁ a₀ a₁) c ω = a₀ * Θ.evalG C₀ c ω + a₁ * Θ.evalG C₁ c ω :=
  rfl

/-- The forward integrand of a linear combination of coefficients is the linear combination of the
forward integrands. -/
theorem evalS_lincomb (i : Fin N) (a : Fin n) (ω : Ω) :
    Θ.evalS (C₀.lincomb C₁ a₀ a₁) T i a ω = a₀ • Θ.evalS C₀ T i a ω + a₁ • Θ.evalS C₁ T i a ω := by
  simp only [evalS]
  conv_rhs => rw [← PiLp.smul_apply, ← PiLp.smul_apply, ← PiLp.add_apply, ← map_smul,
    ← map_smul, ← map_add, ← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add]
  rfl

end Lincomb

/-! ### The source read from coefficients -/

variable (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)

/-- **The source read from the coefficients `C'` along the state of `Θ`**: the drift and forward
integrand of `C'` evaluated at the nodes along the node states of `Θ` and their laws in the
forward slots, the negated driver and the terminal value of `C'` in the backward slots. -/
noncomputable def sourceOf {C' : Coeffs ν n m d} (hC' : NodeLipschitz ℱ μ T N L C')
    (Θ : HVecTuple D n m) : HVecPert D n m where
  fwd a := ⟨fun i => Θ.evalB C' T i a, fun i => Θ.evalS C' T i a,
    fun i => memLp_evalB hT hC'.jointBorel hD hC'.lipschitz i a,
    fun i => adapted_evalB hT hC'.jointBorel i a,
    fun i => memLp_evalS hT hC'.jointBorel hD hC'.lipschitz i a,
    fun i => adapted_evalS hT hC'.jointBorel i a⟩
  bwd c := ⟨fun i ω => -Θ.evalF C' T i c ω, Θ.evalG C' c,
    fun i => (memLp_evalF hT hC'.jointBorel hD hC'.lipschitz i c).neg,
    fun i => (adapted_evalF hT hC'.jointBorel i c).neg,
    memLp_evalG hT hC'.jointBorel hD hC'.terminalLipschitz c, adapted_evalG hC'.jointBorel c⟩

/-- **The continuation identity** (Lemma A.2): `Θ` solves the scheme of `C_{λ+κ}` with source `s`
if and only if it solves the scheme of `C_λ` with source `s + κ δG(Θ)`, where
`C_λ = (1 − λ) C₀ + λ C₁` and `κ δG(Θ)` is the source read from `κ (C₁ − C₀)` along `Θ`. -/
theorem solves_interp_add_iff (C₀ C₁ : Coeffs ν n m d) (l κ : ℝ) {Lδ : ℝ}
    (hδ : NodeLipschitz ℱ μ T N Lδ (C₀.lincomb C₁ (-κ) κ)) :
    Θ.Solves (C₀.interp C₁ (l + κ)) T s
      ↔ Θ.Solves (C₀.interp C₁ l) T (s + sourceOf hT hD hδ Θ) := by
  set src := sourceOf hT hD hδ Θ with hsrc
  have hb : ∀ i a ω, Θ.evalB (C₀.interp C₁ (l + κ)) T i a ω + (s.fwd a).χ i ω
      = Θ.evalB (C₀.interp C₁ l) T i a ω + ((s + src).fwd a).χ i ω := fun i a ω => by
    simp only [hsrc, HVecPert.add_fwd, HFwdPert.add_χ, Pi.add_apply, Coeffs.interp, evalB_lincomb,
      sourceOf]
    ring
  have hs : ∀ i a ω, Θ.evalS (C₀.interp C₁ (l + κ)) T i a ω
      = Θ.evalS (C₀.interp C₁ l) T i a ω + (src.fwd a).γ i ω := fun i a ω => by
    simp only [hsrc, Coeffs.interp, evalS_lincomb, sourceOf]
    module
  have hf : ∀ i c ω, Θ.evalF (C₀.interp C₁ (l + κ)) T i c ω - (s.bwd c).φ i ω
      = Θ.evalF (C₀.interp C₁ l) T i c ω - ((s + src).bwd c).φ i ω := fun i c ω => by
    simp only [hsrc, HVecPert.add_bwd, HBwdPert.add_φ, Pi.add_apply, Coeffs.interp, evalF_lincomb,
      sourceOf]
    ring
  have hg : ∀ c ω, Θ.evalG (C₀.interp C₁ (l + κ)) c ω + (s.bwd c).ζ ω
      = Θ.evalG (C₀.interp C₁ l) c ω + ((s + src).bwd c).ζ ω := fun c ω => by
    simp only [hsrc, HVecPert.add_bwd, HBwdPert.add_ζ, Pi.add_apply, Coeffs.interp, evalG_lincomb,
      sourceOf]
    ring
  have hγ : ∀ i a, (((src.fwd a).γv i : Lp _ 2 μ) : Ω → _) =ᵐ[μ] (src.fwd a).γ i := fun i a =>
    ((src.fwd a).memLp_γ i).coeFn_toLp
  constructor
  · intro h
    refine ⟨fun i a => ?_, fun i c => (h.backward i c).trans (Eventually.of_forall fun ω => by
        simp only [hf]),
      fun c => (h.terminal c).trans (Eventually.of_forall fun ω => by simp only [hg])⟩
    obtain ⟨S, hS, hX⟩ := h.forward i a
    refine ⟨S - (src.fwd a).γv i, ?_, ?_⟩
    · filter_upwards [hS, hγ i a, Lp.coeFn_sub S.1 ((src.fwd a).γv i).1] with ω h1 h2 h3
      rw [Submodule.coe_sub, h3, Pi.sub_apply, h1, h2, hs]
      abel
    · have e : S - (src.fwd a).γv i + ((s + src).fwd a).γv i = S + (s.fwd a).γv i := by
        rw [HVecPert.add_fwd, HFwdPert.add_γv]; abel
      rw [e]
      filter_upwards [hX] with ω hω
      rw [hω, hb]
  · intro h
    refine ⟨fun i a => ?_, fun i c => (h.backward i c).trans (Eventually.of_forall fun ω => by
        simp only [hf]),
      fun c => (h.terminal c).trans (Eventually.of_forall fun ω => by simp only [hg])⟩
    obtain ⟨S, hS, hX⟩ := h.forward i a
    refine ⟨S + (src.fwd a).γv i, ?_, ?_⟩
    · filter_upwards [hS, hγ i a, Lp.coeFn_add S.1 ((src.fwd a).γv i).1] with ω h1 h2 h3
      rw [Submodule.coe_add, h3, Pi.add_apply, h1, h2, hs]
    · have e : S + ((s + src).fwd a).γv i = S + (src.fwd a).γv i + (s.fwd a).γv i := by
        rw [HVecPert.add_fwd, HFwdPert.add_γv]; abel
      rw [e] at hX
      filter_upwards [hX] with ω hω
      rw [hω, hb]

/-! ### States and sources almost everywhere -/

section Congr

variable {Θ' : HVecTuple D n m}

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem StateAEEq.xAt (h : Θ.StateAEEq Θ') (k : Fin (N + 1)) : Θ.xAt k =ᵐ[μ] Θ'.xAt k := by
  filter_upwards [ae_all_iff.mpr fun a => h.X a k] with ω hω
  simp only [HVecTuple.xAt, hω]

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- Almost everywhere equal states have almost everywhere equal node states. -/
theorem StateAEEq.nodeState (h : Θ.StateAEEq Θ') (i : Fin N) :
    Θ.nodeState i =ᵐ[μ] Θ'.nodeState i := by
  filter_upwards [ae_all_iff.mpr fun a => h.X a i.castSucc,
    ae_all_iff.mpr fun c => h.Y c i.castSucc, ae_all_iff.mpr fun c => h.Z c i] with ω h1 h2 h3
  simp only [HVecTuple.nodeState, HVecTuple.xAt, HVecTuple.yAt, HVecTuple.zuAt, h1, h2, h3]

theorem evalB_congr (h : Θ.StateAEEq Θ') (i : Fin N) (a : Fin n) :
    Θ.evalB C T i a =ᵐ[μ] Θ'.evalB C T i a := by
  filter_upwards [h.nodeState i] with ω hω
  simp only [evalB, hω, lawP2_congr (h.nodeState i)]

theorem evalS_congr (h : Θ.StateAEEq Θ') (i : Fin N) (a : Fin n) :
    Θ.evalS C T i a =ᵐ[μ] Θ'.evalS C T i a := by
  filter_upwards [h.nodeState i] with ω hω
  simp only [evalS, hω, lawP2_congr (h.nodeState i)]

theorem evalF_congr (h : Θ.StateAEEq Θ') (i : Fin N) (c : Fin m) :
    Θ.evalF C T i c =ᵐ[μ] Θ'.evalF C T i c := by
  filter_upwards [h.nodeState i] with ω hω
  simp only [evalF, hω, lawP2_congr (h.nodeState i)]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem evalG_congr (h : Θ.StateAEEq Θ') (c : Fin m) : Θ.evalG C c =ᵐ[μ] Θ'.evalG C c := by
  filter_upwards [h.xAt (Fin.last N)] with ω hω
  simp only [evalG, hω, lawP2_congr (h.xAt (Fin.last N))]

/-- The source read from `C'` along almost everywhere equal states. -/
theorem sourceOf_congr {C' : Coeffs ν n m d} (hC' : NodeLipschitz ℱ μ T N L C')
    (h : Θ.StateAEEq Θ') : (sourceOf hT hD hC' Θ).AEEq (sourceOf hT hD hC' Θ') where
  χ a i := evalB_congr h i a
  γ a i := evalS_congr h i a
  φ c i := by
    filter_upwards [evalF_congr (C := C') h i c] with ω hω
    change -Θ.evalF C' T i c ω = -Θ'.evalF C' T i c ω
    rw [hω]
  ζ c := evalG_congr h c

end Congr

/-- The scheme with a source only sees the source almost everywhere. -/
theorem Solves.congr_source {s' : HVecPert D n m} (h : Θ.Solves C T s) (hs : s.AEEq s') :
    Θ.Solves C T s' where
  forward i a := by
    obtain ⟨S, hS, hX⟩ := h.forward i a
    refine ⟨S, hS, ?_⟩
    rw [← hs.γv_eq a i]
    filter_upwards [hX, hs.χ a i] with ω h1 h2
    rw [h1, h2]
  backward i c := by
    filter_upwards [h.backward i c, hs.φ c i] with ω h1 h2
    rw [h1, h2]
  terminal c := by
    filter_upwards [h.terminal c, hs.ζ c] with ω h1 h2
    rw [h1, h2]

/-! ### The source difference through the error energies -/

section SourceDiff

variable {C' : Coeffs ν n m d} (hC' : NodeLipschitz ℱ μ T N L C') (Θ Θ' : HVecTuple D n m)

/-- **The node energy of the source difference**: the defects read from `C'` along two tuples
differ at the node `i` by at most `10 L'² E|δΘᵢ|²_H`, `L'` the Lipschitz constant of `C'`. -/
theorem pnode_sourceOf_sub_le (i : Fin N) :
    (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').pnode i ≤ 10 * L ^ 2 * Θ.errNode Θ' i := by
  have hJ := hC'.jointBorel
  have hL := hC'.lipschitz
  have ib : ∀ a, Integrable (fun ω => (Θ.evalB C' T i a ω - Θ'.evalB C' T i a ω) ^ 2) μ :=
    fun a => ((memLp_evalB hT hJ hD hL i a).sub (memLp_evalB hT hJ hD hL i a)).integrable_sq
  have is : ∀ a, Integrable (fun ω => ‖Θ.evalS C' T i a ω - Θ'.evalS C' T i a ω‖ ^ 2) μ :=
    fun a => integrable_norm_sq_of_memLp
      ((memLp_evalS hT hJ hD hL i a).sub (memLp_evalS hT hJ hD hL i a))
  have iff : ∀ c, Integrable (fun ω => (Θ.evalF C' T i c ω - Θ'.evalF C' T i c ω) ^ 2) μ :=
    fun c => ((memLp_evalF hT hJ hD hL i c).sub (memLp_evalF hT hJ hD hL i c)).integrable_sq
  have hχ : (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').pχ i
      = ∫ ω, ∑ a, (Θ.evalB C' T i a ω - Θ'.evalB C' T i a ω) ^ 2 ∂μ := by
    unfold HVecPert.pχ
    rw [integral_finsetSum _ fun a _ => ib a]
    exact Finset.sum_congr rfl fun a _ => norm_toLp_sq _
  have hγ : (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').pγ i
      = ∫ ω, ∑ a, ‖Θ.evalS C' T i a ω - Θ'.evalS C' T i a ω‖ ^ 2 ∂μ := by
    unfold HVecPert.pγ
    rw [integral_finsetSum _ fun a _ => is a]
    rfl
  have hφ : (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').pφ i
      = ∫ ω, ∑ c, (Θ.evalF C' T i c ω - Θ'.evalF C' T i c ω) ^ 2 ∂μ := by
    unfold HVecPert.pφ
    rw [integral_finsetSum _ fun c _ => iff c]
    refine Finset.sum_congr rfl fun c _ => (norm_toLp_sq _).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change (-Θ.evalF C' T i c ω - -Θ'.evalF C' T i c ω) ^ 2 = _
    ring
  have hB := integrable_finsetSum Finset.univ fun a _ => ib a
  have hS := integrable_finsetSum Finset.univ fun a _ => is a
  have hF := integrable_finsetSum Finset.univ fun c _ => iff c
  have hBS : Integrable (fun ω => ∑ a, (Θ.evalB C' T i a ω - Θ'.evalB C' T i a ω) ^ 2
      + ∑ a, ‖Θ.evalS C' T i a ω - Θ'.evalS C' T i a ω‖ ^ 2) μ := hB.add hS
  have hBSF : Integrable (fun ω => ∑ a, (Θ.evalB C' T i a ω - Θ'.evalB C' T i a ω) ^ 2
      + ∑ a, ‖Θ.evalS C' T i a ω - Θ'.evalS C' T i a ω‖ ^ 2
      + ∑ c, (Θ.evalF C' T i c ω - Θ'.evalF C' T i c ω) ^ 2) μ := hBS.add hF
  unfold HVecPert.pnode
  rw [hχ, hγ, hφ, ← integral_add hB hS, ← integral_add hBS hF]
  refine integral_le_of_le_coeffDiffSum_sq hD i (hL i i.isLt) hBSF fun ω => ?_
  rw [Θ.sum_sq_evalB_sub Θ', Θ.sum_norm_sq_evalS_sub Θ', Θ.sum_sq_evalF_sub Θ']
  unfold coeffDiffSum
  set b := ‖C'.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
    - C'.b (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖
  set σ := ‖C'.σ (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
    - C'.σ (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖
  set h := ‖C'.h (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
    - C'.h (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖
  set f := ‖C'.f (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
    - C'.f (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖
  have hb : 0 ≤ b := norm_nonneg _
  have hσ : 0 ≤ σ := norm_nonneg _
  have hh : 0 ≤ h := norm_nonneg _
  have hf : 0 ≤ f := norm_nonneg _
  nlinarith [mul_nonneg hσ hh, mul_nonneg hb hσ, mul_nonneg hb hh, mul_nonneg hb hf,
    mul_nonneg hσ hf, mul_nonneg hh hf]

/-- **The terminal energy of the source difference**: the terminal defects read from `C'` along
two tuples differ by at most `4 L'² E|δX_N|²`. -/
theorem pζ_sourceOf_sub_le :
    (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').pζ ≤ 4 * L ^ 2 * Θ.eX Θ' (Fin.last N) := by
  have hJ := hC'.jointBorel
  have h := sum_norm_dg_sq_le_of_follows hT hD hC'.terminalLipschitz
    (Θ.follows_following hT hJ hD hC'.lipschitz hC'.terminalLipschitz)
    (Θ'.follows_following hT hJ hD hC'.lipschitz hC'.terminalLipschitz)
  refine le_of_eq_of_le ?_ h
  unfold HVecPert.pζ
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [HGridTuple.norm_dg_sq]
  exact norm_toLp_sq _

/-- **The data of the source difference** through the error energies:
`E|δζ|² + P(δs) ≤ 4 L'² E|δX_N|² + 10 L'² ∑ᵢ τ E|δΘᵢ|²_H`. -/
theorem data_sourceOf_sub_le :
    (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').pζ
        + (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').normSq
      ≤ 4 * L ^ 2 * Θ.eX Θ' (Fin.last N) + 10 * L ^ 2 * ∑ i, D.τ * Θ.errNode Θ' i := by
  have h1 := pζ_sourceOf_sub_le hT hD hC' Θ Θ'
  have h2 : (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').normSq
      ≤ 10 * L ^ 2 * ∑ i, D.τ * Θ.errNode Θ' i := by
    unfold HVecPert.normSq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_left (pnode_sourceOf_sub_le hT hD hC' Θ Θ' i) D.τ_nonneg
      linarith
  linarith

end SourceDiff

end HVecTuple

end APosteriori.CoupledFBSDEJ
