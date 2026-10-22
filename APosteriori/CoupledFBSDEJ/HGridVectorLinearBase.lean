/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridLinearBase
import APosteriori.CoupledFBSDEJ.GridVectorLinearBase
import APosteriori.CoupledFBSDEJ.HGridVectorSources

/-!
# The linear base case of the vector continuation, with Hilbert-valued integrands

Let the integrands take values in a real Hilbert space `H`, with an `L²` increment step `Iᵢ` at
each node, and let `G ∈ ℝ^{m×n}`. The vector scheme of the linear `G`-monotone generator
`(−β₁ Gᵀ y, −β₁ Gᵀ z, β₂ G x, G x)` with an arbitrary square-integrable adapted vector source
`(χ, γ, φ, ζ)` and datum `ξ₀` is solved by decoupling along the eigenvectors of
`G Gᵀ = U diag(λ) Uᵀ`, `λ ≥ 0` (step (ii) of Appendix A.3). Along each eigen-direction `k` the
rotated projected state `(Uᵀ G X, Uᵀ Y)` satisfies the scalar linear scheme with `β₁ λₖ` in place
of `β₁`, the rotated source `((Uᵀ G χ)ₖ, (Uᵀ G γ)ₖ, (Uᵀ φ)ₖ, (Uᵀ ζ)ₖ)` and the rotated datum
`(Uᵀ G ξ₀)ₖ`; the scalar base case gives its solution `(X̂ₖ, Ŷₖ, Ẑₖ, M̂ₖ)` through the Riccati
recursion, whose resolvent `(1 + τ β₁ λₖ Pᵢ₊₁)⁻¹` exists for every `β₁ ≥ 0`. The backward
components of the vector solution are the rotations `Y = U Ŷ`, `Z = U Ẑ`, `M = U M̂`, and the
forward components are the explicit Euler recursion driven by them,

`X_{a,i+1} = X_{a,i} + τ (−β₁ (Gᵀ Yᵢ)ₐ + χ_{a,i}) + Iᵢ (−β₁ (Gᵀ Zᵢ)ₐ + γ_{a,i})`.

By induction, `G Xᵢ = U X̂ᵢ` almost everywhere at every node: the drift terms match through
`G Gᵀ U = U diag(λ)`, the increments through the linearity of `Iᵢ` and the same identity in `H`.
The backward relations of the vector scheme then follow coordinate by coordinate from the scalar
ones. The eigen-decomposition is the spectral theorem for the symmetric positive semidefinite
matrix `G Gᵀ`, and the construction uses no rank condition on `G`.

## Main definitions

* `HVecLinearBase.srcHat`, `HVecLinearBase.xi0Hat` — the rotated source and datum along an
  eigen-direction.
* `HVecLinearBase.sc` — the scalar solution along an eigen-direction.
* `HVecLinearBase.bwdLin`, `HVecLinearBase.fwdLin`, `HVecLinearBase.bwdFull` — the rotated
  backward halves, the forward halves and the backward halves of the vector solution.
* `HVecLinearBase.sF`, `HVecLinearBase.Sv`, `HVecLinearBase.bF`, `HVecLinearBase.X` — the forward
  integrand, the drift and the forward recursion of a coordinate.
* `HVecLinearBase.tuple` — the vector solution.

## Main statements

* `EigenData.sum_U_Ut_smul`, `EigenData.sum_GGt_U_smul`, `EigenData.sum_G_rot_smul` — the
  identities of the eigen-decomposition in a real module.
* `HVecLinearBase.sum_G_X` — the projection identity `G Xᵢ = U X̂ᵢ`.
* `HVecLinearBase.isPerturbedScheme_tuple` — the vector solution solves the scheme of the linear
  generator perturbed by the source.
* `HVecLinearBase.exists_tuple` — existence for the vector linear base case, for every source and
  datum.
-/

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep Matrix

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N n m : ℕ}

/-! ### The eigen-decomposition in a real module -/

namespace EigenData
open MVFBSDEJ APosteriori

variable {G : Matrix (Fin m) (Fin n) ℝ} (E : EigenData G) {M : Type*} [AddCommGroup M]
  [Module ℝ M]

/-- `U (Uᵀ v) = v` in a real module. -/
theorem sum_U_Ut_smul (v : Fin m → M) (c : Fin m) :
    ∑ k, E.U c k • ∑ c', E.U c' k • v c' = v c := by
  calc ∑ k, E.U c k • ∑ c', E.U c' k • v c'
      = ∑ k, ∑ c', (E.U c k * E.U c' k) • v c' := Finset.sum_congr rfl fun k _ => by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun c' _ => smul_smul _ _ _
    _ = ∑ c', ∑ k, (E.U c k * E.U c' k) • v c' := Finset.sum_comm
    _ = ∑ c', (∑ k, E.U c k * E.U c' k) • v c' :=
        Finset.sum_congr rfl fun c' _ => Finset.sum_smul.symm
    _ = ∑ c', (if c = c' then (1 : ℝ) else 0) • v c' :=
        Finset.sum_congr rfl fun c' _ => by rw [E.sum_row]
    _ = v c := by simp

/-- The columns of `G Gᵀ U`: `∑_{c'} (G Gᵀ)_{c c'} U_{c' k} = U_{c k} λₖ`. -/
theorem sum_GGt_mul_U (c k : Fin m) :
    ∑ c', (∑ a, G c a * G c' a) * E.U c' k = E.U c k * E.lam k := by
  have h := E.sum_GGt_U (fun j => if j = k then 1 else 0) c
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact h

/-- `G Gᵀ (U w) = U (diag(λ) w)` in a real module. -/
theorem sum_GGt_U_smul (w : Fin m → M) (c : Fin m) :
    ∑ c', (∑ a, G c a * G c' a) • ∑ k, E.U c' k • w k = ∑ k, E.U c k • (E.lam k • w k) := by
  calc ∑ c', (∑ a, G c a * G c' a) • ∑ k, E.U c' k • w k
      = ∑ c', ∑ k, ((∑ a, G c a * G c' a) * E.U c' k) • w k :=
        Finset.sum_congr rfl fun c' _ => by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ => smul_smul _ _ _
    _ = ∑ k, ∑ c', ((∑ a, G c a * G c' a) * E.U c' k) • w k := Finset.sum_comm
    _ = ∑ k, (∑ c', (∑ a, G c a * G c' a) * E.U c' k) • w k :=
        Finset.sum_congr rfl fun k _ => Finset.sum_smul.symm
    _ = ∑ k, E.U c k • (E.lam k • w k) :=
        Finset.sum_congr rfl fun k _ => by rw [E.sum_GGt_mul_U, smul_smul]

omit E in
/-- `G (Gᵀ v)` in a real module: `∑ₐ G_{ca} ∑_{c'} G_{c'a} v_{c'} = ∑_{c'} (G Gᵀ)_{cc'} v_{c'}`. -/
theorem sum_G_smul_sum (v : Fin m → M) (c : Fin m) :
    ∑ a, G c a • ∑ c', G c' a • v c' = ∑ c', (∑ a, G c a * G c' a) • v c' := by
  calc ∑ a, G c a • ∑ c', G c' a • v c'
      = ∑ a, ∑ c', (G c a * G c' a) • v c' := Finset.sum_congr rfl fun a _ => by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun c' _ => smul_smul _ _ _
    _ = ∑ c', ∑ a, (G c a * G c' a) • v c' := Finset.sum_comm
    _ = ∑ c', (∑ a, G c a * G c' a) • v c' :=
        Finset.sum_congr rfl fun c' _ => Finset.sum_smul.symm

/-- **The rotated forward integrands**: in a real module,
`∑ₐ G_{ca} (−β₁ ∑_{c'} G_{c'a} (U Ẑ)_{c'} + γₐ) = ∑ₖ U_{ck} (−β₁ λₖ Ẑₖ + (Uᵀ G γ)ₖ)`. -/
theorem sum_G_rot_smul (β₁ : ℝ) (Zh : Fin m → M) (γ : Fin n → M) (c : Fin m) :
    ∑ a, G c a • (-β₁ • ∑ c', G c' a • ∑ k, E.U c' k • Zh k + γ a)
      = ∑ k, E.U c k • (-(β₁ * E.lam k) • Zh k + ∑ c'', E.U c'' k • ∑ a, G c'' a • γ a) := by
  have hL : ∑ a, G c a • (-β₁ • ∑ c', G c' a • ∑ k, E.U c' k • Zh k + γ a)
      = -β₁ • ∑ k, E.U c k • (E.lam k • Zh k) + ∑ a, G c a • γ a := by
    simp only [smul_add, Finset.sum_add_distrib]
    congr 1
    rw [← E.sum_GGt_U_smul Zh c, ← sum_G_smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _
  have hR : ∑ k, E.U c k • (-(β₁ * E.lam k) • Zh k + ∑ c'', E.U c'' k • ∑ a, G c'' a • γ a)
      = -β₁ • ∑ k, E.U c k • (E.lam k • Zh k) + ∑ a, G c a • γ a := by
    simp only [smul_add, Finset.sum_add_distrib]
    rw [E.sum_U_Ut_smul (fun c'' => ∑ a, G c'' a • γ a) c, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by simp only [smul_smul]; congr 1; ring
  rw [hL, hR]

end EigenData

/-! ### The decoupled scalar problems -/

namespace HVecLinearBase
open MVFBSDEJ APosteriori

section Construction

variable [CompleteSpace H] [IsFiniteMeasure μ] (D : HGridDrivers μ N H)
  {G : Matrix (Fin m) (Fin n) ℝ} (E : EigenData G) (β₁ β₂ : ℝ) (s : HVecPert D n m)

/-- The scalar source along the eigen-direction `k`:
`((Uᵀ G χ)ₖ, (Uᵀ G γ)ₖ, (Uᵀ φ)ₖ, (Uᵀ ζ)ₖ)`. -/
noncomputable def srcHat (k : Fin m) : HPerturbation D :=
  HPerturbation.ofHalves
    (HFwdPert.lin (fun c => E.U c k) fun c => HFwdPert.lin (fun a => G c a) s.fwd)
    (HBwdPert.lin (fun c => E.U c k) s.bwd)

variable (ξ₀ : Fin n → Ω → ℝ)

/-- The scalar datum along the eigen-direction `k`: `(Uᵀ G ξ₀)ₖ`. -/
noncomputable def xi0Hat (k : Fin m) : Ω → ℝ := fun ω => ∑ c, E.U c k * ∑ a, G c a * ξ₀ a ω

variable {ξ₀} (hξ : ∀ a, MemLp (ξ₀ a) 2 μ) (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a))

omit [IsFiniteMeasure μ] in
include hξ in
theorem memLp_xi0Hat (k : Fin m) : MemLp (xi0Hat E ξ₀ k) 2 μ :=
  memLp_finsetSum _ fun _ _ => (memLp_finsetSum _ fun a _ => (hξ a).const_mul _).const_mul _

omit [CompleteSpace H] [IsFiniteMeasure μ] in
include hξm in
theorem adapted_xi0Hat (k : Fin m) : StronglyMeasurable[D.ℱ 0] (xi0Hat E ξ₀ k) :=
  Finset.stronglyMeasurable_fun_sum _ fun _ _ =>
    (Finset.stronglyMeasurable_fun_sum _ fun a _ => (hξm a).const_mul _).const_mul _

include hξ hξm in
/-- The scalar solution along the eigen-direction `k`: the linear base case with `β₁ λₖ`, the
rotated source and the rotated datum. -/
noncomputable def sc (k : Fin m) : HGridTuple D :=
  HLinearBase.tuple D (β₁ * E.lam k) β₂ (srcHat D E s k) (memLp_xi0Hat E hξ k)
    (adapted_xi0Hat D E hξm k)

include hξ hξm in
/-- The rotated backward half of the coordinate `c`: `∑ₖ U_{ck} (Ŷₖ, Ẑₖ, M̂ₖ)`. -/
noncomputable def bwdLin (c : Fin m) : HBackwardData D :=
  HBackwardData.lin (fun k => E.U c k) fun k => (sc D E β₁ β₂ s hξ hξm k).bwd

include hξ hξm in
/-- The forward integrand `−β₁ (Gᵀ Zᵢ)ₐ` of the coordinate `a` along the rotated backward
integrands. -/
noncomputable def sF (a : Fin n) (i : Fin N) : Ω → H := fun ω =>
  -β₁ • ∑ c, G c a • (bwdLin D E β₁ β₂ s hξ hξm c).Z i ω

include hξ hξm in
theorem memLp_sF (a : Fin n) (i : Fin N) : MemLp (sF D E β₁ β₂ s hξ hξm a i) 2 μ :=
  (memLp_finsetSum _ fun c _ => ((bwdLin D E β₁ β₂ s hξ hξm c).memLp_Z i).const_smul _).const_smul _

include hξ hξm in
theorem adapted_sF (a : Fin n) (i : Fin N) :
    StronglyMeasurable[D.ℱ i.castSucc] (sF D E β₁ β₂ s hξ hξm a i) :=
  (Finset.stronglyMeasurable_fun_sum _ fun c _ =>
    ((bwdLin D E β₁ β₂ s hξ hξm c).adapted_Z i).const_smul _).const_smul _

include hξ hξm in
/-- The forward integrand as a square-integrable `ℱᵢ`-measurable integrand. -/
noncomputable def Sv (a : Fin n) (i : Fin N) : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ :=
  toLpMeas _ (memLp_sF D E β₁ β₂ s hξ hξm a i) (adapted_sF D E β₁ β₂ s hξ hξm a i)

include hξ hξm in
/-- The drift `−β₁ (Gᵀ Yₖ)ₐ` of the coordinate `a` along the rotated backward components. -/
noncomputable def bF (a : Fin n) (k : Fin (N + 1)) : Ω → ℝ := fun ω =>
  -β₁ * ∑ c, G c a * (bwdLin D E β₁ β₂ s hξ hξm c).Y k ω

include hξ hξm in
theorem memLp_bF (a : Fin n) (k : Fin (N + 1)) : MemLp (bF D E β₁ β₂ s hξ hξm a k) 2 μ :=
  (memLp_finsetSum _ fun c _ => ((bwdLin D E β₁ β₂ s hξ hξm c).memLp_Y k).const_mul _).const_mul _

include hξ hξm in
theorem adapted_bF (a : Fin n) (k : Fin (N + 1)) :
    StronglyMeasurable[D.ℱ k] (bF D E β₁ β₂ s hξ hξm a k) :=
  (Finset.stronglyMeasurable_fun_sum _ fun c _ =>
    ((bwdLin D E β₁ β₂ s hξ hξm c).adapted_Y k).const_mul _).const_mul _

include hξ hξm in
/-- The forward recursion of the coordinate `a` from the datum `ξ₀ₐ`:
`X_{a,i+1} = X_{a,i} + τ (−β₁ (Gᵀ Yᵢ)ₐ + χ_{a,i}) + Iᵢ (−β₁ (Gᵀ Zᵢ)ₐ + γ_{a,i})`. -/
noncomputable def X (a : Fin n) : Fin (N + 1) → Ω → ℝ :=
  Fin.induction (ξ₀ a) fun i Xi => fun ω =>
    Xi ω + D.τ * (bF D E β₁ β₂ s hξ hξm a i.castSucc ω + (s.fwd a).χ i ω)
      + (D.step i).incrFun (Sv D E β₁ β₂ s hξ hξm a i + (s.fwd a).γv i) ω

include hξ hξm in
theorem X_succ (a : Fin n) (i : Fin N) :
    X D E β₁ β₂ s hξ hξm a i.succ = fun ω => X D E β₁ β₂ s hξ hξm a i.castSucc ω
      + D.τ * (bF D E β₁ β₂ s hξ hξm a i.castSucc ω + (s.fwd a).χ i ω)
      + (D.step i).incrFun (Sv D E β₁ β₂ s hξ hξm a i + (s.fwd a).γv i) ω := rfl

include hξ hξm in
theorem memLp_X (a : Fin n) : ∀ i, MemLp (X D E β₁ β₂ s hξ hξm a i) 2 μ := by
  intro i
  induction i using Fin.induction with
  | zero => exact hξ a
  | succ i ih =>
    rw [X_succ]
    exact (ih.add (((memLp_bF D E β₁ β₂ s hξ hξm a i.castSucc).add
      ((s.fwd a).memLp_χ i)).const_mul _)).add ((D.step i).memLp_incrFun _)

include hξ hξm in
theorem adapted_X (a : Fin n) : ∀ i, StronglyMeasurable[D.ℱ i] (X D E β₁ β₂ s hξ hξm a i) := by
  intro i
  induction i using Fin.induction with
  | zero => exact hξm a
  | succ i ih =>
    rw [X_succ]
    have hle := D.mono (Fin.castSucc_le_succ i)
    exact ((ih.mono hle).add ((((adapted_bF D E β₁ β₂ s hξ hξm a i.castSucc).mono hle).add
      (((s.fwd a).adapted_χ i).mono hle)).const_mul _)).add
      ((D.step i).stronglyMeasurable_incrFun _)

include hξ hξm in
/-- The forward half of the coordinate `a`, with the drift and forward integrand of the linear
generator along the rotated backward components. -/
noncomputable def fwdLin (a : Fin n) : HForwardData D :=
  ⟨X D E β₁ β₂ s hξ hξm a, fun i => bF D E β₁ β₂ s hξ hξm a i.castSucc,
    sF D E β₁ β₂ s hξ hξm a, memLp_X D E β₁ β₂ s hξ hξm a, adapted_X D E β₁ β₂ s hξ hξm a,
    fun i => memLp_bF D E β₁ β₂ s hξ hξm a i.castSucc,
    fun i => adapted_bF D E β₁ β₂ s hξ hξm a i.castSucc,
    memLp_sF D E β₁ β₂ s hξ hξm a, adapted_sF D E β₁ β₂ s hξ hξm a⟩

include hξ hξm in
/-- The backward half of the coordinate `c`, with the driver `β₂ (G Xᵢ)_c` and the terminal value
`(G X_N)_c` of the linear generator along the forward components. -/
noncomputable def bwdFull (c : Fin m) : HBackwardData D :=
  { bwdLin D E β₁ β₂ s hξ hξm c with
    f := fun i ω => β₂ * ∑ a, G c a * X D E β₁ β₂ s hξ hξm a i.castSucc ω
    g := fun ω => ∑ a, G c a * X D E β₁ β₂ s hξ hξm a (Fin.last N) ω
    memLp_f := fun i => (memLp_finsetSum _ fun a _ =>
      (memLp_X D E β₁ β₂ s hξ hξm a i.castSucc).const_mul _).const_mul _
    adapted_f := fun i => (Finset.stronglyMeasurable_fun_sum _ fun a _ =>
      (adapted_X D E β₁ β₂ s hξ hξm a i.castSucc).const_mul _).const_mul _
    memLp_g := memLp_finsetSum _ fun a _ =>
      (memLp_X D E β₁ β₂ s hξ hξm a (Fin.last N)).const_mul _
    adapted_g := Finset.stronglyMeasurable_fun_sum _ fun a _ =>
      (adapted_X D E β₁ β₂ s hξ hξm a (Fin.last N)).const_mul _ }

include hξ hξm in
/-- **The vector solution of the linear base case**, driven by the source `s` from the datum
`ξ₀`. -/
noncomputable def tuple : HVecTuple D n m :=
  ⟨fwdLin D E β₁ β₂ s hξ hξm, bwdFull D E β₁ β₂ s hξ hξm⟩

end Construction

/-! ### The projection identity and the scheme -/

section Scheme

variable [CompleteSpace H] [IsFiniteMeasure μ] (D : HGridDrivers μ N H)
  {G : Matrix (Fin m) (Fin n) ℝ} (E : EigenData G) (β₁ β₂ : ℝ) (s : HVecPert D n m)
  {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, MemLp (ξ₀ a) 2 μ)
  (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a))

/-- A linear combination of Euler steps. -/
theorem sum_mul_euler {ι : Type*} [Fintype ι] (g A B C I : ι → ℝ) (τ : ℝ) :
    ∑ a, g a * (A a + τ * (B a + C a) + I a)
      = ∑ a, g a * A a + τ * (∑ a, g a * B a + ∑ a, g a * C a) + ∑ a, g a * I a := by
  have h : ∀ a, g a * (A a + τ * (B a + C a) + I a)
      = g a * A a + τ * (g a * B a) + τ * (g a * C a) + g a * I a := fun a => by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A linear combination of backward Euler steps. -/
theorem sum_mul_bwd_step {ι : Type*} [Fintype ι] (u A B C I M' M : ι → ℝ) (τ β₂ : ℝ) :
    ∑ k, u k * (A k - τ * (β₂ * B k - C k) + I k + (M' k - M k))
      = ∑ k, u k * A k - τ * (β₂ * ∑ k, u k * B k - ∑ k, u k * C k) + ∑ k, u k * I k
        + (∑ k, u k * M' k - ∑ k, u k * M k) := by
  have h : ∀ k, u k * (A k - τ * (β₂ * B k - C k) + I k + (M' k - M k))
      = u k * A k - τ * (β₂ * (u k * B k)) + τ * (u k * C k) + u k * I k
        + (u k * M' k - u k * M k) := fun k => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

include hξ hξm in
/-- The forward relation of the scalar solution along the eigen-direction `k`. -/
theorem sc_X_succ (k : Fin m) (i : Fin N) (ω : Ω) :
    (sc D E β₁ β₂ s hξ hξm k).X i.succ ω = (sc D E β₁ β₂ s hξ hξm k).X i.castSucc ω
      + D.τ * (-(β₁ * E.lam k) * (sc D E β₁ β₂ s hξ hξm k).Y i.castSucc ω
        + (srcHat D E s k).χ i ω)
      + (D.step i).incrFun ((-(β₁ * E.lam k)) • (sc D E β₁ β₂ s hξ hξm k).Zv i
        + (srcHat D E s k).γv i) ω := by
  have hS : HLinearBase.Sv D (β₁ * E.lam k) β₂ (srcHat D E s k) i
      = (-(β₁ * E.lam k)) • (sc D E β₁ β₂ s hξ hξm k).Zv i :=
    toLpMeas_smul _ _ _ _
  rw [← hS]
  rfl

omit [CompleteSpace H] [IsFiniteMeasure μ] in
/-- The rotated integrand defects: `(srcHat k).γ = (Uᵀ G γ)ₖ` in `L²`. -/
theorem srcHat_γv (k : Fin m) (i : Fin N) :
    (srcHat D E s k).γv i = ∑ c, E.U c k • ∑ a, G c a • (s.fwd a).γv i := by
  change (HFwdPert.lin (fun c => E.U c k) fun c => HFwdPert.lin (fun a => G c a) s.fwd).γv i = _
  rw [HFwdPert.lin_γv]
  exact Finset.sum_congr rfl fun c _ => by rw [HFwdPert.lin_γv]

include hξ hξm in
/-- The rotated backward integrands: `Z_c = ∑ₖ U_{ck} Ẑₖ` in `L²`. -/
theorem bwdLin_Zv (c : Fin m) (i : Fin N) :
    (bwdLin D E β₁ β₂ s hξ hξm c).Zv i = ∑ k, E.U c k • (sc D E β₁ β₂ s hξ hξm k).Zv i :=
  HBackwardData.lin_Zv _ _ i

include hξ hξm in
/-- The forward integrand in `L²`: `−β₁ (Gᵀ Zᵢ)ₐ = −β₁ ∑_c G_{ca} Z_{c,i}`. -/
theorem Sv_eq (a : Fin n) (i : Fin N) :
    Sv D E β₁ β₂ s hξ hξm a i = (-β₁) • ∑ c, G c a • (bwdLin D E β₁ β₂ s hξ hξm c).Zv i := by
  have h1 : MemLp (fun ω => ∑ c, G c a • (bwdLin D E β₁ β₂ s hξ hξm c).Z i ω) 2 μ :=
    memLp_finsetSum _ fun c _ => ((bwdLin D E β₁ β₂ s hξ hξm c).memLp_Z i).const_smul _
  have hm1 : StronglyMeasurable[D.ℱ i.castSucc]
      (fun ω => ∑ c, G c a • (bwdLin D E β₁ β₂ s hξ hξm c).Z i ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun c _ =>
      ((bwdLin D E β₁ β₂ s hξ hξm c).adapted_Z i).const_smul _
  calc Sv D E β₁ β₂ s hξ hξm a i = toLpMeas _ (h1.const_smul (-β₁)) (hm1.const_smul (-β₁)) := rfl
    _ = (-β₁) • toLpMeas _ h1 hm1 := toLpMeas_smul _ _ _ _
    _ = (-β₁) • ∑ c, G c a • (bwdLin D E β₁ β₂ s hξ hξm c).Zv i := by
        rw [toLpMeas_sum_smul _ (fun c => G c a) (fun c => (bwdLin D E β₁ β₂ s hξ hξm c).Z i)
          (fun c => (bwdLin D E β₁ β₂ s hξ hξm c).memLp_Z i)
          (fun c => (bwdLin D E β₁ β₂ s hξ hξm c).adapted_Z i) h1 hm1]
        rfl

include hξ hξm in
/-- The increments match: `∑ₐ G_{ca} (Sₐ + γₐ) = ∑ₖ U_{ck} (−β₁ λₖ Ẑₖ + γ̂ₖ)` in `L²`. -/
theorem sum_G_incr (c : Fin m) (i : Fin N) :
    ∑ a, G c a • (Sv D E β₁ β₂ s hξ hξm a i + (s.fwd a).γv i)
      = ∑ k, E.U c k • ((-(β₁ * E.lam k)) • (sc D E β₁ β₂ s hξ hξm k).Zv i
        + (srcHat D E s k).γv i) := by
  simp only [Sv_eq, bwdLin_Zv, srcHat_γv]
  exact E.sum_G_rot_smul β₁ (fun k => (sc D E β₁ β₂ s hξ hξm k).Zv i)
    (fun a => (s.fwd a).γv i) c

include hξ hξm in
/-- **The projection identity** `G Xᵢ = U X̂ᵢ`, almost everywhere at every node. -/
theorem sum_G_X (c : Fin m) : ∀ i : Fin (N + 1),
    (fun ω => ∑ a, G c a * X D E β₁ β₂ s hξ hξm a i ω)
      =ᵐ[μ] fun ω => ∑ k, E.U c k * (sc D E β₁ β₂ s hξ hξm k).X i ω := by
  intro i
  induction i using Fin.induction with
  | zero => exact Filter.Eventually.of_forall fun ω =>
      (E.sum_U_Ut (fun c' => ∑ a, G c' a * ξ₀ a ω) c).symm
  | succ i ih =>
    have hV := (D.step i).incrFun_sum_smul (fun a => G c a)
      fun a => Sv D E β₁ β₂ s hξ hξm a i + (s.fwd a).γv i
    have hW := (D.step i).incrFun_sum_smul (fun k => E.U c k)
      fun k => (-(β₁ * E.lam k)) • (sc D E β₁ β₂ s hξ hξm k).Zv i + (srcHat D E s k).γv i
    rw [sum_G_incr] at hV
    filter_upwards [ih, hV, hW] with ω h1 h2 h3
    change ∑ a, G c a * (X D E β₁ β₂ s hξ hξm a i.castSucc ω
        + D.τ * (bF D E β₁ β₂ s hξ hξm a i.castSucc ω + (s.fwd a).χ i ω)
        + (D.step i).incrFun (Sv D E β₁ β₂ s hξ hξm a i + (s.fwd a).γv i) ω) = _
    simp only [sc_X_succ D E β₁ β₂ s hξ hξm]
    rw [sum_mul_euler, sum_mul_euler, h1, ← h2, h3]
    have hY : ∑ a, G c a * bF D E β₁ β₂ s hξ hξm a i.castSucc ω
        = ∑ k, E.U c k * (-(β₁ * E.lam k) * (sc D E β₁ β₂ s hξ hξm k).Y i.castSucc ω) := by
      simp only [bF]
      rw [sum_mul_const_mul, sum_mul_sum_mul]
      change -β₁ * ∑ c', (∑ a, G c a * G c' a)
          * ∑ k, E.U c' k * (sc D E β₁ β₂ s hξ hξm k).Y i.castSucc ω = _
      rw [E.sum_GGt_U (fun k => (sc D E β₁ β₂ s hξ hξm k).Y i.castSucc ω) c, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hχ : ∑ a, G c a * (s.fwd a).χ i ω = ∑ k, E.U c k * (srcHat D E s k).χ i ω :=
      (E.sum_U_Ut (fun c' => ∑ a, G c' a * (s.fwd a).χ i ω) c).symm
    rw [hY, hχ]

include hξ hξm in
/-- **The vector solution of the linear base case solves the scheme of the linear
`G`-monotone generator perturbed by the source**, for `β₁, β₂ ≥ 0`. -/
theorem isPerturbedScheme_tuple (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    (tuple D E β₁ β₂ s hξ hξm).IsPerturbedScheme s where
  fwd a i := Filter.Eventually.of_forall fun ω => rfl
  bwd c := by
    have hsol : ∀ k, (HCoefficients.lin N H (β₁ * E.lam k) β₂).Solves (srcHat D E s k)
        (sc D E β₁ β₂ s hξ hξm k) := fun k =>
      HLinearBase.solves_tuple D (β₁ * E.lam k) β₂ (srcHat D E s k)
        (mul_nonneg hβ₁ (E.lam_nonneg k)) hβ₂ (memLp_xi0Hat E hξ k) (adapted_xi0Hat D E hξm k)
    refine ⟨fun i => ?_, ?_⟩
    · have hk := Filter.eventually_all.mpr fun k => (hsol k).backward i
      filter_upwards [hk, sum_G_X D E β₁ β₂ s hξ hξm c i.castSucc,
        (D.step i).incrFun_sum_smul (fun k => E.U c k)
          fun k => (sc D E β₁ β₂ s hξ hξm k).Zv i] with ω hω hX hI
      change ∑ k, E.U c k * (sc D E β₁ β₂ s hξ hξm k).Y i.succ ω
        = ∑ k, E.U c k * (sc D E β₁ β₂ s hξ hξm k).Y i.castSucc ω
          - D.τ * (β₂ * ∑ a, G c a * X D E β₁ β₂ s hξ hξm a i.castSucc ω - (s.bwd c).φ i ω)
          + (D.step i).incrFun ((bwdLin D E β₁ β₂ s hξ hξm c).Zv i) ω
          + (∑ k, E.U c k * (sc D E β₁ β₂ s hξ hξm k).M i.succ ω
            - ∑ k, E.U c k * (sc D E β₁ β₂ s hξ hξm k).M i.castSucc ω)
      have hφ : ∑ k, E.U c k * (srcHat D E s k).φ i ω = (s.bwd c).φ i ω :=
        E.sum_U_Ut (fun c' => (s.bwd c').φ i ω) c
      rw [Finset.sum_congr rfl fun k _ => by rw [hω k]]
      simp only [HCoefficients.evalF, HCoefficients.lin]
      rw [sum_mul_bwd_step, bwdLin_Zv, hI, hX, hφ]
    · have hk := Filter.eventually_all.mpr fun k => (hsol k).terminal
      filter_upwards [hk, sum_G_X D E β₁ β₂ s hξ hξm c (Fin.last N)] with ω hω hX
      change ∑ k, E.U c k * (sc D E β₁ β₂ s hξ hξm k).Y (Fin.last N) ω
        = ∑ a, G c a * X D E β₁ β₂ s hξ hξm a (Fin.last N) ω + (s.bwd c).ζ ω
      have hζ : ∑ k, E.U c k * (srcHat D E s k).ζ ω = (s.bwd c).ζ ω :=
        E.sum_U_Ut (fun c' => (s.bwd c').ζ ω) c
      rw [Finset.sum_congr rfl fun k _ => by rw [hω k]]
      simp only [HCoefficients.evalG, HCoefficients.lin]
      rw [sum_mul_add, hX, hζ]

end Scheme

/-- **Existence for the vector linear base case** (step (ii) of Appendix A.3): for `β₁, β₂ ≥ 0`,
every square-integrable adapted vector source and every square-integrable `ℱ₀`-measurable vector
datum, there is a vector tuple solving the scheme of the linear `G`-monotone generator
`(−β₁ Gᵀ y, −β₁ Gᵀ z, β₂ G x, G x)` perturbed by that source, with that datum. -/
theorem exists_tuple [CompleteSpace H] [IsFiniteMeasure μ] (D : HGridDrivers μ N H)
    (G : Matrix (Fin m) (Fin n) ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (s : HVecPert D n m) {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, MemLp (ξ₀ a) 2 μ)
    (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a)) :
    ∃ Θ : HVecTuple D n m, Θ.IsPerturbedScheme s ∧ (∀ a, (Θ.fwd a).X 0 = ξ₀ a)
      ∧ (∀ a i ω, (Θ.fwd a).b i ω = -β₁ * ∑ c, G c a * (Θ.bwd c).Y i.castSucc ω)
      ∧ (∀ a i ω, (Θ.fwd a).s i ω = -β₁ • ∑ c, G c a • (Θ.bwd c).Z i ω)
      ∧ (∀ c i ω, (Θ.bwd c).f i ω = β₂ * ∑ a, G c a * (Θ.fwd a).X i.castSucc ω)
      ∧ ∀ c ω, (Θ.bwd c).g ω = ∑ a, G c a * (Θ.fwd a).X (Fin.last N) ω := by
  obtain ⟨E⟩ := exists_eigenData G
  exact ⟨tuple D E β₁ β₂ s hξ hξm, isPerturbedScheme_tuple D E β₁ β₂ s hξ hξm hβ₁ hβ₂,
    fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

end HVecLinearBase

end APosteriori.CoupledFBSDEJ
