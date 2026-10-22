/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridVectorReliabilityUniqueness
import APosteriori.CoupledFBSDEJ.HGridVectorReliabilityMesh

/-!
# Stability between two vector tuples with sources

Let `H` be a real inner product space, with an `L²` increment step `Iᵢ` at each node, and let
`G ∈ ℝ^{m×n}` be the coupling matrix. A vector tuple solving the scheme with a source `s` (the
perturbed scheme with perturbation data `s`) is an exact solution once its coefficient values
absorb the source, `(b + χ, s + γ, f − φ, g + ζ)` on every coordinate, and a vector tuple solving
the scheme with source `s₂` solves, after absorbing `s₁`, the scheme with source `s₂ − s₁`. The
Lipschitz bounds and the `G`-monotonicity along two vector tuples involve the coefficient values
only through their differences, so they are invariant under a common shift. Proposition 3.5
therefore applies to any two vector tuples with sources, with the data of the source difference
on the right-hand side.

For `G` of full rank and constants satisfying the conditions of Assumption 2.5 the threshold and
the constant of Proposition 3.5 are given by the branch of the closure: `meshOfRank` and
`constOfRank` are `meshStab` and `constStab` at `β₁ / (c_G (‖G‖² + 1))` when `β₁ > 0` and `m ≤ n`
(Case A), and `meshStabB` and `constStabB` at `c_G (‖G‖² + 1) α⁻¹`, `c_G (‖G‖² + 1) β₂⁻¹`
otherwise (Case B), with `c_G = s_min(G)⁻²`.

## Main definitions

* the `Add` and `Sub` instances on `HFwdPert`, `HBwdPert` and `HVecPert` — sums and differences of
  perturbation data.
* `HForwardData.withSource`, `HBackwardData.withSource`, `HVecTuple.withSource` — the
  coefficient values shifted by a source.
* `meshOfRank`, `constOfRank` — the threshold and the constant of Proposition 3.5 by branch.

## Main statements

* `HVecTuple.IsPerturbedScheme.isScheme_withSource`,
  `HVecTuple.IsPerturbedScheme.withSource_sub` — absorbing a source.
* `HVecTuple.LipschitzDiff.withSource`, `HVecTuple.MonotoneDiff.withSource` — invariance of the
  tuple-level bounds under a common shift.
* `meshOfRank_pos`, `constOfRank_nonneg` — the threshold is positive and the constant
  nonnegative.
* `HVecTuple.stability_of_rank_mesh` — Proposition 3.5 below `meshOfRank`, on both branches.
* `HVecTuple.stability_of_sources` — Proposition 3.5 for two vector tuples with sources.
-/

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep APosteriori MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-! ### The algebra of the perturbation data -/

namespace HFwdPert
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H}

/-- The sum of two forward defects. -/
noncomputable instance : Add (HFwdPert D) where
  add P Q :=
    { χ := fun i => P.χ i + Q.χ i
      γ := fun i => P.γ i + Q.γ i
      memLp_χ := fun i => (P.memLp_χ i).add (Q.memLp_χ i)
      adapted_χ := fun i => (P.adapted_χ i).add (Q.adapted_χ i)
      memLp_γ := fun i => (P.memLp_γ i).add (Q.memLp_γ i)
      adapted_γ := fun i => (P.adapted_γ i).add (Q.adapted_γ i) }

/-- The difference of two forward defects. -/
noncomputable instance : Sub (HFwdPert D) where
  sub P Q :=
    { χ := fun i => P.χ i - Q.χ i
      γ := fun i => P.γ i - Q.γ i
      memLp_χ := fun i => (P.memLp_χ i).sub (Q.memLp_χ i)
      adapted_χ := fun i => (P.adapted_χ i).sub (Q.adapted_χ i)
      memLp_γ := fun i => (P.memLp_γ i).sub (Q.memLp_γ i)
      adapted_γ := fun i => (P.adapted_γ i).sub (Q.adapted_γ i) }

variable (P Q : HFwdPert D)

@[simp] theorem add_χ (i : Fin N) : (P + Q).χ i = P.χ i + Q.χ i := rfl

@[simp] theorem add_γ (i : Fin N) : (P + Q).γ i = P.γ i + Q.γ i := rfl

@[simp] theorem sub_χ (i : Fin N) : (P - Q).χ i = P.χ i - Q.χ i := rfl

@[simp] theorem sub_γ (i : Fin N) : (P - Q).γ i = P.γ i - Q.γ i := rfl

/-- The integrand defects of a sum, as integrands in `L²`. -/
theorem add_γv (i : Fin N) : (P + Q).γv i = P.γv i + Q.γv i :=
  toLpMeas_add _ _ _ _ _

/-- The integrand defects of a difference, as integrands in `L²`. -/
theorem sub_γv (i : Fin N) : (P - Q).γv i = P.γv i - Q.γv i :=
  toLpMeas_sub _ _ _ _ _

end HFwdPert

namespace HBwdPert
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H}

/-- The sum of two backward defects. -/
noncomputable instance : Add (HBwdPert D) where
  add P Q :=
    { φ := fun i => P.φ i + Q.φ i
      ζ := P.ζ + Q.ζ
      memLp_φ := fun i => (P.memLp_φ i).add (Q.memLp_φ i)
      adapted_φ := fun i => (P.adapted_φ i).add (Q.adapted_φ i)
      memLp_ζ := P.memLp_ζ.add Q.memLp_ζ
      adapted_ζ := P.adapted_ζ.add Q.adapted_ζ }

/-- The difference of two backward defects. -/
noncomputable instance : Sub (HBwdPert D) where
  sub P Q :=
    { φ := fun i => P.φ i - Q.φ i
      ζ := P.ζ - Q.ζ
      memLp_φ := fun i => (P.memLp_φ i).sub (Q.memLp_φ i)
      adapted_φ := fun i => (P.adapted_φ i).sub (Q.adapted_φ i)
      memLp_ζ := P.memLp_ζ.sub Q.memLp_ζ
      adapted_ζ := P.adapted_ζ.sub Q.adapted_ζ }

variable (P Q : HBwdPert D)

@[simp] theorem add_φ (i : Fin N) : (P + Q).φ i = P.φ i + Q.φ i := rfl

@[simp] theorem add_ζ : (P + Q).ζ = P.ζ + Q.ζ := rfl

@[simp] theorem sub_φ (i : Fin N) : (P - Q).φ i = P.φ i - Q.φ i := rfl

@[simp] theorem sub_ζ : (P - Q).ζ = P.ζ - Q.ζ := rfl

end HBwdPert

namespace HVecPert
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ}

/-- The sum of two vector perturbations. -/
noncomputable instance : Add (HVecPert D n m) where
  add p q := ⟨fun a => p.fwd a + q.fwd a, fun c => p.bwd c + q.bwd c⟩

/-- The difference of two vector perturbations. -/
noncomputable instance : Sub (HVecPert D n m) where
  sub p q := ⟨fun a => p.fwd a - q.fwd a, fun c => p.bwd c - q.bwd c⟩

variable (p q : HVecPert D n m)

@[simp] theorem add_fwd (a : Fin n) : (p + q).fwd a = p.fwd a + q.fwd a := rfl

@[simp] theorem add_bwd (c : Fin m) : (p + q).bwd c = p.bwd c + q.bwd c := rfl

@[simp] theorem sub_fwd (a : Fin n) : (p - q).fwd a = p.fwd a - q.fwd a := rfl

@[simp] theorem sub_bwd (c : Fin m) : (p - q).bwd c = p.bwd c - q.bwd c := rfl

end HVecPert

/-! ### Absorbing a source into the coefficient values -/

variable {D : HGridDrivers μ N H}

/-- The forward half with the state of `F` and the coefficient values shifted by the defects `P`:
`b + χ`, `s + γ`. -/
noncomputable def HForwardData.withSource (F : HForwardData D) (P : HFwdPert D) :
    HForwardData D :=
  ⟨F.X, fun i ω => F.b i ω + P.χ i ω, fun i ω => F.s i ω + P.γ i ω, F.memLp_X, F.adapted_X,
    fun i => (F.memLp_b i).add (P.memLp_χ i), fun i => (F.adapted_b i).add (P.adapted_χ i),
    fun i => (F.memLp_s i).add (P.memLp_γ i), fun i => (F.adapted_s i).add (P.adapted_γ i)⟩

/-- The backward half with the state of `B` and the coefficient values shifted by the defects
`Q`: `f − φ`, `g + ζ`. -/
noncomputable def HBackwardData.withSource (B : HBackwardData D) (Q : HBwdPert D) :
    HBackwardData D :=
  ⟨B.Y, B.Z, B.M, fun i ω => B.f i ω - Q.φ i ω, fun ω => B.g ω + Q.ζ ω, B.memLp_Y, B.adapted_Y,
    B.memLp_Z, B.adapted_Z, B.memLp_M, B.adapted_M,
    fun i => (B.memLp_f i).sub (Q.memLp_φ i), fun i => (B.adapted_f i).sub (Q.adapted_φ i),
    B.memLp_g.add Q.memLp_ζ, B.adapted_g.add Q.adapted_ζ, B.M_zero, B.M_mart, B.M_orth⟩

/-- The vector tuple with the state of `Θ` and the coefficient values shifted by the source. -/
noncomputable def HVecTuple.withSource {n m : ℕ} (Θ : HVecTuple D n m) (s : HVecPert D n m) :
    HVecTuple D n m :=
  ⟨fun a => (Θ.fwd a).withSource (s.fwd a), fun c => (Θ.bwd c).withSource (s.bwd c)⟩

/-- The shifted forward integrand is the sum of the forward integrand and the integrand defect,
as integrands in `L²`. -/
theorem HForwardData.withSource_sv (F : HForwardData D) (P : HFwdPert D) (i : Fin N) :
    (F.withSource P).sv i = F.sv i + P.γv i :=
  toLpMeas_add _ _ _ _ _

/-- A forward half satisfying the perturbed relation with defects `P` satisfies the Euler relation
once its coefficient values absorb `P`. -/
theorem HForwardData.IsPerturbed.isScheme_withSource {F : HForwardData D} {P : HFwdPert D}
    (h : F.IsPerturbed P) : (F.withSource P).IsScheme := by
  intro i
  rw [HForwardData.withSource_sv]
  exact h i

/-- A backward half satisfying the perturbed relations with defects `Q` satisfies the Euler
relations once its coefficient values absorb `Q`. -/
theorem HBackwardData.IsPerturbed.isScheme_withSource {B : HBackwardData D} {Q : HBwdPert D}
    (h : B.IsPerturbed Q) : (B.withSource Q).IsScheme :=
  ⟨h.backward, h.terminal⟩

/-- A forward half satisfying the perturbed relation with defects `P₂` satisfies, once its
coefficient values absorb `P₁`, the perturbed relation with defects `P₂ − P₁`. -/
theorem HForwardData.IsPerturbed.withSource_sub {F : HForwardData D} {P₂ : HFwdPert D}
    (h : F.IsPerturbed P₂) (P₁ : HFwdPert D) : (F.withSource P₁).IsPerturbed (P₂ - P₁) := by
  intro i
  have e : (F.withSource P₁).sv i + (P₂ - P₁).γv i = F.sv i + P₂.γv i := by
    rw [HForwardData.withSource_sv, HFwdPert.sub_γv]; abel
  rw [e]
  filter_upwards [h i] with ω hω
  change F.X i.succ ω = F.X i.castSucc ω + D.τ * (F.b i ω + P₁.χ i ω + (P₂.χ i ω - P₁.χ i ω))
    + (D.step i).incrFun (F.sv i + P₂.γv i) ω
  rw [hω]
  ring

/-- A backward half satisfying the perturbed relations with defects `Q₂` satisfies, once its
coefficient values absorb `Q₁`, the perturbed relations with defects `Q₂ − Q₁`. -/
theorem HBackwardData.IsPerturbed.withSource_sub {B : HBackwardData D} {Q₂ : HBwdPert D}
    (h : B.IsPerturbed Q₂) (Q₁ : HBwdPert D) : (B.withSource Q₁).IsPerturbed (Q₂ - Q₁) where
  backward i := by
    filter_upwards [h.backward i] with ω hω
    change B.Y i.succ ω = B.Y i.castSucc ω - D.τ * (B.f i ω - Q₁.φ i ω - (Q₂.φ i ω - Q₁.φ i ω))
      + (D.step i).incrFun (B.Zv i) ω + (B.M i.succ ω - B.M i.castSucc ω)
    rw [hω]
    ring
  terminal := by
    filter_upwards [h.terminal] with ω hω
    change B.Y (Fin.last N) ω = B.g ω + Q₁.ζ ω + (Q₂.ζ ω - Q₁.ζ ω)
    rw [hω]
    ring

/-! ### Congruence of the coefficient differences -/

namespace HGridTuple
open MVFBSDEJ APosteriori

variable {Θ₁ Θ₁' Θ₂ Θ₂' : HGridTuple D}

theorem db_congr (i : Fin N) (h : ∀ ω, Θ₁.b i ω - Θ₁'.b i ω = Θ₂.b i ω - Θ₂'.b i ω) :
    Θ₁.db Θ₁' i = Θ₂.db Θ₂' i := by
  unfold db bv
  rw [← MemLp.toLp_sub (Θ₁.memLp_b i) (Θ₁'.memLp_b i),
    ← MemLp.toLp_sub (Θ₂.memLp_b i) (Θ₂'.memLp_b i)]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun ω => by
    simp only [Pi.sub_apply]; exact h ω)

theorem df_congr (i : Fin N) (h : ∀ ω, Θ₁.f i ω - Θ₁'.f i ω = Θ₂.f i ω - Θ₂'.f i ω) :
    Θ₁.df Θ₁' i = Θ₂.df Θ₂' i := by
  unfold df fv
  rw [← MemLp.toLp_sub (Θ₁.memLp_f i) (Θ₁'.memLp_f i),
    ← MemLp.toLp_sub (Θ₂.memLp_f i) (Θ₂'.memLp_f i)]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun ω => by
    simp only [Pi.sub_apply]; exact h ω)

theorem dg_congr (h : ∀ ω, Θ₁.g ω - Θ₁'.g ω = Θ₂.g ω - Θ₂'.g ω) : Θ₁.dg Θ₁' = Θ₂.dg Θ₂' := by
  unfold dg gv
  rw [← MemLp.toLp_sub Θ₁.memLp_g Θ₁'.memLp_g, ← MemLp.toLp_sub Θ₂.memLp_g Θ₂'.memLp_g]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun ω => by
    simp only [Pi.sub_apply]; exact h ω)

theorem eδs_congr (i : Fin N) (h : ∀ ω, Θ₁.s i ω - Θ₁'.s i ω = Θ₂.s i ω - Θ₂'.s i ω) :
    Θ₁.eδs Θ₁' i = Θ₂.eδs Θ₂' i := by
  unfold eδs
  simp only [h]

theorem pairZ_congr (i : Fin N) (hs : ∀ ω, Θ₁.s i ω - Θ₁'.s i ω = Θ₂.s i ω - Θ₂'.s i ω)
    (hZ : ∀ ω, Θ₁.Z i ω - Θ₁'.Z i ω = Θ₂.Z i ω - Θ₂'.Z i ω) :
    Θ₁.pairZ Θ₁' i = Θ₂.pairZ Θ₂' i := by
  unfold pairZ
  simp only [hs, hZ]

end HGridTuple

/-! ### Invariance of the tuple-level bounds under a common shift -/

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {n m : ℕ}

section Invariance

variable (Θ Θ' : HVecTuple D n m) (s : HVecPert D n m)

theorem withSource_fwdTuple_db (a : Fin n) (i : Fin N) :
    ((Θ.withSource s).fwdTuple a).db ((Θ'.withSource s).fwdTuple a) i
      = (Θ.fwdTuple a).db (Θ'.fwdTuple a) i :=
  HGridTuple.db_congr i fun ω => by
    change (Θ.fwd a).b i ω + (s.fwd a).χ i ω - ((Θ'.fwd a).b i ω + (s.fwd a).χ i ω)
      = (Θ.fwd a).b i ω - (Θ'.fwd a).b i ω
    ring

theorem withSource_fwdTuple_eδs (a : Fin n) (i : Fin N) :
    ((Θ.withSource s).fwdTuple a).eδs ((Θ'.withSource s).fwdTuple a) i
      = (Θ.fwdTuple a).eδs (Θ'.fwdTuple a) i :=
  HGridTuple.eδs_congr i fun ω => by
    change (Θ.fwd a).s i ω + (s.fwd a).γ i ω - ((Θ'.fwd a).s i ω + (s.fwd a).γ i ω)
      = (Θ.fwd a).s i ω - (Θ'.fwd a).s i ω
    abel

theorem withSource_bwdTuple_df (c : Fin m) (i : Fin N) :
    ((Θ.withSource s).bwdTuple c).df ((Θ'.withSource s).bwdTuple c) i
      = (Θ.bwdTuple c).df (Θ'.bwdTuple c) i :=
  HGridTuple.df_congr i fun ω => by
    change (Θ.bwd c).f i ω - (s.bwd c).φ i ω - ((Θ'.bwd c).f i ω - (s.bwd c).φ i ω)
      = (Θ.bwd c).f i ω - (Θ'.bwd c).f i ω
    ring

theorem withSource_bwdTuple_dg (c : Fin m) :
    ((Θ.withSource s).bwdTuple c).dg ((Θ'.withSource s).bwdTuple c)
      = (Θ.bwdTuple c).dg (Θ'.bwdTuple c) :=
  HGridTuple.dg_congr fun ω => by
    change (Θ.bwd c).g ω + (s.bwd c).ζ ω - ((Θ'.bwd c).g ω + (s.bwd c).ζ ω)
      = (Θ.bwd c).g ω - (Θ'.bwd c).g ω
    ring

variable (G : Matrix (Fin m) (Fin n) ℝ)

theorem withSource_mixTuple_db (c : Fin m) (i : Fin N) :
    ((Θ.withSource s).mixTuple G c).db ((Θ'.withSource s).mixTuple G c) i
      = (Θ.mixTuple G c).db (Θ'.mixTuple G c) i :=
  HGridTuple.db_congr i fun ω => by
    change ∑ a, G c a * ((Θ.fwd a).b i ω + (s.fwd a).χ i ω)
        - ∑ a, G c a * ((Θ'.fwd a).b i ω + (s.fwd a).χ i ω)
      = ∑ a, G c a * (Θ.fwd a).b i ω - ∑ a, G c a * (Θ'.fwd a).b i ω
    simp only [mul_add, Finset.sum_add_distrib]
    ring

theorem withSource_mixTuple_df (c : Fin m) (i : Fin N) :
    ((Θ.withSource s).mixTuple G c).df ((Θ'.withSource s).mixTuple G c) i
      = (Θ.mixTuple G c).df (Θ'.mixTuple G c) i :=
  HGridTuple.df_congr i fun ω => by
    change (Θ.bwd c).f i ω - (s.bwd c).φ i ω - ((Θ'.bwd c).f i ω - (s.bwd c).φ i ω)
      = (Θ.bwd c).f i ω - (Θ'.bwd c).f i ω
    ring

theorem withSource_mixTuple_dg (c : Fin m) :
    ((Θ.withSource s).mixTuple G c).dg ((Θ'.withSource s).mixTuple G c)
      = (Θ.mixTuple G c).dg (Θ'.mixTuple G c) :=
  HGridTuple.dg_congr fun ω => by
    change (Θ.bwd c).g ω + (s.bwd c).ζ ω - ((Θ'.bwd c).g ω + (s.bwd c).ζ ω)
      = (Θ.bwd c).g ω - (Θ'.bwd c).g ω
    ring

theorem withSource_mixTuple_pairZ (c : Fin m) (i : Fin N) :
    ((Θ.withSource s).mixTuple G c).pairZ ((Θ'.withSource s).mixTuple G c) i
      = (Θ.mixTuple G c).pairZ (Θ'.mixTuple G c) i :=
  HGridTuple.pairZ_congr i
    (fun ω => by
      change ∑ a, G c a • ((Θ.fwd a).s i ω + (s.fwd a).γ i ω)
          - ∑ a, G c a • ((Θ'.fwd a).s i ω + (s.fwd a).γ i ω)
        = ∑ a, G c a • (Θ.fwd a).s i ω - ∑ a, G c a • (Θ'.fwd a).s i ω
      simp only [smul_add, Finset.sum_add_distrib]
      abel)
    (fun _ => rfl)

end Invariance

variable {Θ Θ' : HVecTuple D n m} {s : HVecPert D n m}

/-- A vector tuple solving the scheme with source `s` is an exact solution once its coefficient
values absorb the source. -/
theorem IsPerturbedScheme.isScheme_withSource (h : Θ.IsPerturbedScheme s) :
    (Θ.withSource s).IsScheme :=
  ⟨fun a => (h.fwd a).isScheme_withSource, fun c => (h.bwd c).isScheme_withSource⟩

/-- A vector tuple solving the scheme with source `s₂` solves, once its coefficient values absorb
the source `s₁`, the scheme with source `s₂ − s₁`. -/
theorem IsPerturbedScheme.withSource_sub {s₂ : HVecPert D n m} (h : Θ.IsPerturbedScheme s₂)
    (s₁ : HVecPert D n m) : (Θ.withSource s₁).IsPerturbedScheme (s₂ - s₁) :=
  ⟨fun a => (h.fwd a).withSource_sub (s₁.fwd a), fun c => (h.bwd c).withSource_sub (s₁.bwd c)⟩

/-- The Lipschitz bounds on the vector coefficient differences are invariant under a common
shift of the coefficient values. -/
theorem LipschitzDiff.withSource {L : ℝ} (h : Θ.LipschitzDiff Θ' L) :
    (Θ.withSource s).LipschitzDiff (Θ'.withSource s) L where
  b i := by simp only [withSource_fwdTuple_db]; exact h.b i
  s i := by simp only [withSource_fwdTuple_eδs]; exact h.s i
  f i := by simp only [withSource_bwdTuple_df]; exact h.f i
  g := by simp only [withSource_bwdTuple_dg]; exact h.g

/-- The `G`-monotonicity along two vector tuples is invariant under a common shift of the
coefficient values. -/
theorem MonotoneDiff.withSource [IsFiniteMeasure μ] {G : Matrix (Fin m) (Fin n) ℝ}
    {α β₁ β₂ : ℝ} (h : Θ.MonotoneDiff Θ' G α β₁ β₂) :
    (Θ.withSource s).MonotoneDiff (Θ'.withSource s) G α β₁ β₂ where
  terminal := by simp only [withSource_mixTuple_dg]; exact h.terminal
  interior i := by
    unfold Bmono HGridTuple.Bmono
    simp only [withSource_mixTuple_db, withSource_mixTuple_df, withSource_mixTuple_pairZ]
    exact h.interior i

end HVecTuple

/-! ### The threshold and the constant of Proposition 3.5 by branch -/

section Rank

variable {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (L T α β₁ β₂ : ℝ)

open Classical in
/-- The mesh threshold of Proposition 3.5 for `G` of full rank, by the branch of the closure:
`meshStab` at `β₁ / (c_G (‖G‖² + 1))` when `β₁ > 0` and `m ≤ n`, and `meshStabB` at
`c_G (‖G‖² + 1) α⁻¹`, `c_G (‖G‖² + 1) β₂⁻¹` otherwise, `c_G = s_min(G)⁻²`. -/
noncomputable def meshOfRank : ℝ :=
  if 0 < β₁ ∧ m ≤ n then meshStab L T (β₁ / ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1)))
  else meshStabB L T ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1) * α⁻¹)
    ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1) * β₂⁻¹)

open Classical in
/-- The constant of Proposition 3.5 for `G` of full rank, by the branch of the closure:
`constStab` at `β₁ / (c_G (‖G‖² + 1))` when `β₁ > 0` and `m ≤ n`, and `constStabB` at
`c_G (‖G‖² + 1) α⁻¹`, `c_G (‖G‖² + 1) β₂⁻¹` otherwise, `c_G = s_min(G)⁻²`. -/
noncomputable def constOfRank : ℝ :=
  if 0 < β₁ ∧ m ≤ n then constStab L T (β₁ / ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1)))
  else constStabB L T ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1) * α⁻¹)
    ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1) * β₂⁻¹)

variable {G L T α β₁ β₂}

/-- The threshold of the rank case is positive. -/
theorem meshOfRank_pos (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0) (hL : 0 ≤ L)
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hβ₂ : 0 ≤ β₂) : 0 < meshOfRank G L T α β₁ β₂ := by
  have hcG : 0 < (sMin G ^ 2)⁻¹ := inv_pos.mpr (pow_pos (sMin_pos G hG hn hm) 2)
  unfold meshOfRank
  split_ifs with hcase
  · have := hcase.1
    exact meshStab_pos hL hT (by positivity)
  · exact meshStabB_pos hL hT (by positivity) (by positivity)

/-- The stability constant of the rank case is nonnegative. -/
theorem constOfRank_nonneg (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0) (hL : 0 ≤ L)
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hβ₂ : 0 ≤ β₂) : 0 ≤ constOfRank G L T α β₁ β₂ := by
  have hcG : 0 < (sMin G ^ 2)⁻¹ := inv_pos.mpr (pow_pos (sMin_pos G hG hn hm) 2)
  unfold constOfRank
  split_ifs with hcase
  · have := hcase.1
    exact constStab_nonneg hL hT (by positivity)
  · exact constStabB_nonneg hL hT (by positivity) (by positivity)

end Rank

namespace HVecTuple
open MVFBSDEJ APosteriori

variable [IsProbabilityMeasure μ] {n m : ℕ} {Θ Θ' : HVecTuple D n m} {pert : HVecPert D n m}
  {G : Matrix (Fin m) (Fin n) ℝ}

/-- **Coefficient-perturbation stability below the explicit threshold** (Proposition 3.5, both
branches): for `G` of full rank, `m, n ≥ 1`, and constants satisfying the conditions of
Assumption 2.5, for every exact vector solution `Θ` and perturbed vector tuple `Θ'` with
perturbation data of norm `P`, under the squared Lipschitz bounds with constant `L` and the
`G`-monotonicity along the two tuples, on every grid of horizon `N τ ≤ T` and mesh
`τ ≤ meshOfRank G L T α β₁ β₂`,
`max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|²
  ≤ constOfRank G L T α β₁ β₂ (E|δX₀|² + E|ζ|² + P)`. -/
theorem stability_of_rank_mesh (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    {α β₁ β₂ : ℝ} (hc : Constants n m α β₁ β₂) (hΘ : Θ.IsScheme)
    (h' : Θ'.IsPerturbedScheme pert) {L : ℝ} (hL : 0 ≤ L) (hLip : Θ.LipschitzDiff Θ' L)
    (hmono : Θ.MonotoneDiff Θ' G α β₁ β₂) {T : ℝ} (hT : (N : ℝ) * D.τ ≤ T)
    (hτ : D.τ ≤ meshOfRank G L T α β₁ β₂) :
    Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
      ≤ constOfRank G L T α β₁ β₂ * Θ.dataSq Θ' pert := by
  unfold meshOfRank at hτ
  unfold constOfRank
  split_ifs at hτ ⊢ with hcase
  · exact stability_mesh_of_rank hG hcase.2 hm hn hΘ h' hL hLip hc.α_nonneg hcase.1
      hc.β₂_nonneg hmono hT hτ
  · have hBcase : n ≤ m ∧ 0 < α ∧ 0 < β₂ := by
      rcases lt_trichotomy m n with hlt | heq | hgt
      · exact absurd ⟨hc.rank_lt hlt, hlt.le⟩ hcase
      · have hb1 : β₁ = 0 := by
          by_contra hne
          exact hcase ⟨lt_of_le_of_ne hc.β₁_nonneg (Ne.symm hne), heq.le⟩
        have h1 := hc.terminal_or_backward
        have h2 := hc.backward_or_forward
        exact ⟨heq.ge, by linarith, by linarith⟩
      · exact ⟨hgt.le, hc.rank_gt hgt⟩
    exact stabilityB_mesh_of_rank hG hBcase.1 hm hn hΘ h' hL hLip hBcase.2.1 hc.β₁_nonneg
      hBcase.2.2 hmono hT hτ

/-- **Coefficient-perturbation stability for two vector tuples with sources** (Proposition 3.5,
both branches): if `Θ` solves the scheme with source `s₁` and `Θ'` with source `s₂`, under the
Lipschitz bounds and the `G`-monotonicity along the two tuples, below the threshold
`meshOfRank G L T α β₁ β₂`,
`max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|²
  ≤ constOfRank G L T α β₁ β₂ (E|δX₀|² + E|ζ₂ − ζ₁|² + P(s₂ − s₁))`. -/
theorem stability_of_sources (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    {α β₁ β₂ : ℝ} (hc : Constants n m α β₁ β₂) {s₁ s₂ : HVecPert D n m}
    (hΘ : Θ.IsPerturbedScheme s₁) (h' : Θ'.IsPerturbedScheme s₂) {L : ℝ} (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θ' L) (hmono : Θ.MonotoneDiff Θ' G α β₁ β₂) {T : ℝ}
    (hT : (N : ℝ) * D.τ ≤ T) (hτ : D.τ ≤ meshOfRank G L T α β₁ β₂) :
    Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
      ≤ constOfRank G L T α β₁ β₂ * Θ.dataSq Θ' (s₂ - s₁) :=
  stability_of_rank_mesh hG hm hn hc hΘ.isScheme_withSource (h'.withSource_sub s₁) hL
    hLip.withSource hmono.withSource hT hτ

end HVecTuple

end APosteriori.CoupledFBSDEJ
