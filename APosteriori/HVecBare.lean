/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HGridResidualPaths
import APosteriori.HVecFollows

/-!
# Bare candidates, the estimator and the true discrete error

A candidate of the a-posteriori estimate is an element of the discrete solution space `𝒮_π`:
square-integrable adapted forward and backward states `Xᵢ ∈ ℝⁿ`, `Yᵢ ∈ ℝᵐ` at the nodes, integrands
at the steps, and an admissible orthogonal martingale `M ∈ ℝᵐ` with `M₀ = 0` (Definition 3.3),
carrying no coefficient values. At a Lévy driver the integrand of the backward coordinate `c` is
the pair `(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν)` of the row `c` of `Z ∈ ℝ^{m×d}` and the coordinate `c` of
`U ∈ L²(ν; ℝᵐ)`. Admissibility is the martingale property `E[ΔMᵢ | ℱᵢ] = 0` with the
orthogonality `E[ΔMᵢ · Iᵢ U] = 0` of the increments to the increments `Iᵢ U` of every
square-integrable `ℱᵢ`-measurable integrand `U`.

For coefficients `C = (b, σ, h, f, g)` on the tuple space and an initial datum `ξ₀`, the cumulative
estimator of Definition 3.9 evaluates `C` along the candidate, at the nodes `t_i = i T / N`, the
node states `Θᵢ` and their laws:

`Eπ = E|X₀ − ξ₀|² + E|Y_N − g(X_N, Law X_N)|² + maxᵢ E|Cˣᵢ|² + maxᵢ E|Cʸᵢ|²`,

`Cˣᵢ = X_{i+1} − X₀ − ∑_{j ≤ i} (b(t_j, Θ_j, Law Θ_j) τ + I_j (σ, h)(t_j, Θ_j, Law Θ_j))`,

`Cʸᵢ = Y_{i+1} − Y₀ + ∑_{j ≤ i} (f(t_j, Θ_j, Law Θ_j) τ − I_j (Z_j, U_j)) − M_{i+1}`,

where at a Lévy driver the increment `I_j` is the continuous linear extension of
`1_B (z, u) ↦ 1_B (z · ΔW_j + ∫_E u ΔÑ_j)`, `B ∈ ℱ_j`, to the square-integrable
`ℱ_j`-measurable integrands. The true discrete error of Definition 3.10 against a second tuple is

`Dπ = maxₖ E|δXₖ|² + maxₖ E|δYₖ|² + ∑ᵢ τ (E|δZᵢ|²_F + E‖δUᵢ‖²_{L²(ν)}) + E|δM_N|²`.

A bare candidate becomes a vector tuple with zero coefficient values (`HVecCand.toTuple`), and
under the node Lipschitz bounds and the joint Borel measurability of §2.3 its follower carries the
coefficient values of `C` along its state. The a-posteriori record of the follower against an
exact vector solution with initial value `ξ₀` has the estimator `Eπ` and the true error `Dπ` above,
and the true error of any vector tuple depends on its state alone.

## Main definitions

* `HVecCand` — a bare candidate: states, integrands and an admissible orthogonal martingale.
* `HVecCand.toTuple`, `HVecTuple.cand` — a bare candidate as a vector tuple with zero coefficient
  values, and the bare candidate of a vector tuple.
* `HVecCand.follower` — the follower of a bare candidate: its state with the coefficients read
  along it.
* `HVecCand.resX`, `HVecCand.resY`, `HVecCand.Epi` — the cumulative residual paths and the
  estimator of Definition 3.9.
* `HVecCand.Dpi` — the true discrete error of Definition 3.10.

## Main statements

* `HVecCand.Dpi_eq_fst_add_snd` — the integrand term of `Dπ` in the Brownian and jump energies.
* `HVecTuple.Dpi_apostOf` — the true discrete error of the record of a vector tuple is `Dπ` of the
  bare candidates.
* `HVecCand.Epi_apostOf_follower` — the estimator of the record of the follower is `Eπ` of the
  bare candidate.
-/

open MeasureTheory ProbabilityTheory Filter APosteriori.OneStep MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-! ### Bare candidates -/

variable (D : HGridDrivers μ N H) in
/-- A bare candidate with `n` forward and `m` backward coordinates over the drivers: forward and
backward states, square integrable and adapted to the node σ-algebras, square-integrable
`ℱᵢ`-measurable `H`-valued integrands at the steps, and on every backward coordinate a
square-integrable adapted process `M` with `M₀ = 0` whose increments are martingale differences
orthogonal to the increments `Iᵢ U` of every square-integrable `ℱᵢ`-measurable integrand. -/
structure HVecCand (n m : ℕ) where
  /-- The forward states. -/
  X : Fin n → Fin (N + 1) → Ω → ℝ
  /-- The backward states. -/
  Y : Fin m → Fin (N + 1) → Ω → ℝ
  /-- The integrands. -/
  Z : Fin m → Fin N → Ω → H
  /-- The orthogonal martingales. -/
  M : Fin m → Fin (N + 1) → Ω → ℝ
  memLp_X : ∀ a i, MemLp (X a i) 2 μ
  adapted_X : ∀ a i, StronglyMeasurable[D.ℱ i] (X a i)
  memLp_Y : ∀ c i, MemLp (Y c i) 2 μ
  adapted_Y : ∀ c i, StronglyMeasurable[D.ℱ i] (Y c i)
  memLp_Z : ∀ c i, MemLp (Z c i) 2 μ
  adapted_Z : ∀ c (i : Fin N), StronglyMeasurable[D.ℱ i.castSucc] (Z c i)
  memLp_M : ∀ c i, MemLp (M c i) 2 μ
  adapted_M : ∀ c i, StronglyMeasurable[D.ℱ i] (M c i)
  M_zero : ∀ c, M c 0 =ᵐ[μ] 0
  /-- The martingale property `E[Mᵢ₊₁ − Mᵢ | ℱᵢ] = 0`. -/
  M_mart : ∀ c (i : Fin N),
    μ[fun ω => M c i.succ ω - M c i.castSucc ω | D.ℱ i.castSucc] =ᵐ[μ] 0
  /-- The orthogonality `⟪Iᵢ U, Mᵢ₊₁ − Mᵢ⟫ = 0` for every square-integrable `ℱᵢ`-measurable
  integrand `U`. -/
  M_orth : ∀ c (i : Fin N) (U : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ),
    inner ℝ ((D.step i).I U) ((memLp_M c i.succ).toLp _ - (memLp_M c i.castSucc).toLp _) = 0

namespace HVecCand
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ} (Θ : HVecCand D n m)

/-- The vector tuple of a bare candidate, with zero coefficient values. -/
def toTuple : HVecTuple D n m where
  fwd a :=
    { X := Θ.X a
      b := fun _ _ => 0
      s := fun _ _ => 0
      memLp_X := Θ.memLp_X a
      adapted_X := Θ.adapted_X a
      memLp_b := fun _ => MemLp.zero
      adapted_b := fun _ => stronglyMeasurable_const
      memLp_s := fun _ => MemLp.zero
      adapted_s := fun _ => stronglyMeasurable_const }
  bwd c :=
    { Y := Θ.Y c
      Z := Θ.Z c
      M := Θ.M c
      f := fun _ _ => 0
      g := fun _ => 0
      memLp_Y := Θ.memLp_Y c
      adapted_Y := Θ.adapted_Y c
      memLp_Z := Θ.memLp_Z c
      adapted_Z := Θ.adapted_Z c
      memLp_M := Θ.memLp_M c
      adapted_M := Θ.adapted_M c
      memLp_f := fun _ => MemLp.zero
      adapted_f := fun _ => stronglyMeasurable_const
      memLp_g := MemLp.zero
      adapted_g := stronglyMeasurable_const
      M_zero := Θ.M_zero c
      M_mart := Θ.M_mart c
      M_orth := Θ.M_orth c }

end HVecCand

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ}

/-- The bare candidate of a vector tuple: its states, integrands and martingales. -/
def cand (Θ : HVecTuple D n m) : HVecCand D n m where
  X a := (Θ.fwd a).X
  Y c := (Θ.bwd c).Y
  Z c := (Θ.bwd c).Z
  M c := (Θ.bwd c).M
  memLp_X a := (Θ.fwd a).memLp_X
  adapted_X a := (Θ.fwd a).adapted_X
  memLp_Y c := (Θ.bwd c).memLp_Y
  adapted_Y c := (Θ.bwd c).adapted_Y
  memLp_Z c := (Θ.bwd c).memLp_Z
  adapted_Z c := (Θ.bwd c).adapted_Z
  memLp_M c := (Θ.bwd c).memLp_M
  adapted_M c := (Θ.bwd c).adapted_M
  M_zero c := (Θ.bwd c).M_zero
  M_mart c := (Θ.bwd c).M_mart
  M_orth c := (Θ.bwd c).M_orth

end HVecTuple

/-! ### The follower of a bare candidate -/

section Follower

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} [IsProbabilityMeasure μ]
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {C : Coeffs ν n m d} {T L : ℝ} {ℱ : Filtration ℝ mΩ}

namespace HVecCand
open MVFBSDEJ APosteriori

variable (Θ : HVecCand D n m) (hT : 0 ≤ T) (hJ : JointBorel T C) (hD : D.LeFiltration ℱ T)
  (hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C)
  (hLT : TerminalLipschitz ℱ μ T L C.g)

/-- The follower of a bare candidate: the vector tuple with its states, integrands and
martingales and the coefficient values of `C` read along its node states and their laws. -/
noncomputable def follower : HVecTuple (N := N) D n m :=
  Θ.toTuple.following hT hJ hD hL hLT

theorem follows_follower : (Θ.follower hT hJ hD hL hLT).Follows C T :=
  Θ.toTuple.follows_following hT hJ hD hL hLT

@[simp]
theorem cand_follower : (Θ.follower hT hJ hD hL hLT).cand = Θ := rfl

end HVecCand

end Follower

/-! ### The true discrete error -/

section TrueError

namespace HVecCand
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ}

/-- **The true discrete error** (Definition 3.10) of a candidate `Θ` against a tuple `Θ'`:
`Dπ = maxₖ E|δXₖ|² + maxₖ E|δYₖ|² + ∑ᵢ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|²`, with `E|δXₖ|² =
∑ₐ E|δX_{a,k}|²` and likewise for `Y` and `M`; at a Lévy driver
`∑_c E‖δZ_{c,i}‖² = E|δZᵢ|²_F + E‖δUᵢ‖²_{L²(ν)}`. -/
noncomputable def Dpi (Θ Θ' : HVecCand D n m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
      (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂μ)
    + Finset.univ.sup' Finset.univ_nonempty
      (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂μ)
    + ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂μ
    + ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂μ

/-- The true discrete error of a candidate against itself vanishes. -/
@[simp]
theorem Dpi_self (Θ : HVecCand D n m) : Θ.Dpi Θ = 0 := by
  simp [Dpi]

/-- For integrands in `HB × HJ` with the `L²` product norm, the integrand term of `Dπ` splits
into the energies of the two components; at a Lévy driver
`∑_c E‖δZ_{c,i}‖² = E|δZᵢ|²_F + E‖δUᵢ‖²_{L²(ν)}`. -/
theorem Dpi_eq_fst_add_snd {HB HJ : Type*} [NormedAddCommGroup HB] [InnerProductSpace ℝ HB]
    [NormedAddCommGroup HJ] [InnerProductSpace ℝ HJ] {D : HGridDrivers μ N (WithLp 2 (HB × HJ))}
    (Θ Θ' : HVecCand D n m) :
    Θ.Dpi Θ' = Finset.univ.sup' Finset.univ_nonempty
        (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂μ)
      + Finset.univ.sup' Finset.univ_nonempty
        (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂μ)
      + ∑ i, D.τ * (∑ c, ∫ ω, ‖(Θ.Z c i ω - Θ'.Z c i ω).fst‖ ^ 2 ∂μ
        + ∑ c, ∫ ω, ‖(Θ.Z c i ω - Θ'.Z c i ω).snd‖ ^ 2 ∂μ)
      + ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂μ := by
  have hS : ∀ i, ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂μ
      = ∑ c, ∫ ω, ‖(Θ.Z c i ω - Θ'.Z c i ω).fst‖ ^ 2 ∂μ
        + ∑ c, ∫ ω, ‖(Θ.Z c i ω - Θ'.Z c i ω).snd‖ ^ 2 ∂μ := fun i => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ =>
      integral_norm_sq_withLp_prod ((Θ.memLp_Z c i).sub (Θ'.memLp_Z c i))
  unfold Dpi
  simp only [hS]

end HVecCand

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {HB HJ : Type*} [NormedAddCommGroup HB] [InnerProductSpace ℝ HB]
  [NormedAddCommGroup HJ] [InnerProductSpace ℝ HJ] {D : HGridDrivers μ N (WithLp 2 (HB × HJ))}
  {n m : ℕ}

/-- **The true discrete error of the record is that of the bare candidates**: `Dπ` of the
a-posteriori record of `Θ` against `Θπ` is `Dπ` of their states, integrands and martingales, and
does not depend on the coefficient values. -/
theorem Dpi_apostOf (Θ Θπ : HVecTuple D n m) : (Θ.apostOf Θπ).Dpi = Θ.cand.Dpi Θπ.cand := by
  have hX : Θ.eX Θπ = fun k => ∑ a, ∫ ω, ((Θ.fwd a).X k ω - (Θπ.fwd a).X k ω) ^ 2 ∂μ :=
    funext fun k => Finset.sum_congr rfl fun a _ => HGridTuple.norm_dX_sq _ _ k
  have hY : Θ.eY Θπ = fun k => ∑ c, ∫ ω, ((Θ.bwd c).Y k ω - (Θπ.bwd c).Y k ω) ^ 2 ∂μ :=
    funext fun k => Finset.sum_congr rfl fun c _ => HGridTuple.norm_dY_sq _ _ k
  have hM : Θ.eMN Θπ = ∑ c, ∫ ω, ((Θ.bwd c).M (Fin.last N) ω
      - (Θπ.bwd c).M (Fin.last N) ω) ^ 2 ∂μ :=
    Finset.sum_congr rfl fun c _ => HGridTuple.norm_dM_sq _ _ _
  have hZ : ∀ i, Θ.eZ Θπ i + Θ.eU Θπ i
      = ∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂μ := fun i =>
    Θ.eZ_add_eU Θπ i
  change Finset.univ.sup' Finset.univ_nonempty (Θ.eX Θπ)
      + Finset.univ.sup' Finset.univ_nonempty (Θ.eY Θπ)
      + (∑ i, D.τ * (Θ.eZ Θπ i + Θ.eU Θπ i)) + Θ.eMN Θπ = _
  simp only [hZ]
  rw [hX, hY, hM]
  rfl

end HVecTuple

end TrueError

/-! ### The estimator -/

section Estimator

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} [IsProbabilityMeasure μ]
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}

namespace HVecCand
open MVFBSDEJ APosteriori

variable (Θ : HVecCand D n m) (C : Coeffs ν n m d) (T : ℝ)

/-- **The cumulative forward residual path** of Definition 3.9 on the forward coordinate `a`:
`Cˣᵢ = X_{i+1} − X₀ − ∑_{j ≤ i} (b(t_j, Θ_j, Law Θ_j) τ + I_j (σ, h)(t_j, Θ_j, Law Θ_j))`, with
the coefficients of `C` read along the node states of the candidate. -/
noncomputable def resX (i : Fin N) (a : Fin n) (ω : Ω) : ℝ :=
  Θ.X a i.succ ω - Θ.X a 0 ω
    - cum (fun j => D.τ * Θ.toTuple.evalB C T j a ω + D.incr j (Θ.toTuple.evalS C T j a) ω)
      i.succ

/-- **The cumulative backward residual path** of Definition 3.9 on the backward coordinate `c`:
`Cʸᵢ = Y_{i+1} − Y₀ + ∑_{j ≤ i} (f(t_j, Θ_j, Law Θ_j) τ − I_j (Z_j, U_j)) − M_{i+1}`. -/
noncomputable def resY (i : Fin N) (c : Fin m) (ω : Ω) : ℝ :=
  Θ.Y c i.succ ω - Θ.Y c 0 ω
    + cum (fun j => D.τ * Θ.toTuple.evalF C T j c ω - D.incr j (Θ.Z c j) ω) i.succ
    - Θ.M c i.succ ω

/-- **The cumulative estimator** (Definition 3.9) of a candidate for the coefficients `C` on the
grid `t_i = i T / N` and the initial datum `ξ₀`:
`Eπ = E|X₀ − ξ₀|² + E|Y_N − g(X_N, Law X_N)|² + maxᵢ E|Cˣᵢ|² + maxᵢ E|Cʸᵢ|²`, each expectation
of a squared Euclidean norm the sum over the coordinates. -/
noncomputable def Epi [NeZero N] (ξ₀ : Fin n → Ω → ℝ) : ℝ :=
  ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ
    + ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG C c ω) ^ 2 ∂μ
    + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂μ)
    + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ∫ ω, Θ.resY C T i c ω ^ 2 ∂μ)

theorem Epi_nonneg [NeZero N] (ξ₀ : Fin n → Ω → ℝ) : 0 ≤ Θ.Epi C T ξ₀ := by
  have hsq : ∀ f : Ω → ℝ, 0 ≤ ∫ ω, f ω ^ 2 ∂μ := fun f => integral_nonneg fun ω => sq_nonneg _
  have h1 : 0 ≤ ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ := Finset.sum_nonneg fun a _ => hsq _
  have h2 : 0 ≤ ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG C c ω) ^ 2 ∂μ :=
    Finset.sum_nonneg fun c _ => hsq _
  have h3 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂μ) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, NeZero.pos N⟩)
      (Finset.sum_nonneg fun a _ => hsq _)
  have h4 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => ∑ c, ∫ ω, Θ.resY C T i c ω ^ 2 ∂μ) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, NeZero.pos N⟩)
      (Finset.sum_nonneg fun c _ => hsq _)
  unfold Epi
  positivity

variable {C T} {L : ℝ} {ℱ : Filtration ℝ mΩ} (hT : 0 ≤ T) (hJ : JointBorel T C)
  (hD : D.LeFiltration ℱ T) (hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C)
  (hLT : TerminalLipschitz ℱ μ T L C.g)

/-- **The estimator of the record of the follower is the estimator of the candidate**: against an
exact vector solution with initial value `ξ₀`, the estimator of the a-posteriori record of the
follower of a bare candidate is `Eπ` of Definition 3.9 for the candidate. -/
theorem Epi_apostOf_follower [NeZero N] (Θπ : HVecTuple D n m) {ξ₀ : Fin n → Ω → ℝ}
    (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[μ] ξ₀ a) :
    ((Θ.follower hT hJ hD hL hLT).apostOf Θπ).Epi = Θ.Epi C T ξ₀ := by
  set Θf := Θ.follower hT hJ hD hL hLT with hΘf
  have h0 : ∑ a, ‖(Θf.fwdTuple a).rX0 (Θπ.fwdTuple a)‖ ^ 2
      = ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [HGridTuple.norm_rX0_sq_eq]
    refine integral_congr_ae ?_
    filter_upwards [hξ a] with ω hω
    change (Θ.X a 0 ω - (Θπ.fwd a).X 0 ω) ^ 2 = _
    rw [hω]
  have hT' : ∑ c, ‖(Θf.bwdTuple c).rYT‖ ^ 2
      = ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG C c ω) ^ 2 ∂μ :=
    Finset.sum_congr rfl fun c _ => HGridTuple.norm_rYT_sq_eq _
  have hX : (fun i => ∑ a, ‖(Θf.fwdTuple a).CX i‖ ^ 2)
      = fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂μ := by
    funext i
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [HGridTuple.norm_CX_sq_eq]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hs : ∀ j, (D.step j).incrFun ((Θf.fwdTuple a).sv j)
        = D.incr j (Θ.toTuple.evalS C T j a) := fun j =>
      (D.incr_eq j _ _).symm
    simp only [hs]
    rfl
  have hY : (fun i => ∑ c, ‖(Θf.bwdTuple c).CY i‖ ^ 2)
      = fun i => ∑ c, ∫ ω, Θ.resY C T i c ω ^ 2 ∂μ := by
    funext i
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [HGridTuple.norm_CY_sq_eq]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hz : ∀ j, (D.step j).incrFun ((Θf.bwdTuple c).Zv j) = D.incr j (Θ.Z c j) := fun j =>
      (D.incr_eq j _ _).symm
    simp only [hz]
    rfl
  change ∑ a, ‖(Θf.fwdTuple a).rX0 (Θπ.fwdTuple a)‖ ^ 2 + ∑ c, ‖(Θf.bwdTuple c).rYT‖ ^ 2
      + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ‖(Θf.fwdTuple a).CX i‖ ^ 2)
      + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ‖(Θf.bwdTuple c).CY i‖ ^ 2) = _
  rw [h0, hT', hX, hY]
  rfl

end HVecCand

end Estimator

end APosteriori.CoupledFBSDEJ
