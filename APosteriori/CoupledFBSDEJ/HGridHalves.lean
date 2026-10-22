/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridHalves
import APosteriori.CoupledFBSDEJ.HGridStability

/-!
# The forward and backward halves of a grid tuple with Hilbert-valued integrands

Let `H` be a real inner product space, with an `L²` increment step `Iᵢ` at each node. A grid tuple
with `H`-valued integrands splits into a forward half — the state with the drift and the
`H`-valued forward-integrand values along it — and a backward half — the backward value, the
`H`-valued integrand, the orthogonal martingale, and the driver and terminal values. The Euler
relations split accordingly, and both halves are closed under real linear combinations: the
increment `Iᵢ` is linear, so the forward relation is linear in the forward half, almost
everywhere.

A tuple with `n` forward and `m` backward coordinates is a family of halves. At a Lévy driver
with `H = ℝᵈ × L²(ν)`, the integrand of the backward coordinate `k` is the pair `(Z_{k·}, U_k)` of
the `k`-th row of `Z ∈ ℝ^{m×d}` and the `k`-th coordinate of `U ∈ L²(ν; ℝᵐ)`, and the forward
integrand of the forward coordinate `a` is `(σ_{a·}, h_a)`.

## Main definitions

* `HForwardData`, `HBackwardData`, `HGridTuple.ofHalves` — the halves and their assembly.
* `HForwardData.IsScheme`, `HBackwardData.IsScheme` — the halves of the Euler relations.
* `HForwardData.zero`, `HBackwardData.zero` — the zero halves.
* `HForwardData.lin`, `HBackwardData.lin` — linear combinations of halves.

## Main statements

* `toLp_sum_smul`, `toLpMeas_sum_smul` — `MeasureTheory.MemLp.toLp` of a linear combination of
  functions.
* `L2IncrementStep.incrFun_zero`, `L2IncrementStep.incrFun_sum_smul` — the representative of
  an increment is linear, almost everywhere.
* `HGridTuple.isScheme_ofHalves_iff` — the split of the Euler relations.
* `HForwardData.IsScheme.lin` — linear combinations of forward halves satisfying the forward
  Euler relation satisfy it.
-/

namespace APosteriori.OneStep
open APosteriori

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### Linear combinations in `L²` -/

section Lin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- `MemLp.toLp` of a linear combination of vector-valued functions is the linear combination of
their classes. -/
theorem toLp_sum_smul (r : ι → ℝ) (F : ι → Ω → E) (hF : ∀ a, MemLp (F a) 2 μ)
    (h : MemLp (fun ω => ∑ a, r a • F a ω) 2 μ) :
    h.toLp _ = ∑ a, r a • (hF a).toLp (F a) := by
  refine Lp.ext ?_
  have h3 : ∀ᵐ ω ∂μ, ∀ a, ((r a • (hF a).toLp (F a) : Lp E 2 μ) : Ω → E) ω = r a • F a ω := by
    rw [Filter.eventually_all]
    intro a
    filter_upwards [Lp.coeFn_smul (r a) ((hF a).toLp (F a)), (hF a).coeFn_toLp] with ω h1 h2
    rw [h1, Pi.smul_apply, h2]
  filter_upwards [h.coeFn_toLp,
    Lp.coeFn_fun_finsetSum Finset.univ fun a => r a • (hF a).toLp (F a), h3] with ω h1 h2 h3
  rw [h1, h2]
  exact Finset.sum_congr rfl fun a _ => (h3 a).symm

/-- `toLpMeas` of a linear combination of `m`-measurable functions is the linear combination of
the `toLpMeas`s. -/
theorem toLpMeas_sum_smul (m : MeasurableSpace Ω) (r : ι → ℝ) (F : ι → Ω → E)
    (hF : ∀ a, MemLp (F a) 2 μ) (hFm : ∀ a, StronglyMeasurable[m] (F a))
    (h : MemLp (fun ω => ∑ a, r a • F a ω) 2 μ)
    (hm : StronglyMeasurable[m] fun ω => ∑ a, r a • F a ω) :
    toLpMeas m h hm = ∑ a, r a • toLpMeas m (hF a) (hFm a) := by
  refine Subtype.ext ?_
  simp only [coe_toLpMeas, Submodule.coe_sum, Submodule.coe_smul]
  exact toLp_sum_smul r F hF h

/-- `toLpMeas` of an almost everywhere vanishing function is `0`. -/
theorem toLpMeas_eq_zero (m : MeasurableSpace Ω) {U : Ω → E} (hU : MemLp U 2 μ)
    (hUm : StronglyMeasurable[m] U) (h : U =ᵐ[μ] 0) : toLpMeas m hU hUm = 0 := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [hU.coeFn_toLp, Lp.coeFn_zero E 2 μ, h] with ω h1 h2 h3
  rw [Submodule.coe_zero, h2, coe_toLpMeas, h1, h3]

end Lin

namespace L2IncrementStep
open APosteriori

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m m' : MeasurableSpace Ω}
  {τ : ℝ} (S : L2IncrementStep μ H m m' τ)

/-- The representative of the increment of the zero integrand vanishes, almost everywhere. -/
theorem incrFun_zero : S.incrFun 0 =ᵐ[μ] 0 := by
  filter_upwards [S.coeFn_I_ae_eq_incrFun 0, Lp.coeFn_zero ℝ 2 μ] with ω h1 h2
  rw [← h1, map_zero, h2]

/-- The representative of the increment of a linear combination of integrands is the linear
combination of the representatives, almost everywhere. -/
theorem incrFun_sum_smul {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (U : ι → @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) :
    S.incrFun (∑ a, r a • U a) =ᵐ[μ] fun ω => ∑ a, r a * S.incrFun (U a) ω := by
  have hI : S.I (∑ a, r a • U a) = ∑ a, r a • S.I (U a) := by
    rw [map_sum]
    simp_rw [map_smul]
  have h2 : ∀ᵐ ω ∂μ, ∀ a,
      ((r a • S.I (U a) : Lp ℝ 2 μ) : Ω → ℝ) ω = r a * S.incrFun (U a) ω := by
    rw [Filter.eventually_all]
    intro a
    filter_upwards [Lp.coeFn_smul (r a) (S.I (U a)), S.coeFn_I_ae_eq_incrFun (U a)] with ω h h'
    rw [h, Pi.smul_apply, h', smul_eq_mul]
  filter_upwards [S.coeFn_I_ae_eq_incrFun (∑ a, r a • U a),
    Lp.coeFn_fun_finsetSum Finset.univ fun a => r a • S.I (U a), h2] with ω h1 h3 h4
  rw [← h1, hI, h3]
  exact Finset.sum_congr rfl fun a _ => h4 a

end L2IncrementStep

end APosteriori.OneStep

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-! ### The halves -/

variable (D : HGridDrivers μ N H) in
/-- The forward half of a grid tuple with `H`-valued integrands: a square-integrable adapted state
with the drift and the `H`-valued forward-integrand values along it. -/
structure HForwardData where
  /-- The forward component. -/
  X : Fin (N + 1) → Ω → ℝ
  /-- The drift values. -/
  b : Fin N → Ω → ℝ
  /-- The forward-integrand values. -/
  s : Fin N → Ω → H
  memLp_X : ∀ i, MemLp (X i) 2 μ
  adapted_X : ∀ i, StronglyMeasurable[D.ℱ i] (X i)
  memLp_b : ∀ i, MemLp (b i) 2 μ
  adapted_b : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (b i)
  memLp_s : ∀ i, MemLp (s i) 2 μ
  adapted_s : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (s i)

variable (D : HGridDrivers μ N H) in
/-- The backward half of a grid tuple with `H`-valued integrands: a square-integrable adapted
backward value, an `H`-valued integrand, a martingale whose increments are orthogonal to the
increments of the steps, and the driver and terminal values along it. -/
structure HBackwardData where
  /-- The backward component. -/
  Y : Fin (N + 1) → Ω → ℝ
  /-- The backward integrand. -/
  Z : Fin N → Ω → H
  /-- The orthogonal martingale. -/
  M : Fin (N + 1) → Ω → ℝ
  /-- The driver values. -/
  f : Fin N → Ω → ℝ
  /-- The terminal value. -/
  g : Ω → ℝ
  memLp_Y : ∀ i, MemLp (Y i) 2 μ
  adapted_Y : ∀ i, StronglyMeasurable[D.ℱ i] (Y i)
  memLp_Z : ∀ i, MemLp (Z i) 2 μ
  adapted_Z : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (Z i)
  memLp_M : ∀ i, MemLp (M i) 2 μ
  adapted_M : ∀ i, StronglyMeasurable[D.ℱ i] (M i)
  memLp_f : ∀ i, MemLp (f i) 2 μ
  adapted_f : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (f i)
  memLp_g : MemLp g 2 μ
  adapted_g : StronglyMeasurable[D.ℱ (Fin.last N)] g
  M_zero : M 0 =ᵐ[μ] 0
  /-- The martingale property `E[Mᵢ₊₁ − Mᵢ | ℱᵢ] = 0`. -/
  M_mart : ∀ i : Fin N, μ[fun ω => M i.succ ω - M i.castSucc ω | D.ℱ i.castSucc] =ᵐ[μ] 0
  /-- The orthogonality of the martingale increments to the increments of the step:
  `⟪Iᵢ U, Mᵢ₊₁ − Mᵢ⟫ = 0` for every square-integrable `ℱᵢ`-measurable integrand `U`. -/
  M_orth : ∀ (i : Fin N) (U : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ),
    inner ℝ ((D.step i).I U) ((memLp_M i.succ).toLp _ - (memLp_M i.castSucc).toLp _) = 0

variable {D : HGridDrivers μ N H}

/-- The forward integrand of a forward half as a square-integrable `ℱᵢ`-measurable integrand. -/
noncomputable def HForwardData.sv (F : HForwardData D) (i : Fin N) :
    lpMeas H ℝ (D.ℱ i.castSucc) 2 μ :=
  toLpMeas _ (F.memLp_s i) (F.adapted_s i)

/-- The backward integrand of a backward half as a square-integrable `ℱᵢ`-measurable
integrand. -/
noncomputable def HBackwardData.Zv (B : HBackwardData D) (i : Fin N) :
    lpMeas H ℝ (D.ℱ i.castSucc) 2 μ :=
  toLpMeas _ (B.memLp_Z i) (B.adapted_Z i)

/-- The grid tuple assembled from a forward and a backward half. -/
def HGridTuple.ofHalves (F : HForwardData D) (B : HBackwardData D) : HGridTuple D where
  X := F.X
  Y := B.Y
  Z := B.Z
  M := B.M
  b := F.b
  s := F.s
  f := B.f
  g := B.g
  memLp_X := F.memLp_X
  adapted_X := F.adapted_X
  memLp_Y := B.memLp_Y
  adapted_Y := B.adapted_Y
  memLp_Z := B.memLp_Z
  adapted_Z := B.adapted_Z
  memLp_M := B.memLp_M
  adapted_M := B.adapted_M
  memLp_b := F.memLp_b
  adapted_b := F.adapted_b
  memLp_s := F.memLp_s
  adapted_s := F.adapted_s
  memLp_f := B.memLp_f
  adapted_f := B.adapted_f
  memLp_g := B.memLp_g
  adapted_g := B.adapted_g
  M_zero := B.M_zero
  M_mart := B.M_mart
  M_orth := B.M_orth

/-- The forward half of a grid tuple. -/
def HGridTuple.fwd (Θ : HGridTuple D) : HForwardData D :=
  ⟨Θ.X, Θ.b, Θ.s, Θ.memLp_X, Θ.adapted_X, Θ.memLp_b, Θ.adapted_b, Θ.memLp_s, Θ.adapted_s⟩

/-- The backward half of a grid tuple. -/
def HGridTuple.bwd (Θ : HGridTuple D) : HBackwardData D :=
  ⟨Θ.Y, Θ.Z, Θ.M, Θ.f, Θ.g, Θ.memLp_Y, Θ.adapted_Y, Θ.memLp_Z, Θ.adapted_Z, Θ.memLp_M,
    Θ.adapted_M, Θ.memLp_f, Θ.adapted_f, Θ.memLp_g, Θ.adapted_g, Θ.M_zero, Θ.M_mart, Θ.M_orth⟩

/-! ### The Euler relations of the halves -/

/-- The forward Euler relation of a forward half, the increment entering through an
`ℱᵢ₊₁`-measurable representative of `Iᵢ sᵢ`. -/
def HForwardData.IsScheme (F : HForwardData D) : Prop :=
  ∀ i, F.X i.succ =ᵐ[μ]
    fun ω => F.X i.castSucc ω + D.τ * F.b i ω + (D.step i).incrFun (F.sv i) ω

/-- The backward Euler relation and the terminal condition of a backward half, the increment
entering through an `ℱᵢ₊₁`-measurable representative of `Iᵢ Zᵢ`. -/
structure HBackwardData.IsScheme (B : HBackwardData D) : Prop where
  backward : ∀ i, B.Y i.succ =ᵐ[μ] fun ω => B.Y i.castSucc ω - D.τ * B.f i ω
    + (D.step i).incrFun (B.Zv i) ω + (B.M i.succ ω - B.M i.castSucc ω)
  terminal : B.Y (Fin.last N) =ᵐ[μ] B.g

/-- A tuple assembled from halves solves the Euler scheme exactly when its halves satisfy their
Euler relations. -/
theorem HGridTuple.isScheme_ofHalves_iff (F : HForwardData D) (B : HBackwardData D) :
    (HGridTuple.ofHalves F B).IsScheme ↔ F.IsScheme ∧ B.IsScheme :=
  ⟨fun h => ⟨h.forward, ⟨h.backward, h.terminal⟩⟩,
    fun ⟨hF, hB⟩ => ⟨hF, hB.backward, hB.terminal⟩⟩

/-! ### The zero halves -/

/-- The zero forward half. -/
def HForwardData.zero : HForwardData D where
  X _ _ := 0
  b _ _ := 0
  s _ := 0
  memLp_X _ := MemLp.zero
  adapted_X _ := stronglyMeasurable_const
  memLp_b _ := MemLp.zero
  adapted_b _ := stronglyMeasurable_const
  memLp_s _ := MemLp.zero
  adapted_s _ := stronglyMeasurable_const

/-- The zero backward half. -/
def HBackwardData.zero : HBackwardData D where
  Y _ _ := 0
  Z _ := 0
  M _ _ := 0
  f _ _ := 0
  g _ := 0
  memLp_Y _ := MemLp.zero
  adapted_Y _ := stronglyMeasurable_const
  memLp_Z _ := MemLp.zero
  adapted_Z _ := stronglyMeasurable_const
  memLp_M _ := MemLp.zero
  adapted_M _ := stronglyMeasurable_const
  memLp_f _ := MemLp.zero
  adapted_f _ := stronglyMeasurable_const
  memLp_g := MemLp.zero
  adapted_g := stronglyMeasurable_const
  M_zero := Filter.EventuallyEq.rfl
  M_mart _ := by
    have h : (fun _ : Ω => (0 : ℝ) - 0) = (0 : Ω → ℝ) := by funext; simp
    rw [h, condExp_zero]
  M_orth _ _ := by simp

theorem HForwardData.zero_sv (i : Fin N) : (HForwardData.zero : HForwardData D).sv i = 0 :=
  toLpMeas_eq_zero _ _ _ Filter.EventuallyEq.rfl

theorem HBackwardData.zero_Zv (i : Fin N) : (HBackwardData.zero : HBackwardData D).Zv i = 0 :=
  toLpMeas_eq_zero _ _ _ Filter.EventuallyEq.rfl

theorem HForwardData.isScheme_zero : (HForwardData.zero : HForwardData D).IsScheme := fun i => by
  rw [HForwardData.zero_sv]
  filter_upwards [(D.step i).incrFun_zero] with ω h
  simp [HForwardData.zero, h]

theorem HBackwardData.isScheme_zero : (HBackwardData.zero : HBackwardData D).IsScheme where
  backward i := by
    rw [HBackwardData.zero_Zv]
    filter_upwards [(D.step i).incrFun_zero] with ω h
    simp [HBackwardData.zero, h]
  terminal := Filter.EventuallyEq.rfl

/-! ### Linear combinations of halves -/

section Lin

variable {ι : Type*} [Fintype ι]

/-- The linear combination `∑ₐ rₐ Fₐ` of forward halves. -/
noncomputable def HForwardData.lin (r : ι → ℝ) (F : ι → HForwardData D) : HForwardData D where
  X i ω := ∑ a, r a * (F a).X i ω
  b i ω := ∑ a, r a * (F a).b i ω
  s i ω := ∑ a, r a • (F a).s i ω
  memLp_X i := memLp_finsetSum Finset.univ fun a _ => ((F a).memLp_X i).const_mul (r a)
  adapted_X i :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ => ((F a).adapted_X i).const_mul (r a)
  memLp_b i := memLp_finsetSum Finset.univ fun a _ => ((F a).memLp_b i).const_mul (r a)
  adapted_b i :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ => ((F a).adapted_b i).const_mul (r a)
  memLp_s i := memLp_finsetSum Finset.univ fun a _ => ((F a).memLp_s i).const_smul (r a)
  adapted_s i :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ =>
      ((F a).adapted_s i).const_smul (r a)

/-- The forward integrand of a linear combination of forward halves is the linear combination of
their forward integrands. -/
theorem HForwardData.lin_sv (r : ι → ℝ) (F : ι → HForwardData D) (i : Fin N) :
    (HForwardData.lin r F).sv i = ∑ a, r a • (F a).sv i :=
  toLpMeas_sum_smul _ r (fun a => (F a).s i) (fun a => (F a).memLp_s i)
    (fun a => (F a).adapted_s i) _ _

theorem HBackwardData.memLp_M_lin (r : ι → ℝ) (B : ι → HBackwardData D) (i : Fin (N + 1)) :
    MemLp (fun ω => ∑ c, r c * (B c).M i ω) 2 μ :=
  memLp_finsetSum Finset.univ fun c _ => ((B c).memLp_M i).const_mul (r c)

/-- The linear combination `∑_c r_c B_c` of backward halves. -/
noncomputable def HBackwardData.lin [IsFiniteMeasure μ] (r : ι → ℝ) (B : ι → HBackwardData D) :
    HBackwardData D where
  Y i ω := ∑ c, r c * (B c).Y i ω
  Z i ω := ∑ c, r c • (B c).Z i ω
  M i ω := ∑ c, r c * (B c).M i ω
  f i ω := ∑ c, r c * (B c).f i ω
  g ω := ∑ c, r c * (B c).g ω
  memLp_Y i := memLp_finsetSum Finset.univ fun c _ => ((B c).memLp_Y i).const_mul (r c)
  adapted_Y i :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ => ((B c).adapted_Y i).const_mul (r c)
  memLp_Z i := memLp_finsetSum Finset.univ fun c _ => ((B c).memLp_Z i).const_smul (r c)
  adapted_Z i :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ =>
      ((B c).adapted_Z i).const_smul (r c)
  memLp_M := HBackwardData.memLp_M_lin r B
  adapted_M i :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ => ((B c).adapted_M i).const_mul (r c)
  memLp_f i := memLp_finsetSum Finset.univ fun c _ => ((B c).memLp_f i).const_mul (r c)
  adapted_f i :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ => ((B c).adapted_f i).const_mul (r c)
  memLp_g := memLp_finsetSum Finset.univ fun c _ => (B c).memLp_g.const_mul (r c)
  adapted_g :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ => (B c).adapted_g.const_mul (r c)
  M_zero := by
    have h : ∀ᵐ ω ∂μ, ∀ c, (B c).M 0 ω = 0 := Filter.eventually_all.mpr fun c => (B c).M_zero
    filter_upwards [h] with ω hω
    simp [hω]
  M_mart i := by
    have heq : (fun ω => (∑ c, r c * (B c).M i.succ ω) - ∑ c, r c * (B c).M i.castSucc ω)
        = ∑ c, r c • fun ω => (B c).M i.succ ω - (B c).M i.castSucc ω := by
      funext ω
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rw [heq]
    refine (condExp_finsetSum (fun c _ =>
      ((((B c).memLp_M i.succ).sub ((B c).memLp_M i.castSucc)).integrable one_le_two).smul
        (r c)) _).trans ?_
    have h2 : ∀ᵐ ω ∂μ, ∀ c,
        (μ[r c • fun ω => (B c).M i.succ ω - (B c).M i.castSucc ω | D.ℱ i.castSucc]) ω = 0 := by
      rw [Filter.eventually_all]
      intro c
      filter_upwards [condExp_smul (μ := μ) (r c)
        (fun ω => (B c).M i.succ ω - (B c).M i.castSucc ω) (D.ℱ i.castSucc), (B c).M_mart i]
        with ω h3 h4
      rw [h3, Pi.smul_apply, h4, Pi.zero_apply, smul_zero]
    filter_upwards [h2] with ω h
    rw [Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun c _ => h c
  M_orth i U := by
    have hsub : (HBackwardData.memLp_M_lin r B i.succ).toLp _
        - (HBackwardData.memLp_M_lin r B i.castSucc).toLp _
        = ∑ c, r c • (((B c).memLp_M i.succ).toLp _ - ((B c).memLp_M i.castSucc).toLp _) := by
      rw [toLp_lin r _ (fun c => (B c).memLp_M i.succ),
        toLp_lin r _ (fun c => (B c).memLp_M i.castSucc), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => (smul_sub _ _ _).symm
    rw [hsub, inner_sum]
    exact Finset.sum_eq_zero fun c _ => by
      rw [inner_smul_right, (B c).M_orth i U, mul_zero]

/-- The backward integrand of a linear combination of backward halves is the linear combination
of their backward integrands. -/
theorem HBackwardData.lin_Zv [IsFiniteMeasure μ] (r : ι → ℝ) (B : ι → HBackwardData D)
    (i : Fin N) : (HBackwardData.lin r B).Zv i = ∑ c, r c • (B c).Zv i :=
  toLpMeas_sum_smul _ r (fun c => (B c).Z i) (fun c => (B c).memLp_Z i)
    (fun c => (B c).adapted_Z i) _ _

/-- A linear combination of forward halves satisfying the forward relation satisfies it. -/
theorem HForwardData.IsScheme.lin {r : ι → ℝ} {F : ι → HForwardData D}
    (h : ∀ a, (F a).IsScheme) : (HForwardData.lin r F).IsScheme := by
  intro i
  have hall : ∀ᵐ ω ∂μ, ∀ a, (F a).X i.succ ω = (F a).X i.castSucc ω + D.τ * (F a).b i ω
      + (D.step i).incrFun ((F a).sv i) ω :=
    Filter.eventually_all.mpr fun a => h a i
  rw [HForwardData.lin_sv]
  filter_upwards [hall, (D.step i).incrFun_sum_smul r fun a => (F a).sv i] with ω hω hI
  simp only [HForwardData.lin, hω, hI]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

end Lin

end APosteriori.CoupledFBSDEJ
