/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Discgap

/-!
# The auxiliary tuple on the sampled coefficients (5.4) and (B.3)

Let `Θ = (X, Y, Z, U)` be a solution of (1.1) in `𝒮` over the enlarged filtration, `Θ̌` its grid
sampling on `N` steps of size `τ = T / N`, a bare candidate over the grid drivers
`levyL2GridDriversEnl`, and `b̌ⱼ, (σ̌ⱼ, ȟⱼ), f̌ⱼ` the coefficients read at `tⱼ` along `Θ̌` at its
own laws, square integrable. The auxiliary tuple `Θ̄ = (X̄, Ȳ, Z̄, Ū, M̄)` of (5.4) keeps the
integrands of `Θ̌` and has the zero orthogonal martingale, starts at the initial values of `Θ̌`,
and runs the scheme forward with these sampled coefficients:

`Z̄ = Ž`, `Ū = Ǔ`, `M̄ = 0`, `X̄₀ = X̌₀`, `Ȳ₀ = Y̌₀`,
`ΔX̄ⱼ = b̌ⱼ τ + Iⱼ (σ̌ⱼ, ȟⱼ)`,   `ΔȲⱼ = −f̌ⱼ τ + Iⱼ (Žⱼ, Ǔⱼ)`,

with `Iⱼ` the increment of the grid drivers, `Iⱼ (z, u) = z · ΔWⱼ + ∫_E u ΔÑⱼ` on
`ℱ_{tⱼ}`-measurable integrands. It is an element of `𝒮_π`. Telescoping, the gaps between the
sampled states and the auxiliary states are the cumulative residual paths of `Θ̌` of
Definition 3.7,

`X̌_{i+1} − X̄_{i+1} = Cˣᵢ(Θ̌)`,   `Y̌_{i+1} − Ȳ_{i+1} = Cʸᵢ(Θ̌)`,   `X̌₀ − X̄₀ = Y̌₀ − Ȳ₀ = 0`,

so by the bound of the estimator of the grid sampling through the freezing sum
(`Epi_sampledCand_le`),

`maxₖ E|X̌ₖ − X̄ₖ|² + maxₖ E|Y̌ₖ − Ȳₖ|² ≤ K (ω(τ)² + Reg(τ))`,
`K = max((4T + 8)·20 L² max(T, 1) + 8, (4T + 8)·24 M)`,

(B.3) of Lemma B.1, with `M` the moment constant of the solution. Each residual path is
bounded at its own node, by the Itô and compensated-Poisson isometries on the cell integrals and
Cauchy–Schwarz on the drift, through the freezing sum; the defects are read along `Θ̌`, not along
`Θ̄`, so no Grönwall step enters. Since `Z̄ = Ž` and `M̄ = 0 = M̌`, the left-hand side is the
squared distance `Dπ(Θ̌, Θ̄)` in `𝒮_π`.

The sampled coefficients are square integrable as soon as the time modulus (5.3) is finite at
`τ`: at the node `tᵢ` pick a time `s ∈ (tᵢ, tᵢ₊₁)` at which the interior bound of Assumption 2.3
holds; along `Θ̌ᵢ` and the zero tuple it bounds the coefficients at `s` by a constant plus `L`
times the norm of `Θ̌ᵢ`, and `ω(τ) < ∞` moves the bound from `s` to `tᵢ` at the cost of `4 ω(τ)`
times the growth weights `1 + |θ|_H + W₂(μ, δ₀)` of `(Θ̌ᵢ, Law Θ̌ᵢ)` and of the origin.

## Main definitions

* `auxFwdStep`, `auxBwdStep` — the forward and backward steps on the sampled coefficients.
* `auxSampled` — the auxiliary tuple `Θ̄` as a bare candidate.

## Main statements

* `cum_apply` — a cumulative sum of functions at a point.
* `HVecTuple.evalMemLp_of_timeModulus_lt_top` — under Assumption 2.3 along the diagonal and
  `ω(T / N) < ∞`, the coefficients along the node states of a vector tuple are square integrable.
* `HGridDrivers.stronglyMeasurable_incr`, `HGridDrivers.memLp_incr` — the increment of an
  integrand as a function is `ℱᵢ₊₁`-strongly measurable and square integrable.
* `auxSampled_X_zero`, `auxSampled_Y_zero` — `X̄₀ = X̌₀` and `Ȳ₀ = Y̌₀`.
* `sampledCand_X_sub_auxSampled`, `sampledCand_Y_sub_auxSampled` — the gaps are the residual
  paths.
* `discgap_le_Epi` — the gaps are bounded by the estimator of `Θ̌`.
* `discgap_auxSampled` — (B.3).
* `Dpi_sampledCand_auxSampled_le` — (B.3) as a distance in `𝒮_π`.
-/

open MeasureTheory ProbabilityTheory Filter MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
            APosteriori.CoupledFBSDEJ LevyStochCalc LevyStochCalc.Driver
open scoped ENNReal NNReal

/-- The cumulative sum of a family of functions, at a point. -/
theorem _root_.APosteriori.CoupledFBSDEJ.cum_apply {Ω : Type*} {N : ℕ} {F : Fin N → Ω → ℝ}
    (k : Fin (N + 1)) (ω : Ω) : cum F k ω = cum (fun j => F j ω) k := by
  simp only [cum, Finset.sum_apply]

/-! ### The increment of an integrand as a function -/

section Incr

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-- The increment of an integrand at the node `i`, as a function, is `ℱᵢ₊₁`-strongly
measurable. -/
theorem _root_.APosteriori.CoupledFBSDEJ.HGridDrivers.stronglyMeasurable_incr
    (D : HGridDrivers μ N H) (i : Fin N) (U : Ω → H) :
    StronglyMeasurable[D.ℱ i.succ] (D.incr i U) := by
  unfold HGridDrivers.incr
  split_ifs
  · exact (D.step i).stronglyMeasurable_incrFun _
  · exact stronglyMeasurable_const

/-- The increment of an integrand at the node `i`, as a function, is square integrable. -/
theorem _root_.APosteriori.CoupledFBSDEJ.HGridDrivers.memLp_incr (D : HGridDrivers μ N H)
    (i : Fin N)
    (U : Ω → H) : MemLp (D.incr i U) 2 μ := by
  unfold HGridDrivers.incr
  split_ifs
  · exact (D.step i).memLp_incrFun _
  · exact MemLp.zero

end Incr

/-! ### The coefficients along the node states under a finite time modulus -/

section TimeModulus

open APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {ℱ : Filtration ℝ mΩ} {T L : ℝ} {C : Coeffs ν n m d}

/-- **A finite time modulus makes the coefficients along the node states square integrable**: for
`T > 0`, Assumption 2.3 along the diagonal for almost every time with constant `L` and
`ω(T / N) < ∞`, the drift, the forward integrand and the driver read along the node states of a
vector tuple at their laws are square integrable. -/
theorem _root_.APosteriori.CoupledFBSDEJ.HVecTuple.evalMemLp_of_timeModulus_lt_top
    (Θ : HVecTuple D n m) (hT : 0 < T) (hJ : JointBorel T C) (hD : D.LeFiltration ℱ T)
    (hL : DiagonalLipschitzH ℱ μ T L C) (hω : timeModulus T C (T / N) < ⊤) :
    Θ.EvalMemLp C T := by
  refine Θ.evalMemLp_of_ae_le hT.le hJ fun i => ?_
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have ht0 : 0 ≤ gridPt T N i := gridPt_nonneg hT.le N i
  have hsucc : gridPt T N (i + 1) = gridPt T N i + T / N := gridPt_succ T N i
  have htu : gridPt T N i < gridPt T N (i + 1) := by
    rw [hsucc]
    linarith [div_pos hT hN]
  have huT : gridPt T N (i + 1) ≤ T := gridPt_le hT.le i.isLt
  obtain ⟨s, ⟨hts, hsu⟩, hLs⟩ := exists_mem_Ioo_of_ae_restrict hL ht0 htu huT
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ, 0 ≤ ε ∧ timeModulus T C (T / N) ≤ ENNReal.ofReal ε :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hω.ne).ge⟩
  have htI : gridPt T N i ∈ Set.Icc (0 : ℝ) T := ⟨ht0, htu.le.trans huT⟩
  have hsI : s ∈ Set.Icc (0 : ℝ) T := ⟨ht0.trans hts.le, hsu.le.trans huT⟩
  have hts' : |gridPt T N i - s| ≤ T / N := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hts)]
    linarith
  set t := gridPt T N i
  set μ₀ := lawP2 μ (fun _ : Ω => (0 : TupleH ν n m d))
  set μi := lawP2 μ (Θ.nodeState i)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ‖C.b t 0 μ₀‖ + ‖C.σ t 0 μ₀‖ + ‖C.h t 0 μ₀‖ + ‖C.f t 0 μ₀‖
      + L * w2H μi μ₀ + 4 * ε * growthWeight 0 μ₀ := ⟨_, rfl⟩
  have hF := ((memLp_const K).add ((HVecTuple.memLp_tupleNorm_nodeState (Θ := Θ) i).const_mul
    L)).add ((memLp_growthWeight (Θ.memLp_nodeState i) μi).const_mul (4 * ε))
  refine ⟨_, hF, ?_⟩
  filter_upwards [hLs (Θ.nodeState i) (fun _ => 0)
    (((Θ.stronglyMeasurable_nodeState i).mono (hD.le_node i)).mono (ℱ.mono hts.le))
    stronglyMeasurable_const (Θ.memLp_nodeState i) (memLp_const 0)] with ω hω
  change _ ≤ K + L * tupleNorm (Θ.nodeState i ω) + 4 * ε * growthWeight (Θ.nodeState i ω) μi
  simp only [sub_zero] at hω
  have hmove := sum_norm_diagDiff_le_of_timeModulus_le (C := C) hε0 hε htI hsI hts'
    (Θ.nodeState i ω) 0 μi μ₀
  have hb := norm_le_insert' (C.b t (Θ.nodeState i ω) μi) (C.b t 0 μ₀)
  have hσ := norm_le_insert' (C.σ t (Θ.nodeState i ω) μi) (C.σ t 0 μ₀)
  have hh := norm_le_insert' (C.h t (Θ.nodeState i ω) μi) (C.h t 0 μ₀)
  have hf := norm_le_insert' (C.f t (Θ.nodeState i ω) μi) (C.f t 0 μ₀)
  linarith

end TimeModulus

namespace APosteriori
open MVFBSDEJ APosteriori

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} {D : LevyDriver.{u, v, w} P d ν}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T L : ℝ} {N : ℕ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}
  (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hτ : 0 < T / N) (hJ : JointBorel T C)
  (hI : (sampledCand h hτ).toTuple.EvalMemLp C T)

/-! ### The steps on the sampled coefficients -/

/-- The forward step `b̌_{a,j} τ + Iⱼ (σ̌, ȟ)_{a,j}` on the forward coordinate `a`: the drift and
the forward integrand read at `tⱼ` along the grid sampling at its own laws. -/
noncomputable def auxFwdStep (a : Fin n) (j : Fin N) : Ω → ℝ := fun ω =>
  (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).τ * (sampledCand h hτ).toTuple.evalB C T j a ω
    + (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j
      ((sampledCand h hτ).toTuple.evalS C T j a) ω

/-- The backward step `f̌_{c,j} τ − Iⱼ (Ž_{c·,j}, Ǔ_{c,j})` on the backward coordinate `c`, entering
the auxiliary backward state with a minus sign. -/
noncomputable def auxBwdStep (c : Fin m) (j : Fin N) : Ω → ℝ := fun ω =>
  (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).τ * (sampledCand h hτ).toTuple.evalF C T j c ω
    - (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j ((sampledCand h hτ).Z c j) ω

include hI in
/-- The forward step is square integrable. -/
theorem memLp_auxFwdStep (a : Fin n) (j : Fin N) : MemLp (auxFwdStep h hτ a j) 2 P :=
  ((hI.b j a).const_mul _).add ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).memLp_incr j _)

include hI in
/-- The backward step is square integrable. -/
theorem memLp_auxBwdStep (c : Fin m) (j : Fin N) : MemLp (auxBwdStep h hτ c j) 2 P :=
  ((hI.f j c).const_mul _).sub ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).memLp_incr j _)

include hJ in
/-- The forward step at the node `j` is `ℱⱼ₊₁`-strongly measurable. -/
theorem stronglyMeasurable_auxFwdStep (a : Fin n) (j : Fin N) :
    StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ j.succ]
      (auxFwdStep h hτ a j) :=
  (stronglyMeasurable_const.mul ((HVecTuple.adapted_evalB (Θ := (sampledCand h hτ).toTuple)
    (pos_of_div_pos hτ).le hJ j a).mono
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).mono (Fin.castSucc_le_succ j)))).add
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).stronglyMeasurable_incr j _)

include hJ in
/-- The backward step at the node `j` is `ℱⱼ₊₁`-strongly measurable. -/
theorem stronglyMeasurable_auxBwdStep (c : Fin m) (j : Fin N) :
    StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ j.succ]
      (auxBwdStep h hτ c j) :=
  (stronglyMeasurable_const.mul ((HVecTuple.adapted_evalF (Θ := (sampledCand h hτ).toTuple)
    (pos_of_div_pos hτ).le hJ j c).mono
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).mono (Fin.castSucc_le_succ j)))).sub
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).stronglyMeasurable_incr j _)

/-! ### The auxiliary tuple -/

/-- **The auxiliary tuple `Θ̄` of (5.4)** as a bare candidate over the grid drivers
`levyL2GridDriversEnl`: `X̄ₖ = X̌₀ + ∑_{j<k} (b̌ⱼ τ + Iⱼ (σ̌ⱼ, ȟⱼ))`,
`Ȳₖ = Y̌₀ − ∑_{j<k} (f̌ⱼ τ − Iⱼ (Žⱼ, Ǔⱼ))`, the integrands `(Ž, Ǔ)` of the grid sampling and the
zero orthogonal martingale. -/
noncomputable def auxSampled : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m where
  X a k := (sampledCand h hτ).X a 0 + cum (auxFwdStep h hτ a) k
  Y c k := (sampledCand h hτ).Y c 0 - cum (auxBwdStep h hτ c) k
  Z := (sampledCand h hτ).Z
  M _ _ _ := 0
  memLp_X a k := ((sampledCand h hτ).memLp_X a 0).add
    (memLp_cum (fun j => memLp_auxFwdStep h hτ hI a j) k)
  adapted_X a k := (((sampledCand h hτ).adapted_X a 0).mono
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).mono (Fin.zero_le k))).add
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).stronglyMeasurable_cum
      (fun j => stronglyMeasurable_auxFwdStep h hτ hJ a j) k)
  memLp_Y c k := ((sampledCand h hτ).memLp_Y c 0).sub
    (memLp_cum (fun j => memLp_auxBwdStep h hτ hI c j) k)
  adapted_Y c k := (((sampledCand h hτ).adapted_Y c 0).mono
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).mono (Fin.zero_le k))).sub
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).stronglyMeasurable_cum
      (fun j => stronglyMeasurable_auxBwdStep h hτ hJ c j) k)
  memLp_Z := (sampledCand h hτ).memLp_Z
  adapted_Z := (sampledCand h hτ).adapted_Z
  memLp_M _ _ := MemLp.zero
  adapted_M _ _ := stronglyMeasurable_const
  M_zero _ := Filter.EventuallyEq.rfl
  M_mart _ _ := by
    have h0 : (fun _ : Ω => (0 : ℝ) - 0) = 0 := by
      funext
      simp
    rw [h0, condExp_zero]
  M_orth _ _ _ := by simp

/-! ### The recursion (5.4) -/

/-- The auxiliary tuple starts at the forward state of the grid sampling: `X̄₀ = X̌₀`. -/
theorem auxSampled_X_zero (a : Fin n) :
    (auxSampled h hτ hJ hI).X a 0 = (sampledCand h hτ).X a 0 := by
  change (sampledCand h hτ).X a 0 + cum (auxFwdStep h hτ a) 0 = _
  rw [cum_zero, add_zero]

/-- The auxiliary tuple starts at the backward state of the grid sampling: `Ȳ₀ = Y̌₀`. -/
theorem auxSampled_Y_zero (c : Fin m) :
    (auxSampled h hτ hJ hI).Y c 0 = (sampledCand h hτ).Y c 0 := by
  change (sampledCand h hτ).Y c 0 - cum (auxBwdStep h hτ c) 0 = _
  rw [cum_zero, sub_zero]

/-- The auxiliary tuple keeps the integrands of the grid sampling: `(Z̄, Ū) = (Ž, Ǔ)`. -/
@[simp] theorem auxSampled_Z : (auxSampled h hτ hJ hI).Z = (sampledCand h hτ).Z := rfl

/-- The orthogonal martingale of the auxiliary tuple is that of the grid sampling, zero. -/
@[simp] theorem auxSampled_M : (auxSampled h hτ hJ hI).M = (sampledCand h hτ).M := rfl

/-! ### The gaps are the residual paths -/

/-- **The forward gap is the cumulative forward residual path**:
`X̌_{i+1} − X̄_{i+1} = Cˣᵢ(Θ̌)`. -/
theorem sampledCand_X_sub_auxSampled (i : Fin N) (a : Fin n) (ω : Ω) :
    (sampledCand h hτ).X a i.succ ω - (auxSampled h hτ hJ hI).X a i.succ ω
      = (sampledCand h hτ).resX C T i a ω := by
  change _ - ((sampledCand h hτ).X a 0 ω + cum (auxFwdStep h hτ a) i.succ ω) = _
  rw [cum_apply, HVecCand.resX]
  simp only [auxFwdStep]
  ring

/-- **The backward gap is the cumulative backward residual path**:
`Y̌_{i+1} − Ȳ_{i+1} = Cʸᵢ(Θ̌)`, the orthogonal martingale of `Θ̌` being zero. -/
theorem sampledCand_Y_sub_auxSampled (i : Fin N) (c : Fin m) (ω : Ω) :
    (sampledCand h hτ).Y c i.succ ω - (auxSampled h hτ hJ hI).Y c i.succ ω
      = (sampledCand h hτ).resY C T i c ω := by
  change _ - ((sampledCand h hτ).Y c 0 ω - cum (auxBwdStep h hτ c) i.succ ω) = _
  rw [cum_apply, HVecCand.resY]
  simp only [auxBwdStep]
  change _ = _ - 0
  ring

/-! ### (B.3) -/

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- For a family `g` of reals indexed by the nodes with `g 0 = 0` and `g (i + 1) = r i`,
`maxₖ g k ≤ maxᵢ r i`, for `N ≥ 1`. -/
theorem sup'_node_le [NeZero N] {g : Fin (N + 1) → ℝ} {r : Fin N → ℝ} (h0 : g 0 = 0)
    (hs : ∀ i, g i.succ = r i) (hr : ∀ i, 0 ≤ r i) :
    Finset.univ.sup' Finset.univ_nonempty g ≤ Finset.univ.sup' Finset.univ_nonempty r := by
  refine Finset.sup'_le _ _ fun k _ => ?_
  induction k using Fin.cases with
  | zero =>
    rw [h0]
    exact (hr ⟨0, NeZero.pos N⟩).trans (Finset.le_sup' r (Finset.mem_univ _))
  | succ i =>
    rw [hs]
    exact Finset.le_sup' r (Finset.mem_univ i)

/-- **The gaps are bounded by the estimator of the grid sampling**:
`maxₖ E|X̌ₖ − X̄ₖ|² + maxₖ E|Y̌ₖ − Ȳₖ|² ≤ Eπ(Θ̌)`, for the initial datum `ξ₀` of the solution. -/
theorem discgap_le_Epi [NeZero N] :
    Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ a, ∫ ω,
        ((sampledCand h hτ).X a k ω - (auxSampled h hτ hJ hI).X a k ω) ^ 2 ∂P)
      + Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ c, ∫ ω,
        ((sampledCand h hτ).Y c k ω - (auxSampled h hτ hJ hI).Y c k ω) ^ 2 ∂P)
      ≤ (sampledCand h hτ).Epi C T ξ₀ := by
  have hsq : ∀ f : Ω → ℝ, 0 ≤ ∫ ω, f ω ^ 2 ∂P := fun f => integral_nonneg fun ω => sq_nonneg _
  have hX := sup'_node_le (N := N)
    (g := fun k => ∑ a, ∫ ω,
      ((sampledCand h hτ).X a k ω - (auxSampled h hτ hJ hI).X a k ω) ^ 2 ∂P)
    (r := fun i => ∑ a, ∫ ω, (sampledCand h hτ).resX C T i a ω ^ 2 ∂P)
    (Finset.sum_eq_zero fun a _ => by simp [auxSampled_X_zero])
    (fun i => Finset.sum_congr rfl fun a _ => integral_congr_ae (Eventually.of_forall
      fun ω => by simp only [sampledCand_X_sub_auxSampled]))
    (fun i => Finset.sum_nonneg fun a _ => hsq _)
  have hY := sup'_node_le (N := N)
    (g := fun k => ∑ c, ∫ ω,
      ((sampledCand h hτ).Y c k ω - (auxSampled h hτ hJ hI).Y c k ω) ^ 2 ∂P)
    (r := fun i => ∑ c, ∫ ω, (sampledCand h hτ).resY C T i c ω ^ 2 ∂P)
    (Finset.sum_eq_zero fun c _ => by simp [auxSampled_Y_zero])
    (fun i => Finset.sum_congr rfl fun c _ => integral_congr_ae (Eventually.of_forall
      fun ω => by simp only [sampledCand_Y_sub_auxSampled]))
    (fun i => Finset.sum_nonneg fun c _ => hsq _)
  have h0 : 0 ≤ ∑ a, ∫ ω, ((sampledCand h hτ).X a 0 ω - ξ₀ a ω) ^ 2 ∂P :=
    Finset.sum_nonneg fun a _ => hsq _
  have hT : 0 ≤ ∑ c, ∫ ω, ((sampledCand h hτ).Y c (Fin.last N) ω
      - (sampledCand h hτ).toTuple.evalG C c ω) ^ 2 ∂P :=
    Finset.sum_nonneg fun c _ => hsq _
  rw [HVecCand.Epi]
  linarith

include hJ hI in
/-- **(B.3) of Lemma B.1.** Let `Θ = (X, Y, Z, U)` be a solution of (1.1) in `𝒮` over the
enlarged filtration, `T > 0`, `N ≥ 1` steps of size `τ = T / N`, and let the coefficients satisfy
the joint Borel measurability of §2.2 and Assumption 2.3 along the diagonal with constant `L`, and
let the coefficients along `Θ̌` be square integrable. Then the grid sampling `Θ̌` and the
auxiliary tuple `Θ̄` of
(5.4) satisfy `maxₖ E|X̌ₖ − X̄ₖ|² + maxₖ E|Y̌ₖ − Ȳₖ|² ≤ K (ω(τ)² + Reg(τ))`,
`K = discGapConst L T M`, with `M` the moment constant of the solution, in `[0, ∞]`. -/
theorem discgap_auxSampled [NeZero N]
    (hLa : DiagonalLipschitzH (enlJoint 𝒢₀ D h𝒢₀) P T L C) :
    ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ a, ∫ ω,
        ((sampledCand h hτ).X a k ω - (auxSampled h hτ hJ hI).X a k ω) ^ 2 ∂P)
      + Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ c, ∫ ω,
        ((sampledCand h hτ).Y c k ω - (auxSampled h hτ hJ hI).Y c k ω) ^ 2 ∂P))
      ≤ discGapConst L T (freezeMoment P ν T X Y Z U)
        * (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U) :=
  (ENNReal.ofReal_le_ofReal (discgap_le_Epi h hτ hJ hI (ξ₀ := ξ₀))).trans
    (Epi_sampledCand_le h hτ hJ hI hLa)

/-- The squared distance in `𝒮_π` between the grid sampling and the auxiliary tuple is the gap of
(B.3): the integrands and the orthogonal martingales agree. -/
theorem Dpi_sampledCand_auxSampled :
    (sampledCand h hτ).Dpi (auxSampled h hτ hJ hI)
      = Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ a, ∫ ω,
          ((sampledCand h hτ).X a k ω - (auxSampled h hτ hJ hI).X a k ω) ^ 2 ∂P)
        + Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ c, ∫ ω,
          ((sampledCand h hτ).Y c k ω - (auxSampled h hτ hJ hI).Y c k ω) ^ 2 ∂P) := by
  rw [HVecCand.Dpi, auxSampled_Z, auxSampled_M]
  simp

include hJ hI in
/-- **(B.3) in `𝒮_π`**: under the hypotheses of `discgap_auxSampled`,
`Dπ(Θ̌, Θ̄) ≤ K (ω(τ)² + Reg(τ))`, `K = discGapConst L T M`. -/
theorem Dpi_sampledCand_auxSampled_le [NeZero N]
    (hLa : DiagonalLipschitzH (enlJoint 𝒢₀ D h𝒢₀) P T L C) :
    ENNReal.ofReal ((sampledCand h hτ).Dpi (auxSampled h hτ hJ hI))
      ≤ discGapConst L T (freezeMoment P ν T X Y Z U)
        * (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U) := by
  rw [Dpi_sampledCand_auxSampled]
  exact discgap_auxSampled h hτ hJ hI hLa

end APosteriori
