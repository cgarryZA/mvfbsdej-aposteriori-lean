/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.Growth
import APosteriori.OneStep.LevyCoeffs
import APosteriori.OneStep.MollifiedField
import APosteriori.OneStep.PotentialIncrement

/-!
# The gradient defect on the cells of a Lévy driver

The constants of the regime and of the field invariant depend only on the marks, the dimensions, the
coupling matrix and the constants of the coefficients; they are chosen before the probability space,
the driver, the grid and the coefficients. For every grid of mesh `τ ≤ τ₀` the mollified backward
recursion `v_N = g`, `v_i = y_i + τ f_i(·, y_i, k_i)`, with `(y_i(x), k_i(x))` the solution of the
one-step problem for the mollification `ṽ_{i+1}` of `v_{i+1}`, gives one step
(`StepConst.IsStep`) on every cell. Under the growth bound `|b|² + ‖(σ, h)‖² ≤ C_g (1 + |x|²)`
along the solutions, the columns `σ_j` of the diffusion coefficient at `x` satisfy, wherever
`v_i` is differentiable,

`∑_j E|∇ṽ_{i+1}(U) σ_j − ∇v_i(x) σ_j|²
  ≤ C_G C_g (E 𝔣[ṽ_{i+1}](U) − 𝔣[v_i](x) + C_P τ (1 + |x|²))`.

## Main definitions

* `IsRegime` — the monotonicity constants of the one-step problem of a class of coefficients.
* `sigmaCol` — the columns of the diffusion part of a noise coefficient.

## Main statements

* `exists_levy_constants` — the constants, independent of the driver.
* `StepConst.exists_growth` — linear growth along the solutions, uniform in the cell and the grid.
* `StepConst.exists_mollified_fields` — the fields of the mollified recursion.
* `StepConst.IsStep.sum_sigmaCol_defect_le` — the gradient defect along the columns.
-/

universe u v w

open MeasureTheory ProbabilityTheory WithLp MVFBSDEJ.Law MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.System APosteriori.CoupledFBSDEJ APosteriori.FrozenLaw
  LevyStochCalc.Driver

namespace APosteriori.OneStep

/-! ### Constants -/

section Constants

variable {E : Type*} [MeasurableSpace E] {n m : ℕ}

/-- `β, γ, a ≥ 0` are constants of the one-step problem for every coefficients with the pointwise
conditions with constants `L, α, β₁, β₂`: the interior monotonicity with `(β, γ)` and the terminal
one with `a`. -/
structure IsRegime (ν : Measure E) (d : ℕ) (G : Matrix (Fin m) (Fin n) ℝ)
    (L α β₁ β₂ β γ a : ℝ) : Prop where
  β_nonneg : 0 ≤ β
  γ_nonneg : 0 ≤ γ
  mono : ∀ C : Coeffs ν n m d, PointwiseHyps G L α β₁ β₂ C → ∀ t μ,
    (ptCoeffs C t μ).Mono (GX G) (couplingWithLp ν d G) β γ
  terminal : ∀ C : Coeffs ν n m d, PointwiseHyps G L α β₁ β₂ C → ∀ ρ,
    FieldMono (GX G) a fun x => C.g x ρ

/-- **The constants of the recursion**, for a full-rank `G` and admissible constants. No probability
space, driver, grid or coefficients enter. -/
theorem exists_levy_constants (ν : Measure E) (d : ℕ) {G : Matrix (Fin m) (Fin n) ℝ}
    {T L α β₁ β₂ : ℝ} (hc : Constants n m α β₁ β₂) (hG : G.rank = min m n) (hT : 0 ≤ T) :
    ∃ β γ a : ℝ, IsRegime ν d G L α β₁ β₂ β γ a ∧
      Nonempty (StepConst (4 * L ^ 2) L T β γ a) := by
  obtain ⟨β, γ, a, hβ, hγ, ha, hreg, H⟩ := exists_regime ν d hc hG L
  exact ⟨β, γ, a, ⟨hβ, hγ, fun C hC => (H C hC).1, fun C hC => (H C hC).2⟩,
    nonempty_stepConst (by positivity) hT ha hreg⟩

end Constants

/-! ### Growth along one step -/

namespace StepConst

section Abstract

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {X Y A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {P : Measure Ω} [IsProbabilityMeasure P] {G : X →L[ℝ] Y} {Λ L T₀ β γ a : ℝ}

/-- **Linear growth along the solutions**, with a constant uniform in the cell length and the
noise: for coefficients with `|b(0)|² + ‖s(0)‖² + |f(0)|² ≤ K₀` and fields with `|v(0)| ≤ C₀`,
`|y|² + ‖k‖² + |b|² + ‖s‖² + |f|² ≤ C_g (1 + |x|²)`. -/
theorem exists_growth [CompleteSpace B] (S : StepConst Λ L T₀ β γ a) (hΛ : 0 ≤ Λ) (hβ : 0 ≤ β)
    (G : X →L[ℝ] Y) (C₀ K₀ : ℝ) :
    ∃ Cg, 0 ≤ Cg ∧ ∀ (τ : ℝ) (N : CellNoise P G A B τ) (c : PtCoeffs X Y A B) (v y : X → Y)
      (k : X → B), S.IsStep N c v y k →
      ‖c.b 0 0 0‖ ^ 2 + ‖c.s 0 0 0‖ ^ 2 + ‖c.f 0 0 0‖ ^ 2 ≤ K₀ → ‖v 0‖ ≤ C₀ → ∀ x,
      ‖y x‖ ^ 2 + ‖k x‖ ^ 2 + (‖c.b x (y x) (k x)‖ ^ 2 + ‖c.s x (y x) (k x)‖ ^ 2
          + ‖c.f x (y x) (k x)‖ ^ 2) ≤ Cg * (1 + ‖x‖ ^ 2) := by
  have hreg : 0 < β ∨ 0 < S.κ := S.regime.imp (fun h => h.2.1) fun h => h.1
  obtain ⟨C, hC, H⟩ := exists_growth_le (P := P) (A := A) (B := B) (γ := γ) hΛ hβ S.κ_nonneg hreg G
    (Real.toNNReal (S.Cv G)) C₀ K₀
  exact ⟨C, hC, fun τ N c v y k h h0 hv0 x => H τ N c v (h.le_τ₀.trans S.τ₀_le_one) h.lipSq h.mono
    h0 h.good.lipschitzWith h.good.2 hv0 x (y x) (k x) (h.sol x)⟩

end Abstract

/-! ### The columns of the diffusion coefficient -/

section Columns

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-- The `j`-th column of the diffusion part of a noise coefficient. -/
noncomputable def sigmaCol
    (s : WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
    (j : Fin d) : EuclideanSpace ℝ (Fin n) := toLp 2 fun i => s.fst (i, j)

theorem sum_norm_sigmaCol_sq_le
    (s : WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν)) :
    ∑ j, ‖sigmaCol s j‖ ^ 2 ≤ ‖s‖ ^ 2 := by
  have e1 : ∑ j, ‖sigmaCol s j‖ ^ 2 = ‖s.fst‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, sigmaCol]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [e1, WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {τ Λ L T₀ β γ a : ℝ}
  {S : StepConst Λ L T₀ β γ a}
  {N : CellNoise P G
    (WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν)) B τ}
  {c : PtCoeffs (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
    (WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν)) B}
  {v y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k : EuclideanSpace ℝ (Fin n) → B}

/-- **The gradient defect along the columns of the diffusion coefficient**, for one step of the
mollified recursion at a point `x` of differentiability of the next field `w`:
`∑_j E|∇ṽ(U) σ_j − ∇w(x) σ_j|² ≤ C_G C_g (E 𝔣[ṽ](U) − 𝔣[w](x) + C_P τ (1 + |x|²))`. -/
theorem IsStep.sum_sigmaCol_defect_le {v₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))} (hv₁ : S.IsGood G v₁)
    (h : S.IsStep N c (mollify ρ v₁) y k) {x : EuclideanSpace ℝ (Fin n)}
    (hx : DifferentiableAt ℝ (nextField c τ y k) x) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ‖c.b x (y x) (k x)‖ ^ 2 + ‖c.s x (y x) (k x)‖ ^ 2 ≤ Cg * (1 + ‖x‖ ^ 2)) :
    ∑ j, ∫ ω, ‖fderiv ℝ (mollify ρ v₁) (state N c y k x ω) (sigmaCol (c.s x (y x) (k x)) j)
        - fderiv ℝ (nextField c τ y k) x (sigmaCol (c.s x (y x) (k x)) j)‖ ^ 2 ∂P
      ≤ S.CG G * Cg * (∫ ω, S.potential G (mollify ρ v₁) (state N c y k x ω) ∂P
          - S.potential G (nextField c τ y k) x + S.CP G Cg * τ * (1 + ‖x‖ ^ 2)) := by
  refine h.sum_gradient_defect_le (ae_of_all _ fun ω => hv₁.differentiable_mollify ρ _) hx hCg hg
    Finset.univ _ ((sum_norm_sigmaCol_sq_le _).trans ?_)
  linarith [sq_nonneg ‖c.b x (y x) (k x)‖]

end Columns

/-! ### The mollified recursion on the cells of a driver -/

section Levy

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {n m : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
  {T L α β₁ β₂ β γ a : ℝ}

/-- **The mollified recursion on the cells of a Lévy driver**: for every grid of `N` cells of
length `τ ≤ τ₀` with `N τ ≤ T`, coefficients `C i` with the pointwise conditions, nodes `t i`, laws
`μ i`, `ρ` and bump functions `φ i`, there are fields with `v N = g`, each the next field of the
step on its cell for the mollification of the following one. -/
theorem exists_mollified_fields (S : StepConst (4 * L ^ 2) L T β γ a)
    (hR : IsRegime ν d G L α β₁ β₂ β γ a) {τ : ℝ} (hτ : 0 < τ) (hτs : τ ≤ S.τ₀) {N : ℕ}
    (hN : 0 < N) (hNT : N * τ ≤ T) (C : ℕ → Coeffs ν n m d)
    (hC : ∀ i ≤ N, PointwiseHyps G L α β₁ β₂ (C i)) (t : ℕ → ℝ) (μ : ℕ → P2 (TupleH ν n m d))
    (ρ : P2 (EuclideanSpace ℝ (Fin n)))
    (φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    ∃ (v y : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (k : ℕ → EuclideanSpace ℝ (Fin n) →
        WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)),
      (v N = fun x => (C N).g x ρ) ∧ (∀ i ≤ N, S.IsGood (GX G) (v i)) ∧
      ∀ i : Fin N, S.IsStep (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i)
          (ptCoeffs (C i) (t i) (μ i)) (mollify (φ (i + 1)) (v (i + 1))) (y i) (k i) ∧
        v i = nextField (ptCoeffs (C i) (t i) (μ i)) τ (y i) (k i) := by
  have hlt : ∀ j, N - 1 - j < N := fun j => by omega
  have hjT : ∀ j ≤ N, (j : ℝ) * τ ≤ T := fun j hj => by
    have : (j : ℝ) ≤ N := by exact_mod_cast hj
    nlinarith
  obtain ⟨v, y, k, h0, h1, h2, h3⟩ := StepConst.exists_fields (S := S) (G := GX G)
    (by positivity) hR.β_nonneg hR.γ_nonneg hτ hτs hNT
    (fun j => levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G ⟨N - 1 - j, hlt j⟩)
    (fun j => ptCoeffs (C (N - 1 - j)) (t (N - 1 - j)) (μ (N - 1 - j)))
    (fun j _ => lipSq_ptCoeffs (hC _ (hlt j).le) _ _)
    (fun j _ => hR.mono _ (hC _ (hlt j).le) _ _)
    (g := fun x => (C N).g x ρ) (fun x x' => (hC N le_rfl).lip_g x x' ρ ρ)
    (hR.terminal _ (hC N le_rfl) ρ) (fun j => mollify (φ (N - j)))
    (fun j hj w hw => hw.mollify _ hτ (hjT j hj))
  have hv : ∀ i < N, v (N - i) = nextField (ptCoeffs (C i) (t i) (μ i)) τ (y (N - 1 - i))
      (k (N - 1 - i)) := fun i hi => funext fun x => by
    have h4 := h2 (N - 1 - i) (by omega) x
    have e1 : N - 1 - (N - 1 - i) = i := by omega
    have e3 : N - 1 - i + 1 = N - i := by omega
    simp only [e1, e3] at h4
    exact h4
  refine ⟨fun i => v (N - i), fun i => y (N - 1 - i), fun i => k (N - 1 - i), by simpa using h0,
    fun i hi => (h3 (N - i) (Nat.sub_le _ _)).2.1, fun i => ⟨?_, hv i i.2⟩⟩
  have hi := i.2
  have e1 : N - 1 - (N - 1 - (i : ℕ)) = i := by omega
  have e2 : N - (N - 1 - (i : ℕ)) = i + 1 := by omega
  have e3 : N - ((i : ℕ) + 1) = N - 1 - i := by omega
  refine ⟨by positivity, hR.β_nonneg, hR.γ_nonneg, hτs, lipSq_ptCoeffs (hC _ hi.le) _ _,
    hR.mono _ (hC _ hi.le) _ _, (h3 (N - (i + 1)) (Nat.sub_le _ _)).2.1.mollify _, fun x => ?_, ?_⟩
  · have h4 := h1 (N - 1 - i) (by omega) x
    simp only [e1, e2] at h4
    simpa only [e3] using h4
  · rw [← hv i hi]
    exact (h3 (N - i) (Nat.sub_le _ _)).2.1

end Levy

end StepConst

end APosteriori.OneStep
