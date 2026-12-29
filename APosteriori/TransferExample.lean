/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkSineMonotone
import APosteriori.TimeModulus
import APosteriori.WellPosedness.Spec.Bridge25
import MVFBSDEJ.WellPosedness.Existence.CoeffBorelW2

/-!
# Transfer of a Brownian integrand to the jump integrand: the coefficients

Let `C₁` be the coefficients of a scalar system without jumps, `n = m = d = 1`, and `ν` a
probability measure on the marks. Appending a second forward and a second backward coordinate gives
the system with `n = m = 2` and, at `θ = (x, y, z, u)` and a law `μ`,

`b = (b₁, −y₂)`, `σ = (σ₁, −z₂)`, `h = (−u₁, c z₁ − u₂)`, `f = (f₁, x₂)`, `g = (g₁, x₂)`,

the entries of `C₁` being evaluated at the first coordinates and their law. This file defines the
projection onto the first coordinates and its action on laws, neither of which increases a norm or
a Wasserstein distance, and derives the Borel measurability, the origin values, the Lipschitz and
monotonicity conditions along the diagonal and a bound on the time modulus from those of `C₁`.

## Main definitions

* `headTuple`, `headTupleP2` — the projection onto the first coordinates, and on laws.
* `transferCoeffs` — the coefficients of the enlarged system.

## Main statements

* `jointBorel_transfer`, `originValues_transfer`, `timeModulus_transfer_le` — regularity.
* `diagonalLipschitzHAt_transfer`, `terminalLipschitz_transfer` — the Lipschitz conditions, with
  constant `L + |c| + 1`.
* `diagonalMonotone_transfer`, `terminalMonotone_transfer` — the monotonicity conditions, with
  `G = I₂` and the constants `min{α, 1}`, `min{β₁, 1} − c/2`, `min{β₂, 1}`.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace APosteriori

open MVFBSDEJ.Law MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System
  MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec

/-! ### Euclidean coordinates -/

section Euclidean

/-- The first coordinate of a vector of `ℝ²`. -/
noncomputable def headX (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ => x 0

/-- The first row of a matrix of `ℝ^{2×1}`. -/
noncomputable def headZ (z : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    EuclideanSpace ℝ (Fin 1 × Fin 1) :=
  WithLp.toLp 2 fun _ => z (0, 0)

/-- The vector `(a, r)` of `ℝ²`. -/
noncomputable def snocX (a : EuclideanSpace ℝ (Fin 1)) (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a 0, r]

/-- The matrix of `ℝ^{2×1}` with rows `a` and `r`. -/
noncomputable def snocZ (a : EuclideanSpace ℝ (Fin 1 × Fin 1)) (r : ℝ) :
    EuclideanSpace ℝ (Fin 2 × Fin 1) :=
  WithLp.toLp 2 fun p => ![a (0, 0), r] p.1

@[simp] theorem headX_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) : headX x i = x 0 := rfl
@[simp] theorem headZ_apply (z : EuclideanSpace ℝ (Fin 2 × Fin 1)) (p : Fin 1 × Fin 1) :
    headZ z p = z (0, 0) := rfl
@[simp] theorem snocX_zero (a : EuclideanSpace ℝ (Fin 1)) (r : ℝ) : snocX a r 0 = a 0 := rfl
@[simp] theorem snocX_one (a : EuclideanSpace ℝ (Fin 1)) (r : ℝ) : snocX a r 1 = r := rfl
@[simp] theorem snocZ_zero (a : EuclideanSpace ℝ (Fin 1 × Fin 1)) (r : ℝ) (j : Fin 1) :
    snocZ a r (0, j) = a (0, 0) := rfl
@[simp] theorem snocZ_one (a : EuclideanSpace ℝ (Fin 1 × Fin 1)) (r : ℝ) (j : Fin 1) :
    snocZ a r (1, j) = r := rfl

@[fun_prop] theorem continuous_headX : Continuous headX := by unfold headX; fun_prop
@[fun_prop] theorem continuous_headZ : Continuous headZ := by unfold headZ; fun_prop

@[fun_prop] theorem continuous_snocX :
    Continuous fun p : EuclideanSpace ℝ (Fin 1) × ℝ => snocX p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun p : EuclideanSpace ℝ (Fin 1) × ℝ => p.1 0
    fun_prop
  · exact continuous_snd

@[fun_prop] theorem continuous_snocZ :
    Continuous fun p : EuclideanSpace ℝ (Fin 1 × Fin 1) × ℝ => snocZ p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  obtain ⟨i, j⟩ := i
  fin_cases i
  · change Continuous fun p : EuclideanSpace ℝ (Fin 1 × Fin 1) × ℝ => p.1 (0, 0)
    fun_prop
  · exact continuous_snd

theorem headX_sub (x y : EuclideanSpace ℝ (Fin 2)) : headX (x - y) = headX x - headX y := rfl
theorem headZ_sub (x y : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    headZ (x - y) = headZ x - headZ y := rfl

theorem snocX_sub (a a' : EuclideanSpace ℝ (Fin 1)) (r r' : ℝ) :
    snocX a r - snocX a' r' = snocX (a - a') (r - r') := by
  ext i
  fin_cases i <;> rfl

theorem snocZ_sub (a a' : EuclideanSpace ℝ (Fin 1 × Fin 1)) (r r' : ℝ) :
    snocZ a r - snocZ a' r' = snocZ (a - a') (r - r') := by
  ext ⟨i, j⟩
  fin_cases i <;> rfl

theorem norm_headX_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖headX x‖ ^ 2 = x 0 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

theorem norm_headZ_sq (z : EuclideanSpace ℝ (Fin 2 × Fin 1)) : ‖headZ z‖ ^ 2 = z (0, 0) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

theorem norm_sq_eq_headX (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = ‖headX x‖ ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

theorem norm_sq_eq_headZ (z : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    ‖z‖ ^ 2 = ‖headZ z‖ ^ 2 + z (1, 0) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

theorem norm_headX_le (x : EuclideanSpace ℝ (Fin 2)) : ‖headX x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_headX x]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_headZ_le (z : EuclideanSpace ℝ (Fin 2 × Fin 1)) : ‖headZ z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_headZ z]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem abs_le_norm_X (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |x i| ≤ ‖x‖ :=
  PiLp.norm_apply_le x i

theorem abs_le_norm_Z (z : EuclideanSpace ℝ (Fin 2 × Fin 1)) (p : Fin 2 × Fin 1) : |z p| ≤ ‖z‖ :=
  PiLp.norm_apply_le z p

theorem norm_snocX_le (a : EuclideanSpace ℝ (Fin 1)) (r : ℝ) : ‖snocX a r‖ ≤ ‖a‖ + |r| := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have h : ‖snocX a r‖ ^ 2 = ‖a‖ ^ 2 + |r| ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  rw [h]
  nlinarith [norm_nonneg a, abs_nonneg r]

theorem norm_snocZ_le (a : EuclideanSpace ℝ (Fin 1 × Fin 1)) (r : ℝ) :
    ‖snocZ a r‖ ≤ ‖a‖ + |r| := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have h : ‖snocZ a r‖ ^ 2 = ‖a‖ ^ 2 + |r| ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [h]
  nlinarith [norm_nonneg a, abs_nonneg r]

theorem inner_snocX (a : EuclideanSpace ℝ (Fin 1)) (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (snocX a r) x = inner ℝ a (headX x) + r * x 1 := by
  simp [PiLp.inner_apply, mul_comm]

theorem inner_snocZ (a : EuclideanSpace ℝ (Fin 1 × Fin 1)) (r : ℝ)
    (z : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    inner ℝ (snocZ a r) z = inner ℝ a (headZ z) + r * z (1, 0) := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type, mul_comm]

end Euclidean

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}

/-! ### The jump channel -/

section JumpChannel

variable [IsProbabilityMeasure ν]

variable (ν) in
/-- The element `e ↦ (0, r)` of `L²(ν; ℝ²)`, for a probability measure `ν`. -/
noncomputable def constU (r : ℝ) : Lp (EuclideanSpace ℝ (Fin 2)) 2 ν :=
  Lp.const 2 ν (WithLp.toLp 2 ![0, r])

theorem constU_sub (r r' : ℝ) : constU ν r - constU ν r' = constU ν (r - r') := by
  rw [constU, constU, ← map_sub]
  congr 1
  ext i
  fin_cases i <;> simp

theorem norm_constU (r : ℝ) : ‖constU ν r‖ = |r| := by
  have h : ‖(WithLp.toLp 2 ![0, r] : EuclideanSpace ℝ (Fin 2))‖ = |r| := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  refine (Lp.norm_const' (p := 2) (μ := ν) (c := (WithLp.toLp 2 ![0, r] : EuclideanSpace ℝ (Fin 2)))
    two_ne_zero ENNReal.ofNat_ne_top).trans ?_
  rw [h]
  simp

theorem continuous_constU : Continuous (constU ν) := by
  refine (LipschitzWith.of_dist_le' (K := 1) fun r r' => ?_).continuous
  rw [dist_eq_norm, constU_sub, norm_constU, one_mul, Real.dist_eq]

end JumpChannel

/-! ### The projection onto the first coordinates -/

/-- The projection `(x, y, z, u) ↦ (x₁, y₁, z₁)` onto the tuples of the scalar system without
jumps. -/
noncomputable def headTuple (θ : TupleH ν 2 2 1) : TupleH (0 : Measure E) 1 1 1 :=
  (headX θ.1, headX θ.2.1, headZ θ.2.2.1, 0)

theorem headTuple_sub (θ θ' : TupleH ν 2 2 1) :
    headTuple (θ - θ') = headTuple θ - headTuple θ' :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (sub_zero _).symm))

theorem headTuple_zero : headTuple (0 : TupleH ν 2 2 1) = 0 := rfl

theorem continuous_headTuple : Continuous (headTuple : TupleH ν 2 2 1 → _) := by
  unfold headTuple
  fun_prop

theorem norm_headTuple_le (θ : TupleH ν 2 2 1) : ‖headTuple θ‖ ≤ ‖θ‖ := by
  simp only [Prod.norm_def, headTuple, norm_zero]
  exact max_le_max (norm_headX_le _) (max_le_max (norm_headX_le _)
    (max_le_max (norm_headZ_le _) (norm_nonneg _)))

theorem tupleNorm_headTuple_le (θ : TupleH ν 2 2 1) : tupleNorm (headTuple θ) ≤ tupleNorm θ := by
  have h1 := norm_headX_le θ.1
  have h2 := norm_headX_le θ.2.1
  have h3 := norm_headZ_le θ.2.2.1
  have h4 := norm_nonneg θ.2.2.2
  simp only [tupleNorm, headTuple, norm_zero]
  linarith

theorem norm_toL2_headTuple_le (θ : TupleH ν 2 2 1) : ‖toL2 (headTuple θ)‖ ≤ ‖toL2 θ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toL2_sq, norm_toL2_sq]
  simp only [channelSq, headTuple, norm_zero]
  have h1 := norm_headX_le θ.1
  have h2 := norm_headX_le θ.2.1
  have h3 := norm_headZ_le θ.2.2.1
  gcongr
  exact norm_nonneg _

section Laws

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

theorem measurable_headTuple : Measurable (headTuple : TupleH ν 2 2 1 → _) :=
  continuous_headTuple.measurable

/-- The image of a law under `headTuple`: the law of the first coordinates. -/
noncomputable def headTupleP2 (μ : P2 (TupleH ν 2 2 1)) : P2 (TupleH (0 : Measure E) 1 1 1) :=
  μ.map measurable_headTuple norm_headTuple_le

/-- The image of a law on `ℝ²` under the first coordinate. -/
noncomputable def headXP2 (ρ : P2 (EuclideanSpace ℝ (Fin 2))) : P2 (EuclideanSpace ℝ (Fin 1)) :=
  ρ.map continuous_headX.measurable norm_headX_le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] [IsProbabilityMeasure P] in
theorem memLp_headTuple {Θ : Ω → TupleH ν 2 2 1} (h : MemLp Θ 2 P) :
    MemLp (fun ω => headTuple (Θ ω)) 2 P :=
  h.of_le (continuous_headTuple.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (ae_of_all _ fun ω => norm_headTuple_le (Θ ω))

omit [IsProbabilityMeasure P] in
theorem memLp_headX {ξ : Ω → EuclideanSpace ℝ (Fin 2)} (h : MemLp ξ 2 P) :
    MemLp (fun ω => headX (ξ ω)) 2 P :=
  h.of_le (continuous_headX.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (ae_of_all _ fun ω => norm_headX_le (ξ ω))

/-- The law of the first coordinates of a square-integrable tuple. -/
theorem lawP2_headTuple {Θ : Ω → TupleH ν 2 2 1} (h : MemLp Θ 2 P) :
    headTupleP2 (lawP2 P Θ) = lawP2 P fun ω => headTuple (Θ ω) := by
  refine P2.ext_law ?_
  rw [lawP2_law (memLp_headTuple h)]
  change (lawP2 P Θ).law.map headTuple = _
  rw [lawP2_law h, AEMeasurable.map_map_of_aemeasurable measurable_headTuple.aemeasurable
    h.aestronglyMeasurable.aemeasurable]
  rfl

/-- The law of the first coordinate of a square-integrable vector. -/
theorem lawP2_headX {ξ : Ω → EuclideanSpace ℝ (Fin 2)} (h : MemLp ξ 2 P) :
    headXP2 (lawP2 P ξ) = lawP2 P fun ω => headX (ξ ω) := by
  refine P2.ext_law ?_
  rw [lawP2_law (memLp_headX h)]
  change (lawP2 P ξ).law.map headX = _
  rw [lawP2_law h, AEMeasurable.map_map_of_aemeasurable continuous_headX.measurable.aemeasurable
    h.aestronglyMeasurable.aemeasurable]
  rfl

theorem headTupleP2_dirac_zero :
    headTupleP2 (P2.dirac (0 : TupleH ν 2 2 1)) = P2.dirac 0 := by
  refine P2.ext_law ?_
  change (Measure.dirac (0 : TupleH ν 2 2 1)).map headTuple = Measure.dirac 0
  rw [Measure.map_dirac' measurable_headTuple, headTuple_zero]

/-- `headTupleP2` does not increase the Hilbert-norm 2-Wasserstein distance. -/
theorem w2H_headTupleP2_le (μ μ' : P2 (TupleH ν 2 2 1)) :
    w2H (headTupleP2 μ) (headTupleP2 μ') ≤ w2H μ μ' := by
  have hK : Measurable fun v : TupleL2 (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2 × Fin 1)) (Lp (EuclideanSpace ℝ (Fin 2)) 2 ν) =>
      toL2 (headTuple (ofL2 v)) :=
    measurable_toL2.comp (measurable_headTuple.comp measurable_ofL2)
  have h := w2_map_le_of_norm_sub_le hK (fun v v' => by
      rw [← toL2_sub, ← headTuple_sub]
      refine (norm_toL2_headTuple_le _).trans ?_
      rw [toL2_sub, toL2_ofL2, toL2_ofL2])
    (μ.law.map toL2) (μ'.law.map toL2) (w2sq_map_toL2_ne_top μ μ')
  rw [Measure.map_map hK measurable_toL2, Measure.map_map hK measurable_toL2] at h
  refine le_of_eq_of_le ?_ h
  change w2 ((μ.law.map headTuple).map toL2) ((μ'.law.map headTuple).map toL2) = _
  rw [Measure.map_map measurable_toL2 measurable_headTuple,
    Measure.map_map measurable_toL2 measurable_headTuple]
  rfl

/-- `headXP2` does not increase the 2-Wasserstein distance. -/
theorem w2P_headXP2_le (ρ ρ' : P2 (EuclideanSpace ℝ (Fin 2))) :
    w2P (headXP2 ρ) (headXP2 ρ') ≤ w2P ρ ρ' :=
  w2_map_le_of_norm_sub_le continuous_headX.measurable
    (fun x y => (norm_headX_le (x - y))) ρ.law ρ'.law (w2sq_ne_top ρ ρ')

theorem continuous_headTupleP2 :
    Continuous fun μ : TupleP2WH ν 2 2 1 => (headTupleP2 μ.toP2).toP2WH := by
  refine (LipschitzWith.of_dist_le' (K := 1) fun μ μ' => ?_).continuous
  rw [one_mul]
  exact w2H_headTupleP2_le μ.toP2 μ'.toP2

theorem continuous_headXP2 :
    Continuous fun ρ : P2W (EuclideanSpace ℝ (Fin 2)) => (headXP2 ρ.toP2).toP2W := by
  refine (LipschitzWith.of_dist_le' (K := 1) fun ρ ρ' => ?_).continuous
  rw [one_mul]
  exact w2P_headXP2_le ρ.toP2 ρ'.toP2

/-! ### The coefficients -/

variable [IsProbabilityMeasure ν]

variable (ν) in
/-- **The coefficients of the enlarged system**: `b = (b₁, −y₂)`, `σ = (σ₁, −z₂)`,
`h = (−u₁, c z₁ − u₂)`, `f = (f₁, x₂)` and `g = (g₁, x₂)`, with `b₁, σ₁, f₁, g₁` the coefficients
of a scalar system without jumps, evaluated at the first coordinates and their law. -/
noncomputable def transferCoeffs (c : ℝ) (C₁ : Coeffs (0 : Measure E) 1 1 1) : Coeffs ν 2 2 1 where
  b t θ μ := snocX (C₁.b t (headTuple θ) (headTupleP2 μ)) (-θ.2.1 1)
  σ t θ μ := snocZ (C₁.σ t (headTuple θ) (headTupleP2 μ)) (-θ.2.2.1 (1, 0))
  h _ θ _ := constU ν (c * θ.2.2.1 (0, 0)) - θ.2.2.2
  f t θ μ := snocX (C₁.f t (headTuple θ) (headTupleP2 μ)) (θ.1 1)
  g x ρ := snocX (C₁.g (headX x) (headXP2 ρ)) (x 1)

variable {c T L α β₁ β₂ : ℝ} {C₁ : Coeffs (0 : Measure E) 1 1 1}

/-- A continuous function of a Borel measurable and a continuous function is Borel measurable. -/
theorem borel_comp_prodMk {A V W : Type*} [TopologicalSpace A] [TopologicalSpace V]
    [TopologicalSpace W] [SecondCountableTopology V] {F : A → V} {r : A → ℝ} {k : V × ℝ → W}
    (hF : Measurable[borel A, borel V] F) (hr : Continuous r) (hk : Continuous k) :
    Measurable[borel A, borel W] fun a => k (F a, r a) := by
  letI : MeasurableSpace A := borel A
  haveI : BorelSpace A := ⟨rfl⟩
  letI : MeasurableSpace V := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  letI : MeasurableSpace W := borel W
  haveI : BorelSpace W := ⟨rfl⟩
  exact hk.measurable.comp (Measurable.prodMk hF hr.measurable)

/-- **Borel measurability** of the coefficients passes to the enlarged system. -/
theorem jointBorel_transfer (h : JointBorel T C₁) : JointBorel T (transferCoeffs ν c C₁) := by
  set S := Set.Icc (0 : ℝ) T × TupleH ν 2 2 1 × TupleP2WH ν 2 2 1
  have hθ : Continuous fun p : S => p.2.1 := continuous_fst.comp continuous_snd
  have hc : Continuous fun p : S => ((p.1, headTuple p.2.1, (headTupleP2 p.2.2.toP2).toP2WH) :
        Set.Icc (0 : ℝ) T × TupleH (0 : Measure E) 1 1 1 × TupleP2WH (0 : Measure E) 1 1 1) :=
    continuous_fst.prodMk ((continuous_headTuple.comp hθ).prodMk
      (continuous_headTupleP2.comp (continuous_snd.comp continuous_snd)))
  have hm := hc.borel_measurable
  have hcg : Continuous fun p : EuclideanSpace ℝ (Fin 2) × P2W (EuclideanSpace ℝ (Fin 2)) =>
      ((headX p.1, (headXP2 p.2.toP2).toP2W) :
        EuclideanSpace ℝ (Fin 1) × P2W (EuclideanSpace ℝ (Fin 1))) :=
    (continuous_headX.comp continuous_fst).prodMk (continuous_headXP2.comp continuous_snd)
  have hmg := hcg.borel_measurable
  have hg1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × P2W (EuclideanSpace ℝ (Fin 2)) =>
      p.1 1 :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1).comp continuous_fst
  exact
    { b_meas := borel_comp_prodMk (h.b_meas.comp hm) (r := fun p : S => -p.2.1.2.1 1) (by fun_prop)
        continuous_snocX
      σ_meas := borel_comp_prodMk
        (h.σ_meas.comp hm) (r := fun p : S => -p.2.1.2.2.1 (1, 0)) (by fun_prop)
        continuous_snocZ
      h_meas := ((continuous_constU.comp (by fun_prop : Continuous fun p : S =>
        c * p.2.1.2.2.1 (0, 0))).sub hθ.snd.snd.snd).borel_measurable
      f_meas := borel_comp_prodMk (h.f_meas.comp hm) (r := fun p : S => p.2.1.1 1) (by fun_prop)
        continuous_snocX
      g_meas := borel_comp_prodMk (h.g_meas.comp hmg)
        hg1 continuous_snocX }

/-- **The origin values** of the enlarged system are square integrable when those of `C₁` are. -/
theorem originValues_transfer (h : OriginValues T C₁) :
    OriginValues T (transferCoeffs ν c C₁) := by
  have hX : ∀ {F : ℝ → EuclideanSpace ℝ (Fin 1)},
      MemLp F 2 (volume.restrict (Set.Ioo 0 T)) →
      MemLp (fun t => snocX (F t) 0) 2 (volume.restrict (Set.Ioo 0 T)) := fun hF =>
    hF.of_le ((by fun_prop : Continuous fun a : EuclideanSpace ℝ (Fin 1) =>
      snocX a 0).comp_aestronglyMeasurable hF.aestronglyMeasurable)
      (ae_of_all _ fun t => (norm_snocX_le _ 0).trans (by simp))
  have hZ : ∀ {F : ℝ → EuclideanSpace ℝ (Fin 1 × Fin 1)},
      MemLp F 2 (volume.restrict (Set.Ioo 0 T)) →
      MemLp (fun t => snocZ (F t) 0) 2 (volume.restrict (Set.Ioo 0 T)) := fun hF =>
    hF.of_le ((by fun_prop : Continuous fun a : EuclideanSpace ℝ (Fin 1 × Fin 1) =>
      snocZ a 0).comp_aestronglyMeasurable hF.aestronglyMeasurable)
      (ae_of_all _ fun t => (norm_snocZ_le _ 0).trans (by simp))
  have h0 : constU ν (c * (0 : TupleH ν 2 2 1).2.2.1 (0, 0)) - (0 : TupleH ν 2 2 1).2.2.2 = 0 := by
    have : c * (0 : TupleH ν 2 2 1).2.2.1 (0, 0) = 0 := mul_zero c
    rw [this, ← sub_self (0 : ℝ), ← constU_sub, sub_self]
    exact sub_zero _
  constructor
  · convert hX h.b_memLp using 2 with t
    simp [transferCoeffs, headTuple_zero, headTupleP2_dirac_zero]
  · convert hZ h.σ_memLp using 2 with t
    simp [transferCoeffs, headTuple_zero, headTupleP2_dirac_zero]
  · simp only [transferCoeffs, h0]
    exact MemLp.zero
  · convert hX h.f_memLp using 2 with t
    simp [transferCoeffs, headTuple_zero, headTupleP2_dirac_zero]

/-! ### The time modulus -/

omit [IsProbabilityMeasure ν] in
/-- The growth weight does not increase under the projection onto the first coordinates. -/
theorem growthWeight_headTuple_le (θ : TupleH ν 2 2 1) (μ : P2 (TupleH ν 2 2 1)) :
    growthWeight (headTuple θ) (headTupleP2 μ) ≤ growthWeight θ μ := by
  have h1 := norm_toL2_headTuple_le θ
  have h2 := w2H_headTupleP2_le μ (P2.dirac 0)
  rw [headTupleP2_dirac_zero] at h2
  unfold growthWeight
  linarith

omit [IsProbabilityMeasure ν] in
/-- A coefficient of the enlarged system whose time increments are bounded by those of a
coefficient of `C₁` has a smaller time modulus. -/
theorem coeffModulus_le_of_headTuple {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {ψ : ℝ → TupleH ν 2 2 1 → P2 (TupleH ν 2 2 1) → V}
    {φ : ℝ → TupleH (0 : Measure E) 1 1 1 → P2 (TupleH (0 : Measure E) 1 1 1) → W}
    (h : ∀ t s θ μ, ‖ψ t θ μ - ψ s θ μ‖
      ≤ ‖φ t (headTuple θ) (headTupleP2 μ) - φ s (headTuple θ) (headTupleP2 μ)‖) (τ : ℝ) :
    coeffModulus T ψ τ ≤ coeffModulus T φ τ := by
  refine iSup₂_le fun t ht => iSup₂_le fun s hs => iSup_le fun hts => iSup₂_le fun θ μ => ?_
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (le_coeffModulus ht hs hts (headTuple θ) (headTupleP2 μ))
  exact div_le_div₀ (norm_nonneg _) (h t s θ μ) (growthWeight_pos _ _)
    (growthWeight_headTuple_le θ μ)

/-- **The time modulus does not increase** when the coordinate is appended. -/
theorem timeModulus_transfer_le (τ : ℝ) :
    timeModulus T (transferCoeffs ν c C₁) τ ≤ timeModulus T C₁ τ := by
  refine max_le_max (max_le_max ?_ ?_) (max_le_max ?_ ?_)
  · refine coeffModulus_le_of_headTuple (fun t s θ μ => ?_) τ
    simp only [transferCoeffs, snocX_sub, sub_self]
    exact (norm_snocX_le _ 0).trans (by simp)
  · refine coeffModulus_le_of_headTuple (fun t s θ μ => ?_) τ
    simp only [transferCoeffs, snocZ_sub, sub_self]
    exact (norm_snocZ_le _ 0).trans (by simp)
  · refine coeffModulus_le_of_headTuple (fun t s θ μ => ?_) τ
    simp only [transferCoeffs, sub_self, norm_zero]
    exact norm_nonneg _
  · refine coeffModulus_le_of_headTuple (fun t s θ μ => ?_) τ
    simp only [transferCoeffs, snocX_sub, sub_self]
    exact (norm_snocX_le _ 0).trans (by simp)

/-- **Coefficient time-regularity** passes to the enlarged system. -/
theorem coeffTimeRegular_transfer (h : CoeffTimeRegular T C₁) :
    CoeffTimeRegular T (transferCoeffs ν c C₁) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun τ => timeModulus_transfer_le τ

/-! ### The Lipschitz conditions along the diagonal -/

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

/-- **The interior Lipschitz condition** of the enlarged system, with constant `L + |c| + 1`. -/
theorem diagonalLipschitzHAt_transfer (hL : 0 ≤ L) {t : ℝ}
    (h : DiagonalLipschitzHAt ℱ P t L C₁) :
    DiagonalLipschitzHAt ℱ P t (L + |c| + 1) (transferCoeffs ν c C₁) := by
  intro Θ Θ' hΘ hΘ' hΘ2 hΘ2'
  filter_upwards [h (fun ω => headTuple (Θ ω)) (fun ω => headTuple (Θ' ω))
    (continuous_headTuple.comp_stronglyMeasurable hΘ)
    (continuous_headTuple.comp_stronglyMeasurable hΘ')
    (memLp_headTuple hΘ2) (memLp_headTuple hΘ2')] with ω hω
  have hw := w2H_headTupleP2_le (lawP2 P Θ) (lawP2 P Θ')
  have hw0 := w2H_nonneg (lawP2 P Θ) (lawP2 P Θ')
  rw [← lawP2_headTuple hΘ2, ← lawP2_headTuple hΘ2', ← headTuple_sub] at hω
  have hN := tupleNorm_headTuple_le (Θ ω - Θ' ω)
  have hmain : L * (tupleNorm (headTuple (Θ ω - Θ' ω))
        + w2H (headTupleP2 (lawP2 P Θ)) (headTupleP2 (lawP2 P Θ')))
      ≤ L * (tupleNorm (Θ ω - Θ' ω) + w2H (lawP2 P Θ) (lawP2 P Θ')) :=
    mul_le_mul_of_nonneg_left (add_le_add hN hw) hL
  have e1 : -(Θ ω).2.1 1 - -(Θ' ω).2.1 1 = -((Θ ω - Θ' ω).2.1 1) := by
    change _ = -((Θ ω).2.1 1 - (Θ' ω).2.1 1)
    ring
  have e2 : -(Θ ω).2.2.1 (1, 0) - -(Θ' ω).2.2.1 (1, 0) = -((Θ ω - Θ' ω).2.2.1 (1, 0)) := by
    change _ = -((Θ ω).2.2.1 (1, 0) - (Θ' ω).2.2.1 (1, 0))
    ring
  have e3 : constU ν (c * (Θ ω).2.2.1 (0, 0)) - (Θ ω).2.2.2
        - (constU ν (c * (Θ' ω).2.2.1 (0, 0)) - (Θ' ω).2.2.2)
      = constU ν (c * (Θ ω - Θ' ω).2.2.1 (0, 0)) - (Θ ω - Θ' ω).2.2.2 := by
    have : c * (Θ ω - Θ' ω).2.2.1 (0, 0)
        = c * (Θ ω).2.2.1 (0, 0) - c * (Θ' ω).2.2.1 (0, 0) := mul_sub _ _ _
    rw [this, ← constU_sub]
    exact sub_sub_sub_comm _ _ _ _
  have e4 : (Θ ω).1 1 - (Θ' ω).1 1 = (Θ ω - Θ' ω).1 1 := rfl
  simp only [transferCoeffs, snocX_sub, snocZ_sub, e1, e2, e3, e4]
  set δ := Θ ω - Θ' ω
  have b1 := norm_snocX_le (C₁.b t (headTuple (Θ ω)) (headTupleP2 (lawP2 P Θ))
    - C₁.b t (headTuple (Θ' ω)) (headTupleP2 (lawP2 P Θ'))) (-δ.2.1 1)
  have b2 := norm_snocZ_le (C₁.σ t (headTuple (Θ ω)) (headTupleP2 (lawP2 P Θ))
    - C₁.σ t (headTuple (Θ' ω)) (headTupleP2 (lawP2 P Θ'))) (-δ.2.2.1 (1, 0))
  have b3 := norm_sub_le (constU ν (c * δ.2.2.1 (0, 0))) δ.2.2.2
  have b4 := norm_snocX_le (C₁.f t (headTuple (Θ ω)) (headTupleP2 (lawP2 P Θ))
    - C₁.f t (headTuple (Θ' ω)) (headTupleP2 (lawP2 P Θ'))) (δ.1 1)
  rw [abs_neg] at b1 b2
  rw [norm_constU, abs_mul] at b3
  have a1 := abs_le_norm_X δ.2.1 1
  have a2 := abs_le_norm_Z δ.2.2.1 (1, 0)
  have a3 := mul_le_mul_of_nonneg_left (abs_le_norm_Z δ.2.2.1 (0, 0)) (abs_nonneg c)
  have a4 := abs_le_norm_X δ.1 1
  have hh := norm_nonneg (C₁.h t (headTuple (Θ ω)) (headTupleP2 (lawP2 P Θ))
    - C₁.h t (headTuple (Θ' ω)) (headTupleP2 (lawP2 P Θ')))
  have ht : tupleNorm δ = ‖δ.1‖ + ‖δ.2.1‖ + ‖δ.2.2.1‖ + ‖δ.2.2.2‖ := rfl
  have a5 : |c| * ‖δ.2.2.1‖ ≤ |c| * (tupleNorm δ + w2H (lawP2 P Θ) (lawP2 P Θ')) := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    have h1 := norm_nonneg δ.1
    have h2 := norm_nonneg δ.2.1
    have h4 := norm_nonneg δ.2.2.2
    linarith
  rw [add_mul, add_mul, one_mul]
  linarith

/-- **The terminal Lipschitz condition** of the enlarged system, with constant `L + |c| + 1`. -/
theorem terminalLipschitz_transfer (hL : 0 ≤ L) (h : TerminalLipschitz ℱ P T L C₁.g) :
    TerminalLipschitz ℱ P T (L + |c| + 1) (transferCoeffs ν c C₁).g := by
  intro ξ ξ' hξ hξ' hξ2 hξ2'
  filter_upwards [h (fun ω => headX (ξ ω)) (fun ω => headX (ξ' ω))
    (continuous_headX.comp_stronglyMeasurable hξ) (continuous_headX.comp_stronglyMeasurable hξ')
    (memLp_headX hξ2) (memLp_headX hξ2')] with ω hω
  rw [← lawP2_headX hξ2, ← lawP2_headX hξ2', ← headX_sub] at hω
  have hw := w2P_headXP2_le (lawP2 P ξ) (lawP2 P ξ')
  have hw0 := w2P_nonneg (lawP2 P ξ) (lawP2 P ξ')
  have hN := norm_headX_le (ξ ω - ξ' ω)
  have hN0 := norm_nonneg (ξ ω - ξ' ω)
  have hmain := mul_le_mul_of_nonneg_left (add_le_add hN hw) hL
  have a4 : |ξ ω 1 - ξ' ω 1| ≤ ‖ξ ω - ξ' ω‖ := abs_le_norm_X (ξ ω - ξ' ω) 1
  simp only [transferCoeffs, snocX_sub]
  refine (norm_snocX_le _ _).trans ?_
  have a5 : 0 ≤ |c| * (‖ξ ω - ξ' ω‖ + w2P (lawP2 P ξ) (lawP2 P ξ')) := by positivity
  rw [add_mul, add_mul, one_mul]
  linarith

/-! ### The monotonicity conditions along the diagonal -/

/-- **The pointwise comparison of the pairings**: the pairing of the enlarged system is at most
that of `C₁` at the first coordinates plus
`(c/2) |δz₁|² − |δy₂|² − |δz₂|² − (1 − c/2) ‖δu‖² − |δx₂|²`. -/
theorem interiorPairing_transfer_le (hc : 0 ≤ c) (t : ℝ) (θ θ' : TupleH ν 2 2 1)
    (μ μ' : P2 (TupleH ν 2 2 1)) :
    interiorPairing (GX (1 : Matrix (Fin 2) (Fin 2) ℝ)) (GZ 1) (GU 1 ν)
        (diagDiff (transferCoeffs ν c C₁) t θ θ' μ μ')
      ≤ interiorPairing (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 (0 : Measure E))
          (diagDiff C₁ t (headTuple θ) (headTuple θ') (headTupleP2 μ) (headTupleP2 μ'))
        + (c / 2 * ‖headZ (θ.2.2.1 - θ'.2.2.1)‖ ^ 2 - (θ.2.1 - θ'.2.1) 1 ^ 2
          - (θ.2.2.1 - θ'.2.2.1) (1, 0) ^ 2 - (1 - c / 2) * ‖θ.2.2.2 - θ'.2.2.2‖ ^ 2
          - (θ.1 - θ'.1) 1 ^ 2) := by
  have e3 : constU ν (c * θ.2.2.1 (0, 0)) - θ.2.2.2
        - (constU ν (c * θ'.2.2.1 (0, 0)) - θ'.2.2.2)
      = constU ν (c * (θ.2.2.1 - θ'.2.2.1) (0, 0)) - (θ.2.2.2 - θ'.2.2.2) := by
    have : c * (θ.2.2.1 - θ'.2.2.1) (0, 0)
        = c * θ.2.2.1 (0, 0) - c * θ'.2.2.1 (0, 0) := mul_sub _ _ _
    rw [this, ← constU_sub]
    exact sub_sub_sub_comm _ _ _ _
  have e1 : -θ.2.1 1 - -θ'.2.1 1 = -((θ.2.1 - θ'.2.1) 1) := by
    change _ = -(θ.2.1 1 - θ'.2.1 1)
    ring
  have e2 : -θ.2.2.1 (1, 0) - -θ'.2.2.1 (1, 0) = -((θ.2.2.1 - θ'.2.2.1) (1, 0)) := by
    change _ = -(θ.2.2.1 (1, 0) - θ'.2.2.1 (1, 0))
    ring
  have e4 : θ.1 1 - θ'.1 1 = (θ.1 - θ'.1) 1 := rfl
  have hu : (headTuple θ).2.2.2 - (headTuple θ').2.2.2 = 0 := sub_self _
  simp only [interiorPairing, diagDiff, GX_one, GZ_one, GU_one,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id, hu, inner_zero_right, add_zero,
    transferCoeffs, snocX_sub, snocZ_sub, e1, e2, e3, e4, inner_neg_left, inner_snocX,
    inner_snocZ, inner_sub_left]
  have h1 : headX (θ.2.1 - θ'.2.1) = (headTuple θ).2.1 - (headTuple θ').2.1 := rfl
  have h2 : headZ (θ.2.2.1 - θ'.2.2.1) = (headTuple θ).2.2.1 - (headTuple θ').2.2.1 := rfl
  have h3 : headX (θ.1 - θ'.1) = (headTuple θ).1 - (headTuple θ').1 := rfl
  have hCS := real_inner_le_norm (constU ν (c * (θ.2.2.1 - θ'.2.2.1) (0, 0)))
    (θ.2.2.2 - θ'.2.2.2)
  have hz : |(θ.2.2.1 - θ'.2.2.1) (0, 0)| ^ 2 = ‖headZ (θ.2.2.1 - θ'.2.2.1)‖ ^ 2 := by
    rw [norm_headZ_sq, sq_abs]
  rw [norm_constU, abs_mul, abs_of_nonneg hc] at hCS
  have hY : c * |(θ.2.2.1 - θ'.2.2.1) (0, 0)| * ‖θ.2.2.2 - θ'.2.2.2‖
      ≤ c / 2 * (‖headZ (θ.2.2.1 - θ'.2.2.1)‖ ^ 2 + ‖θ.2.2.2 - θ'.2.2.2‖ ^ 2) := by
    rw [← hz]
    nlinarith [mul_nonneg hc
      (sq_nonneg (|(θ.2.2.1 - θ'.2.2.1) (0, 0)| - ‖θ.2.2.2 - θ'.2.2.2‖))]
  have hS : inner ℝ θ.2.2.2 (θ.2.2.2 - θ'.2.2.2) - inner ℝ θ'.2.2.2 (θ.2.2.2 - θ'.2.2.2)
      = ‖θ.2.2.2 - θ'.2.2.2‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  rw [← h1, ← h2, ← h3]
  linarith

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] [IsProbabilityMeasure P]
  [IsProbabilityMeasure ν] in
/-- A continuous image of a square-integrable tuple with no larger norm is square integrable. -/
theorem integrable_norm_sq_comp {δ : Ω → TupleH ν 2 2 1} (hδ : MemLp δ 2 P) {F : Type*}
    [NormedAddCommGroup F] {k : TupleH ν 2 2 1 → F} (hk : Continuous k)
    (hle : ∀ θ, ‖k θ‖ ≤ ‖θ‖) : Integrable (fun ω => ‖k (δ ω)‖ ^ 2) P :=
  (MemLp.of_le hδ (hk.comp_aestronglyMeasurable hδ.aestronglyMeasurable)
    (ae_of_all _ fun _ => hle _)).integrable_norm_pow two_ne_zero

/-- **The interior monotonicity condition** of the enlarged system with `G = I₂`, from that of
`C₁` with the constants `β₁, β₂`: it holds with `min{β₁, 1} − c/2` and `min{β₂, 1}`. -/
theorem diagonalMonotone_transfer (hc : 0 ≤ c) (hJ : JointBorel T C₁) (hL : 0 ≤ L)
    (hLip : DiagonalLipschitzH ℱ P T L C₁)
    (h : DiagonalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) β₁ β₂ C₁) :
    DiagonalMonotone ℱ P T (1 : Matrix (Fin 2) (Fin 2) ℝ) (min β₁ 1 - c / 2) (min β₂ 1)
      (transferCoeffs ν c C₁) := by
  filter_upwards [h, hLip, ae_restrict_mem measurableSet_Icc] with t ht hLt htI Θ Θ' hΘ hΘ' hΘ2
    hΘ2'
  have hm := continuous_headTuple.comp_stronglyMeasurable hΘ
  have hm' := continuous_headTuple.comp_stronglyMeasurable hΘ'
  have h0 := ht (fun ω => headTuple (Θ ω)) (fun ω => headTuple (Θ' ω)) hm hm'
    (memLp_headTuple hΘ2) (memLp_headTuple hΘ2')
  have hI1 := integrable_interiorPairing_of_diagonalLipschitzHAt
    (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (jointBorel_iff.mp hJ).1 htI hLt hm hm'
    (memLp_headTuple hΘ2) (memLp_headTuple hΘ2')
  have hI2 := integrable_interiorPairing_of_diagonalLipschitzHAt
    (G := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (jointBorel_iff.mp (jointBorel_transfer (ν := ν)
    (c := c) hJ)).1 htI (diagonalLipschitzHAt_transfer hL hLt) hΘ hΘ' hΘ2 hΘ2'
  rw [← lawP2_headTuple hΘ2, ← lawP2_headTuple hΘ2'] at h0 hI1
  have hD : MemLp (fun ω => Θ ω - Θ' ω) 2 P := hΘ2.sub hΘ2'
  have n1 : ∀ θ : TupleH ν 2 2 1, ‖θ.1‖ ≤ ‖θ‖ := fun θ => norm_fst_le θ
  have n2 : ∀ θ : TupleH ν 2 2 1, ‖θ.2.1‖ ≤ ‖θ‖ := fun θ =>
    (norm_fst_le θ.2).trans (norm_snd_le θ)
  have n3 : ∀ θ : TupleH ν 2 2 1, ‖θ.2.2.1‖ ≤ ‖θ‖ := fun θ =>
    (norm_fst_le θ.2.2).trans ((norm_snd_le θ.2).trans (norm_snd_le θ))
  have n4 : ∀ θ : TupleH ν 2 2 1, ‖θ.2.2.2‖ ≤ ‖θ‖ := fun θ =>
    (norm_snd_le θ.2.2).trans ((norm_snd_le θ.2).trans (norm_snd_le θ))
  have i1 := integrable_norm_sq_comp hD (k := fun θ : TupleH ν 2 2 1 => θ.1 1)
    (by fun_prop) fun θ => (abs_le_norm_X _ 1).trans (n1 θ)
  have i2 := integrable_norm_sq_comp hD (k := fun θ : TupleH ν 2 2 1 => θ.2.1 1)
    (by fun_prop) fun θ => (abs_le_norm_X _ 1).trans (n2 θ)
  have i3 := integrable_norm_sq_comp hD (k := fun θ : TupleH ν 2 2 1 => θ.2.2.1 (1, 0))
    (by fun_prop) fun θ => (abs_le_norm_Z _ (1, 0)).trans (n3 θ)
  have i4 := integrable_norm_sq_comp hD (k := fun θ : TupleH ν 2 2 1 => θ.2.2.2) (by fun_prop) n4
  have i5 := integrable_norm_sq_comp hD (k := fun θ : TupleH ν 2 2 1 => headZ θ.2.2.1)
    (by fun_prop) fun θ => (norm_headZ_le _).trans (n3 θ)
  have i6 := integrable_norm_sq_comp hD (k := fun θ : TupleH ν 2 2 1 => headX θ.1)
    (by fun_prop) fun θ => (norm_headX_le _).trans (n1 θ)
  have i7 := integrable_norm_sq_comp hD (k := fun θ : TupleH ν 2 2 1 => headX θ.2.1)
    (by fun_prop) fun θ => (norm_headX_le _).trans (n2 θ)
  simp only [Real.norm_eq_abs, sq_abs] at i1 i2 i3
  have hR := ((((i5.const_mul (c / 2)).sub i2).sub i3).sub (i4.const_mul (1 - c / 2))).sub i1
  have hd1 : Integrable (fun ω => dissipation (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1)
      (GU 1 (0 : Measure E)) β₁ β₂ (diagDiff C₁ t (headTuple (Θ ω)) (headTuple (Θ' ω))
      (headTupleP2 (lawP2 P Θ)) (headTupleP2 (lawP2 P Θ')))) P := by
    refine (((i7.add i5).const_mul (-β₁)).sub (i6.const_mul β₂)).congr (ae_of_all _ fun ω => ?_)
    have hu : (headTuple (Θ ω)).2.2.2 - (headTuple (Θ' ω)).2.2.2 = 0 := sub_self _
    simp only [dissipation, diagDiff, GX_one, GZ_one, GU_one, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.adjoint_id, hu, norm_zero, Pi.sub_apply, Pi.add_apply]
    rw [zero_pow two_ne_zero, add_zero]
    rfl
  have hd2 : Integrable (fun ω => dissipation (GX (1 : Matrix (Fin 2) (Fin 2) ℝ)) (GZ 1)
      (GU 1 ν) (min β₁ 1 - c / 2) (min β₂ 1) (diagDiff (transferCoeffs ν c C₁) t (Θ ω) (Θ' ω)
      (lawP2 P Θ) (lawP2 P Θ'))) P := by
    have j1 := integrable_norm_sq_comp hD (k := fun θ : TupleH ν 2 2 1 => θ.1) (by fun_prop) n1
    have j2 := integrable_norm_sq_comp hD (k := fun θ : TupleH ν 2 2 1 => θ.2.1) (by fun_prop) n2
    have j3 := integrable_norm_sq_comp hD (k := fun θ : TupleH ν 2 2 1 => θ.2.2.1) (by fun_prop) n3
    refine (((((j2.add j3).add i4)).const_mul (-(min β₁ 1 - c / 2))).sub
      (j1.const_mul (min β₂ 1))).congr (ae_of_all _ fun ω => ?_)
    simp only [dissipation, diagDiff, GX_one, GZ_one, GU_one, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.adjoint_id, Pi.sub_apply, Pi.add_apply]
    rfl
  refine (integral_mono hI2 (hI1.add hR) fun ω =>
    interiorPairing_transfer_le hc t (Θ ω) (Θ' ω) _ _).trans ?_
  rw [integral_add' hI1 hR]
  refine (add_le_add_left h0 _).trans ?_
  rw [← integral_add' hd1 hR]
  refine integral_mono (hd1.add hR) hd2 fun ω => ?_
  have hu : (headTuple (Θ ω)).2.2.2 - (headTuple (Θ' ω)).2.2.2 = 0 := sub_self _
  simp only [dissipation, diagDiff, GX_one, GZ_one, GU_one, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_id, hu, norm_zero, Pi.sub_apply, Pi.add_apply]
  have h1 : (headTuple (Θ ω)).2.1 - (headTuple (Θ' ω)).2.1 = headX ((Θ ω).2.1 - (Θ' ω).2.1) := rfl
  have h2 : (headTuple (Θ ω)).2.2.1 - (headTuple (Θ' ω)).2.2.1
    = headZ ((Θ ω).2.2.1 - (Θ' ω).2.2.1) := rfl
  have h3 : (headTuple (Θ ω)).1 - (headTuple (Θ' ω)).1 = headX ((Θ ω).1 - (Θ' ω).1) := rfl
  have h4 : (Θ ω - Θ' ω).1 = (Θ ω).1 - (Θ' ω).1 := rfl
  have h5 : (Θ ω - Θ' ω).2.1 = (Θ ω).2.1 - (Θ' ω).2.1 := rfl
  have h6 : (Θ ω - Θ' ω).2.2.1 = (Θ ω).2.2.1 - (Θ' ω).2.2.1 := rfl
  have h7 : (Θ ω - Θ' ω).2.2.2 = (Θ ω).2.2.2 - (Θ' ω).2.2.2 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, norm_sq_eq_headX ((Θ ω).2.1 - (Θ' ω).2.1),
    norm_sq_eq_headX ((Θ ω).1 - (Θ' ω).1), norm_sq_eq_headZ ((Θ ω).2.2.1 - (Θ' ω).2.2.1)]
  set a := ‖headX ((Θ ω).2.1 - (Θ' ω).2.1)‖ ^ 2 with ha
  set b := ‖headZ ((Θ ω).2.2.1 - (Θ' ω).2.2.1)‖ ^ 2 with hb
  set e := ‖headX ((Θ ω).1 - (Θ' ω).1)‖ ^ 2 with he
  set k := ‖(Θ ω).2.2.2 - (Θ' ω).2.2.2‖ ^ 2 with hk
  set y := ((Θ ω).2.1 - (Θ' ω).2.1) 1 ^ 2 with hy
  set z := ((Θ ω).2.2.1 - (Θ' ω).2.2.1) (1, 0) ^ 2 with hz
  set x := ((Θ ω).1 - (Θ' ω).1) 1 ^ 2 with hx
  have p1 : 0 ≤ a := sq_nonneg _
  have p2 : 0 ≤ b := sq_nonneg _
  have p3 : 0 ≤ e := sq_nonneg _
  have p4 : 0 ≤ k := sq_nonneg _
  have p5 : 0 ≤ y := sq_nonneg _
  have p6 : 0 ≤ z := sq_nonneg _
  have p7 : 0 ≤ x := sq_nonneg _
  have m1 := min_le_left β₁ 1
  have m2 := min_le_right β₁ 1
  have m3 := min_le_left β₂ 1
  have m4 := min_le_right β₂ 1
  have q1 := mul_nonneg (sub_nonneg.2 m1) p1
  have q2 := mul_nonneg (sub_nonneg.2 m1) p2
  have q3 := mul_nonneg (sub_nonneg.2 m2) p5
  have q4 := mul_nonneg (sub_nonneg.2 m2) p6
  have q5 := mul_nonneg (sub_nonneg.2 m2) p4
  have q6 := mul_nonneg (sub_nonneg.2 m3) p3
  have q7 := mul_nonneg (sub_nonneg.2 m4) p7
  have r1 := mul_nonneg hc p1
  have r2 := mul_nonneg hc p5
  have r3 := mul_nonneg hc p6
  rw [zero_pow two_ne_zero]
  nlinarith

/-- **The terminal monotonicity condition** of the enlarged system with `G = I₂` and the constant
`min{α, 1}`. -/
theorem terminalMonotone_transfer (hJ : JointBorel T C₁)
    (hLT : TerminalLipschitz ℱ P T L C₁.g)
    (h : TerminalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) α C₁.g) :
    TerminalMonotone ℱ P T (1 : Matrix (Fin 2) (Fin 2) ℝ) (min α 1) (transferCoeffs ν c C₁).g := by
  intro ξ ξ' hξ hξ' hξ2 hξ2'
  have hm := continuous_headX.comp_stronglyMeasurable hξ
  have hm' := continuous_headX.comp_stronglyMeasurable hξ'
  have h0 := h _ _ hm hm' (memLp_headX hξ2) (memLp_headX hξ2')
  have hI := integrable_terminalPairing (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) hJ
    (lipTerminal_iff_terminalLipschitz.mpr hLT) hm hm' (memLp_headX hξ2) (memLp_headX hξ2')
  rw [← lawP2_headX hξ2, ← lawP2_headX hξ2'] at h0 hI
  simp only [GX_one, ContinuousLinearMap.id_apply] at h0 hI ⊢
  have hD : MemLp (fun ω => ξ ω - ξ' ω) 2 P := hξ2.sub hξ2'
  have i1 : Integrable (fun ω => (ξ ω - ξ' ω) 1 ^ 2) P := by
    have hk : MemLp (fun ω => (ξ ω - ξ' ω) 1) 2 P := MemLp.of_le hD
      ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) =>
        x 1).comp_aestronglyMeasurable hD.aestronglyMeasurable)
      (ae_of_all _ fun ω => abs_le_norm_X (ξ ω - ξ' ω) 1)
    simpa only [Real.norm_eq_abs, sq_abs] using hk.integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun ω => ‖headX (ξ ω) - headX (ξ' ω)‖ ^ 2) P :=
    (memLp_headX hD).integrable_norm_pow two_ne_zero
  have e : ∀ ω, inner ℝ ((transferCoeffs ν c C₁).g (ξ ω) (lawP2 P ξ)
        - (transferCoeffs ν c C₁).g (ξ' ω) (lawP2 P ξ')) (ξ ω - ξ' ω)
      = inner ℝ (C₁.g (headX (ξ ω)) (headXP2 (lawP2 P ξ))
          - C₁.g (headX (ξ' ω)) (headXP2 (lawP2 P ξ'))) (headX (ξ ω) - headX (ξ' ω))
        + (ξ ω - ξ' ω) 1 ^ 2 := fun ω => by
    have h1 : ξ ω 1 - ξ' ω 1 = (ξ ω - ξ' ω) 1 := rfl
    simp only [transferCoeffs, snocX_sub, inner_snocX, headX_sub, h1]
    ring
  simp only [e]
  rw [integral_add hI i1]
  refine le_trans ?_ (add_le_add_left h0 _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul α) i1]
  refine integral_mono ((hD.integrable_norm_pow two_ne_zero).const_mul _)
    ((i2.const_mul α).add i1) fun ω => ?_
  rw [norm_sq_eq_headX (ξ ω - ξ' ω), headX_sub]
  have q1 := mul_nonneg (sub_nonneg.2 (min_le_left α 1))
    (sq_nonneg ‖headX (ξ ω) - headX (ξ' ω)‖)
  have q2 := mul_nonneg (sub_nonneg.2 (min_le_right α 1)) (sq_nonneg ((ξ ω - ξ' ω) 1))
  nlinarith

/-- **The constants are admissible** for `0 < c < min{1, β₁}`. -/
theorem constants_transfer (h : Constants 1 1 α β₁ β₂) (hc : c < min 1 β₁) (hc0 : 0 < c) :
    Constants 2 2 (min α 1) (min β₁ 1 - c / 2) (min β₂ 1) := by
  have h1 : 0 ≤ min α 1 := le_min h.α_nonneg zero_le_one
  have h2 : 0 ≤ min β₂ 1 := le_min h.β₂_nonneg zero_le_one
  have h3 : 0 < min β₁ 1 - c / 2 := by
    rw [min_comm] at hc
    linarith
  exact Constants.square h1 h3.le h2 (by linarith) (by linarith)

end Laws

end APosteriori
