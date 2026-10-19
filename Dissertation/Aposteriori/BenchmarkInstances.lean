/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.Spec.DiscreteTheorems
import Dissertation.Aposteriori.BenchmarkContRate
import Dissertation.Aposteriori.HVecBenchmark
import Dissertation.Aposteriori.HVecEnlTheorems
import Dissertation.Aposteriori.HVecPlugInBridge
import LevyStochCalc.Driver.GaussianInitial

/-!
# Exact discrete solutions of the linear benchmark

The linear benchmark `benchCoeffs` at `n = m = d = 1`, `G = 1`, `β₁ = β₂ = 1`, over a Lévy driver
on some probability space, has exact discrete solutions on fine enough grids.

## Main statements

* `Dissertation.Aposteriori.exists_bench_instance` — with `ν = δ₀`, `ā = c̄ = Ḡ = 1/5`,
  `σ₀ = h₀ = 1/2` and a standard Gaussian initial datum independent of the driver, the benchmark
  satisfies the joint Borel measurability of §2.3, Assumptions 2.2–2.5, and, on every grid of
  `N ≥ N₀` steps, Convention 3.1, and it has an exact discrete solution with that initial value.
* `Dissertation.Aposteriori.exists_scalarBench_solution` — over any σ-finite mark measure on `ℝ`,
  with `ā = 0`, `c̄ = Ḡ = 1/5`, `σ₀ = 1` and any jump floor, the benchmark has an exact discrete
  solution on some grid.
* `Dissertation.Aposteriori.exists_scalarBench_forward` — with `ν = δ₀` and `h₀ = 0`, the candidate
  of that solution satisfies the forward recursion read at its own law flow.
-/

open MeasureTheory ProbabilityTheory Filter Dissertation.WellPosedness.System
  Dissertation.WellPosedness.Spec Dissertation.WellPosedness.Enlarged

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori.Spec LevyStochCalc.Driver

/-- **The linear benchmark with a Gaussian initial datum.** Over a probability space carrying a
Lévy driver with `d = 1` and `ν = δ₀` on `ℝ` (one mark, `ν(E) = 1`) and a standard Gaussian `ξ`
independent of the driver, with `𝒢₀ = σ(ξ)` and `T = 1`: the benchmark at `n = m = 1`, `G = 1`,
`ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2` with the initial datum `X₀ = ξ` of law
`𝒩(0, 1)` satisfies the joint Borel measurability of §2.3 and Assumptions 2.2–2.5 with some
constants `L, α, β₁, β₂`, and there is `N₀` such that on every grid of `N ≥ N₀` steps it satisfies
Convention 3.1 and has an exact discrete solution with initial value `ξ`, which solves the scheme
perturbed by zero data. -/
theorem exists_bench_instance :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)) (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1)
      (L α β₁ β₂ : ℝ) (N₀ : ℕ),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ HasLaw (fun ω => ξ₀ ω 0) (gaussianReal 0 1) P
      ∧ JointBorel 1 C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P 1 C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 L C ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P 1 1 α β₁ β₂ C
      ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < (1 : ℝ) / N), N₀ ≤ N →
        Convention31 (enlJoint 𝒢₀ D h𝒢₀) P 1 N 1 L β₁ β₂ C
        ∧ ∃ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
          Θπ.IsScheme ∧ Θπ.Follows C 1 ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a)
          ∧ Θπ.IsPerturbedScheme HVecPert.zero := by
  obtain ⟨Ω, _, P, _, D, ξ, hξm, hξlaw, hind⟩ :
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) (X₀ : Ω → ℝ),
        Measurable X₀ ∧ HasLaw X₀ (gaussianReal 0 1) P ∧
          Indep (MeasurableSpace.comap X₀ inferInstance) (⨆ t, D.filtration t) P :=
    LevyDriver.exists_gaussianInitial 1 ℝ (Measure.dirac (0 : ℝ)) 0 1
  have h𝒢₀ : MeasurableSpace.comap ξ inferInstance ≤ ‹MeasurableSpace Ω› := hξm.comap_le
  have hξ0 : Measurable[enlJoint (MeasurableSpace.comap ξ inferInstance) D h𝒢₀ 0] ξ :=
    (measurable_iff_comap_le.mpr le_rfl).mono (le_enlJoint_zero
      (𝒢₀ := MeasurableSpace.comap ξ inferInstance) (D := D) (h𝒢₀ := h𝒢₀)) le_rfl
  have hξ2 : MemLp ξ 2 P := by
    have h := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2
    rw [← hξlaw.map_eq] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id hξm.aemeasurable).mp h
  set ξ₀ : Ω → EuclideanSpace ℝ (Fin 1) := fun ω => EuclideanSpace.single 0 (ξ ω) with hξ₀
  have hcoord : ∀ a ω, ξ₀ ω a = ξ ω := fun a ω => by
    fin_cases a
    simp [hξ₀]
  have hI : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1 := by
    rw [Matrix.rank_one, Fintype.card_fin, min_self]
  have hdet : (1 / 5 : ℝ) ^ 2 * (sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2)⁻¹ / 4
      < (1 + 1 / 5) * 1 := by
    rw [sMin_one]
    norm_num
  obtain ⟨hJ, h22b, h23, h25, h31, -, -⟩ := bench_assumptionsB (ν := Measure.dirac (0 : ℝ))
    (ℱ := enlJoint (MeasurableSpace.comap ξ inferInstance) D h𝒢₀) (P := P) (T := 1) (d := 1)
    (G := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (abar := 1 / 5) (cbar := 1 / 5) (Gbar := 1 / 5) (β₁ := 1) (β₂ := 1)
    (σ₀ := EuclideanSpace.single (0, 0) (1 / 2))
    (h₀ := Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
    one_pos hI one_pos zero_le_one (fun h => absurd h (lt_irrefl 1)) (by norm_num) hdet 0
  have h22 : Assumption22 (enlJoint (MeasurableSpace.comap ξ inferInstance) D h𝒢₀) P 1
      (benchCoeffs (Measure.dirac (0 : ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1
      (EuclideanSpace.single (0, 0) (1 / 2))
      (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))) ξ₀ :=
    ⟨stronglyMeasurable_iff_forall_coord.mpr fun a => by simpa only [hcoord] using hξ0,
      memLp_iff_forall_coord.mpr fun a => by simpa only [hcoord] using hξ2, h22b.origin⟩
  have hτ₀ := apostMesh_pos (L := max (benchLip (d := 1) (Measure.dirac (0 : ℝ))
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) 1 1) (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 / 5))) hI one_ne_zero one_ne_zero zero_le_one h25.constants
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (max (benchLip (d := 1) (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5)
      (1 / 5) 1 1) (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5))) 1 1
    (min 1 (benchFloor (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) 1 1))
    (min 1 (benchFloor (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) 1 1)))
  refine ⟨Ω, MeasurableSpace.comap ξ inferInstance, inferInstance, P, inferInstance, D, h𝒢₀, hind,
    ξ₀, _, _, _, _, _, N₀, rfl,
    ?_, hJ, h22, h23, hI, h25, fun N _ hτ hN => ⟨h31 N, ?_⟩⟩
  · simpa only [hcoord] using hξlaw
  have hNpos : (0 : ℝ) < N := one_div_pos.mp hτ
  have hτs := ((one_div_lt hτ₀ hNpos).mp (hN₀.trans_le (by exact_mod_cast hN))).le
  obtain ⟨Θπ, hs, hf, h0, -, -⟩ := wellPosed_two_sided_of_assumptions D h𝒢₀ hind one_pos one_pos
    hτ hJ h22 h23 hI h25 (h31 N) hτs
  exact ⟨Θπ, hs, hf, fun a => Filter.EventuallyEq.of_eq (h0 a), hs.isPerturbedScheme_zero⟩

/-- **The scalar linear benchmark has exact discrete solutions.** Over any σ-finite mark measure
`ν` on `ℝ` and with any jump floor `h₀ ∈ L²(ν)`, some probability space carries a Lévy driver
with intensity `ν`, with `𝒢₀ = ⊥` and `T = 1`, on which, for some number `N` of steps, the linear
benchmark at `n = m = d = 1`, `G = 1`, `ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = 1` has an
exact discrete solution. -/
theorem exists_scalarBench_solution (ν : Measure ℝ) [SigmaFinite ν]
    (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 ν)
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      Θ.IsScheme
      ∧ Θ.Follows (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1
          (EuclideanSpace.single (0, 0) 1) h₀) 1 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 ℝ ν
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  have hI : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1 := by
    rw [Matrix.rank_one, Fintype.card_fin, min_self]
  obtain ⟨hJ, hc, hN⟩ := bench_nodeHyps (ν := ν)
    (ℱ := enlJoint ⊥ D bot_le) (P := P) (T := 1)
    (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (abar := 0) (cbar := 1 / 5) (Gbar := 1 / 5)
    (β₁ := 1) (β₂ := 1) (σ₀ := EuclideanSpace.single (0, 0) 1) (h₀ := h₀) (d := 1) one_pos hI
    one_pos zero_le_one (fun h => absurd h (lt_irrefl 1)) (by norm_num) (by norm_num)
  have hτ₀ := apostMesh_pos (L := max (benchLip (d := 1) ν
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1) (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 / 5))) hI one_ne_zero one_ne_zero zero_le_one hc
  obtain ⟨N, hN'⟩ := exists_nat_gt (1 / apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (max (benchLip (d := 1) ν (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1)
      (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5))) 1 1
    (min 1 (benchFloor (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1))
    (min 1 (benchFloor (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1)))
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hτ₀).trans hN'
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs := ((one_div_lt hτ₀ hNpos).mp hN').le
  obtain ⟨Θ, hs, hf, -, -, -⟩ := HVecTuple.wellPosed_two_sided_levyL2GridDriversEnl ⊥ D bot_le
    hind₀ hτ hI one_ne_zero one_ne_zero hc (hN N) hJ hτs (ξ₀ := fun _ _ => (0 : ℝ))
    (fun _ => memLp_const 0) (fun _ => stronglyMeasurable_const)
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θ, hs, hf⟩

/-- **A forward-propagated candidate of the scalar benchmark.** Over a probability space carrying
a Lévy driver with `d = 1` and `ν = δ₀` on `ℝ`, with `𝒢₀ = ⊥` and `T = 1`, for some number `N` of
steps the candidate of an exact discrete solution of the benchmark of
`exists_scalarBench_solution` at `h₀ = 0` satisfies the forward recursion read at its own law
flow. -/
theorem exists_scalarBench_forward :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θ : HVecCand (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      ∀ (i : Fin N) a, Θ.X a i.succ =ᵐ[P] fun ω => Θ.X a i.castSucc ω
        + 1 / N * Θ.toTuple.evalAtB (benchCoeffs (Measure.dirac (0 : ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) 1)
            0) 1 Θ.toTuple.lawFlow i a ω
        + (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N).incr i
            (Θ.toTuple.evalAtS (benchCoeffs (Measure.dirac (0 : ℝ))
              (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1
              (EuclideanSpace.single (0, 0) 1) 0) 1 Θ.toTuple.lawFlow i a) ω := by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θπ, hs, hf⟩ :=
    exists_scalarBench_solution (Measure.dirac (0 : ℝ)) 0
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θπ.cand,
    fun i a => ?_⟩
  set Cb := benchCoeffs (d := 1) (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5)
    (1 / 5) 1 1 (EuclideanSpace.single (0, 0) 1) 0 with hCb
  have hb : Θπ.cand.toTuple.evalAtB Cb 1 Θπ.cand.toTuple.lawFlow i a = (Θπ.fwd a).b i :=
    (hf.b i a).symm
  have hsv : (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N).incr i
      (Θπ.cand.toTuple.evalAtS Cb 1 Θπ.cand.toTuple.lawFlow i a)
      = ((levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N).step i).incrFun ((Θπ.fwd a).sv i) := by
    have e : Θπ.cand.toTuple.evalAtS Cb 1 Θπ.cand.toTuple.lawFlow i a = (Θπ.fwd a).s i :=
      (hf.s i a).symm
    rw [e]
    exact HGridDrivers.incr_eq _ i ((Θπ.fwd a).memLp_s i) ((Θπ.fwd a).adapted_s i)
  filter_upwards [hs.fwd a i] with ω hω
  rw [hb, hsv]
  change (Θπ.fwd a).X i.succ ω = (Θπ.fwd a).X i.castSucc ω + _ + _
  rw [hω]
  rfl

end Dissertation.Aposteriori
