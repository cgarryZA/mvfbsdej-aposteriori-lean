/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.InventoryRegret
import APosteriori.InventoryConstruction

/-!
# The Euler solution of the particle inventory FBSDE

§6.2.4 of the a-posteriori paper. Let `Θ` be an exact discrete solution of the particle FBSDE
`particleCoeffs` on a grid of step `τ`, and `Pᵢ`, `Πᵢ` the backward recursions of §6.2.4. For
`R > 0`, nonnegative costs and a step with `1 + κτ > 0` and `1 + (κ + ā)τ > 0`, at every node

`Yᵢ = Pᵢ X̃ᵢ + Πᵢ X̄ᵢ 𝟙 = 𝖯ᵢ Xᵢ`, `Zᵢ = σ₀ 𝖯_{i+1}`, `Uᵢ = h₀ 𝖯_{i+1}`, `M ≡ 0`,

with `𝖯ᵢ = Pᵢ I + (Πᵢ − Pᵢ) 𝟙𝟙ᵀ / p`; the jump integrand of the backward coordinate `c` is the
function `(a, e) ↦ h₀ (𝖯_{i+1})_{ca}` of the mark. The proof is a backward induction: given
`Y_{i+1} = 𝖯_{i+1} X_{i+1}`, the forward step writes `Y_{i+1}` as an `ℱᵢ`-measurable variable plus
the increment of `∑ₐ (𝖯_{i+1})_{ca} sₐ`, `sₐ` the forward integrand of the particle `a`; the
uniqueness of the one-step decomposition gives the integrand and no martingale increment, and the
implicit equation `Yᵢ − τ fᵢ = 𝖯_{i+1} (Xᵢ + τ bᵢ)` splits along `v = ṽ + v̄ 𝟙` into the two scalar
recursions. Conversely the printed solution solves the scheme, so it exists for every initial
datum.

## Main definitions

* `ParticleRef.X`, `ParticleRef.Y`, `ParticleRef.tuple` — the printed Euler solution.

## Main statements

* `HVecTuple.evalB_particle`, `HVecTuple.evalF_particle`, `HVecTuple.evalG_particle` — the
  coefficients along a tuple.
* `HVecTuple.Y_ae_eq_particle` — `Yᵢ = Pᵢ X̃ᵢ + Πᵢ X̄ᵢ 𝟙` for every exact solution.
* `HVecTuple.Z_apply_ae_particle`, `HVecTuple.M_ae_eq_zero_particle` — the integrands and the
  martingale.
* `ParticleRef.isScheme_tuple`, `ParticleRef.follows_tuple` — the printed solution is an exact
  discrete solution.
-/

open MeasureTheory Filter WithLp APosteriori.OneStep MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System APosteriori

namespace APosteriori

/-! ### Algebra on `ℝ^p` -/

section Algebra

variable {p : ℕ} [NeZero p]

theorem empMean_affine2 (x y : Fin p → ℝ) (α β γ : ℝ) :
    empMean (fun a => α * y a + β * x a + γ) = α * empMean y + β * empMean x + γ := by
  have h : (fun a => α * y a + β * x a + γ) = α • y + β • x + fun _ => γ := by
    funext a
    simp
  rw [h, empMean_add, empMean_add, empMean_smul, empMean_smul, empMean_const]

omit [NeZero p] in
/-- `∑ₐ (𝖯)_{ca} vₐ = P v_c + (Π − P) v̄` for `𝖯 = P I + (Π − P) 𝟙𝟙ᵀ / p`. -/
theorem sum_pmat_mul (Pc Pm : ℝ) (v : Fin p → ℝ) (c : Fin p) :
    ∑ a, ((if c = a then Pc else 0) + (Pm - Pc) / p) * v a
      = Pc * v c + (Pm - Pc) * empMean v := by
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, empMean, ← Finset.mul_sum]
  ring

/-- **The implicit backward step of the particle FBSDE splits into the two scalar recursions.**
If for every `c`,
`y_c − τ (−κ y_c − ā ȳ + Q (x_c − x̄) + Q̄ x̄) = P' (w_c − w̄) + Π' w̄`,
`w = x + τ (−κ x − ā x̄ 𝟙 − R⁻¹ y)`, and `P, Π` satisfy the cleared recursions
`(1 + κτ + τ P' / R) P = (1 − κτ) P' + τ Q`,
`(1 + (κ + ā)τ + τ Π' / R) Π = (1 − (κ + ā)τ) Π' + τ Q̄` with positive denominators, then
`y_c = P (x_c − x̄) + Π x̄`. -/
theorem particle_backward_solve (κ abar τ R Q Qbar P' Pb' Pi Pbi : ℝ) (hR : R ≠ 0)
    (hd : 0 < 1 + κ * τ + τ * P' / R) (hdb : 0 < 1 + (κ + abar) * τ + τ * Pb' / R)
    (hP : (1 + κ * τ + τ * P' / R) * Pi = (1 - κ * τ) * P' + τ * Q)
    (hPb : (1 + (κ + abar) * τ + τ * Pb' / R) * Pbi = (1 - (κ + abar) * τ) * Pb' + τ * Qbar)
    (x y : Fin p → ℝ)
    (hE : ∀ c, y c - τ * (-(κ * y c) - abar * empMean y + Q * (x c - empMean x) + Qbar * empMean x)
      = P' * ((x c + τ * (-(κ * x c) - abar * empMean x - R⁻¹ * y c))
          - empMean (fun b => x b + τ * (-(κ * x b) - abar * empMean x - R⁻¹ * y b)))
        + Pb' * empMean (fun b => x b + τ * (-(κ * x b) - abar * empMean x - R⁻¹ * y b)))
    (c : Fin p) : y c = Pi * (x c - empMean x) + Pbi * empMean x := by
  have hw : empMean (fun b => x b + τ * (-(κ * x b) - abar * empMean x - R⁻¹ * y b))
      = (1 - (κ + abar) * τ) * empMean x - τ * R⁻¹ * empMean y := by
    have e : (fun b => x b + τ * (-(κ * x b) - abar * empMean x - R⁻¹ * y b))
        = fun b => (-(τ * R⁻¹)) * y b + (1 - κ * τ) * x b + (-(τ * abar * empMean x)) := by
      funext b
      ring
    rw [e, empMean_affine2]
    ring
  have hmean : empMean y - τ * (-(κ * empMean y) - abar * empMean y + Qbar * empMean x)
      = Pb' * ((1 - (κ + abar) * τ) * empMean x - τ * R⁻¹ * empMean y) := by
    have h := congrArg empMean (funext hE)
    have e1 : (fun c => y c - τ * (-(κ * y c) - abar * empMean y + Q * (x c - empMean x)
        + Qbar * empMean x)) = fun c => (1 + τ * κ) * y c + (-(τ * Q)) * x c
          + (τ * abar * empMean y + τ * Q * empMean x - τ * Qbar * empMean x) := by
      funext c
      ring
    have e2 : (fun c => P' * ((x c + τ * (-(κ * x c) - abar * empMean x - R⁻¹ * y c))
        - empMean (fun b => x b + τ * (-(κ * x b) - abar * empMean x - R⁻¹ * y b)))
        + Pb' * empMean (fun b => x b + τ * (-(κ * x b) - abar * empMean x - R⁻¹ * y b)))
        = fun c => (-(P' * τ * R⁻¹)) * y c + (P' * (1 - κ * τ)) * x c
          + (-(P' * τ * abar * empMean x)
            + (Pb' - P') * ((1 - (κ + abar) * τ) * empMean x - τ * R⁻¹ * empMean y)) := by
      funext c
      rw [hw]
      ring
    rw [e1, e2, empMean_affine2, empMean_affine2] at h
    linear_combination h
  have hyb : empMean y = Pbi * empMean x := by
    refine mul_left_cancel₀ hdb.ne' ?_
    rw [← mul_assoc, hPb]
    field_simp at hmean ⊢
    linear_combination hmean
  have hc := hE c
  rw [hw] at hc
  refine mul_left_cancel₀ hd.ne' ?_
  have : (1 + κ * τ + τ * P' / R) * (Pi * (x c - empMean x) + Pbi * empMean x)
      = ((1 - κ * τ) * P' + τ * Q) * (x c - empMean x)
        + (1 + κ * τ + τ * P' / R) * Pbi * empMean x := by
    rw [← hP]
    ring
  rw [this]
  rw [hyb] at hc hmean
  field_simp at hc hmean ⊢
  linear_combination hc - hmean

/-- **The printed Euler solution satisfies the backward step.** For `y = P x̃ + Π x̄ 𝟙`,
`w = x + τ (−κ x − ā x̄ 𝟙 − R⁻¹ y)` and `x' = w + ξ`, under the cleared recursions,
`P' x̃'_c + Π' x̄' = y_c − τ (−κ y_c − ā ȳ + Q x̃_c + Q̄ x̄) + P' ξ_c + (Π' − P') ξ̄`. -/
theorem particle_forward_identity (κ abar τ R Q Qbar P' Pb' Pi Pbi : ℝ)
    (hP : (1 + κ * τ + τ * P' / R) * Pi = (1 - κ * τ) * P' + τ * Q)
    (hPb : (1 + (κ + abar) * τ + τ * Pb' / R) * Pbi = (1 - (κ + abar) * τ) * Pb' + τ * Qbar)
    (x ξ : Fin p → ℝ) (c : Fin p) :
    P' * ((x c + τ * (-(κ * x c) - abar * empMean x - R⁻¹ * (Pi * (x c - empMean x)
          + Pbi * empMean x)) + ξ c)
        - empMean (fun b => x b + τ * (-(κ * x b) - abar * empMean x - R⁻¹ * (Pi * (x b
          - empMean x) + Pbi * empMean x)) + ξ b))
      + Pb' * empMean (fun b => x b + τ * (-(κ * x b) - abar * empMean x - R⁻¹ * (Pi * (x b
          - empMean x) + Pbi * empMean x)) + ξ b)
      = (Pi * (x c - empMean x) + Pbi * empMean x)
        - τ * (-(κ * (Pi * (x c - empMean x) + Pbi * empMean x))
          - abar * empMean (fun b => Pi * (x b - empMean x) + Pbi * empMean x)
          + Q * (x c - empMean x) + Qbar * empMean x)
        + (P' * ξ c + (Pb' - P') * empMean ξ) := by
  have hy : empMean (fun b => Pi * (x b - empMean x) + Pbi * empMean x) = Pbi * empMean x := by
    have e : (fun b => Pi * (x b - empMean x) + Pbi * empMean x)
        = fun b => Pi * x b + 0 * x b + (Pbi * empMean x - Pi * empMean x) := by
      funext b
      ring
    rw [e, empMean_affine2]
    ring
  have hw : empMean (fun b => x b + τ * (-(κ * x b) - abar * empMean x - R⁻¹ * (Pi * (x b
      - empMean x) + Pbi * empMean x)) + ξ b)
      = (1 - (κ + abar) * τ - τ * R⁻¹ * Pbi) * empMean x + empMean ξ := by
    have e : (fun b => x b + τ * (-(κ * x b) - abar * empMean x - R⁻¹ * (Pi * (x b
        - empMean x) + Pbi * empMean x)) + ξ b)
        = (fun b => (1 - κ * τ - τ * R⁻¹ * Pi) * x b + 1 * ξ b
          + (-(τ * abar * empMean x) - τ * R⁻¹ * (Pbi - Pi) * empMean x)) := by
      funext b
      ring
    rw [e, empMean_affine2]
    ring
  rw [hw, hy]
  linear_combination (-(x c - empMean x)) * hP - empMean x * hPb

end Algebra

end APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
  [MeasurableSpace.CountablyGenerated E] {N p : ℕ}
  {D : HGridDrivers μ N (LevyL2Integrand p (particleMarks ν p))} {c : InvData} {T : ℝ}

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Θ : HVecTuple D p p}

/-! ### The coefficients along a tuple -/

/-- The drift of the particle FBSDE along a tuple: `b = −κ Xₐ − ā X̄ − R⁻¹ Yₐ`. -/
theorem evalB_particle (i : Fin N) (a : Fin p) (ω : Ω) :
    Θ.evalB (particleCoeffs ν p c) T i a ω
      = -(c.κ * (Θ.fwd a).X i.castSucc ω) - c.abar * empMean (fun b => (Θ.fwd b).X i.castSucc ω)
        - c.R⁻¹ * (Θ.bwd a).Y i.castSucc ω :=
  rfl

/-- The driver of the particle FBSDE along a tuple:
`f = −κ Y_c − ā Ȳ + Q (X_c − X̄) + Q̄ X̄`. -/
theorem evalF_particle (i : Fin N) (a : Fin p) (ω : Ω) :
    Θ.evalF (particleCoeffs ν p c) T i a ω
      = -(c.κ * (Θ.bwd a).Y i.castSucc ω) - c.abar * empMean (fun b => (Θ.bwd b).Y i.castSucc ω)
        + c.Q * ((Θ.fwd a).X i.castSucc ω - empMean (fun b => (Θ.fwd b).X i.castSucc ω))
        + c.Qbar * empMean (fun b => (Θ.fwd b).X i.castSucc ω) :=
  rfl

omit [MeasurableSpace.CountablyGenerated E] in
/-- The terminal value of the particle FBSDE along a tuple: `g = Q_T (X_c − X̄) + Q̄_T X̄`. -/
theorem evalG_particle (a : Fin p) (ω : Ω) :
    Θ.evalG (particleCoeffs ν p c) a ω
      = c.QT * ((Θ.fwd a).X (Fin.last N) ω - empMean (fun b => (Θ.fwd b).X (Fin.last N) ω))
        + c.QbarT * empMean (fun b => (Θ.fwd b).X (Fin.last N) ω) :=
  rfl

/-- The forward integrand of the particle FBSDE along a tuple is that of the particle. -/
theorem evalS_particle (i : Fin N) (a : Fin p) :
    Θ.evalS (particleCoeffs ν p c) T i a = fun _ => particleIntegrand ν p c a :=
  rfl

/-! ### The affine form -/

omit [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] in
/-- The increment of a finite combination of integrands is the combination of the increments. -/
theorem incrFun_sum_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m m' : MeasurableSpace Ω} {τ : ℝ} (S : L2IncrementStep μ H m m' τ) {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (U : ι → @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) :
    S.incrFun (∑ a, r a • U a) =ᵐ[μ] fun ω => ∑ a, r a * S.incrFun (U a) ω := by
  have h1 := S.coeFn_I_ae_eq_incrFun (∑ a, r a • U a)
  have h2 : (S.I (∑ a, r a • U a) : Ω → ℝ) =ᵐ[μ] fun ω => ∑ a, (S.I (r a • U a) : Ω → ℝ) ω := by
    rw [map_sum]
    exact Lp.coeFn_fun_finsetSum Finset.univ fun a => S.I (r a • U a)
  have h3 : ∀ a, (S.I (r a • U a) : Ω → ℝ) =ᵐ[μ] fun ω => r a * S.incrFun (U a) ω := fun a => by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (r a) (S.I (U a)), S.coeFn_I_ae_eq_incrFun (U a)] with ω h h'
    rw [h, Pi.smul_apply, h', smul_eq_mul]
  filter_upwards [h1, h2, ae_all_iff.2 h3] with ω e1 e2 e3
  rw [← e1, e2]
  exact Finset.sum_congr rfl fun a _ => e3 a

omit [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The one-step decomposition of the particle FBSDE**: if `Y_{i+1} = 𝖯_{i+1} X_{i+1}` on
every coordinate, then on the coordinate `c` the backward state `Y_{i+1}` is the
`ℱᵢ`-measurable `P' (w_c − w̄) + Π' w̄`, `w = Xᵢ + τ bᵢ`, plus the increment of
`∑ₐ (𝖯_{i+1})_{ca} sₐ`. -/
theorem Y_succ_ae_eq_particle_step (hs : Θ.IsScheme) (i : Fin N)
    (H : ∀ᵐ ω ∂μ, ∀ c', (Θ.bwd c').Y i.succ ω = c.Pr D.τ N i.succ * ((Θ.fwd c').X i.succ ω
      - empMean (fun b => (Θ.fwd b).X i.succ ω))
        + c.Pb D.τ N i.succ * empMean (fun b => (Θ.fwd b).X i.succ ω)) (c' : Fin p) :
    (Θ.bwd c').Y i.succ =ᵐ[μ] fun ω =>
      (c.Pr D.τ N i.succ * (((Θ.fwd c').X i.castSucc ω + D.τ * (Θ.fwd c').b i ω)
        - empMean (fun b => (Θ.fwd b).X i.castSucc ω + D.τ * (Θ.fwd b).b i ω))
        + c.Pb D.τ N i.succ * empMean (fun b => (Θ.fwd b).X i.castSucc ω + D.τ * (Θ.fwd b).b i ω))
      + (D.step i).incrFun (∑ a, c.Pmat D.τ N p i.succ c' a • (Θ.fwd a).sv i) ω := by
  filter_upwards [H, ae_all_iff.2 (fun a => (hs.fwd a) i),
    incrFun_sum_smul (D.step i) (fun a => c.Pmat D.τ N p i.succ c' a) (fun a => (Θ.fwd a).sv i)]
    with ω h1 h2 h3
  rw [h1 c', h3]
  simp only [h2]
  set w : Fin p → ℝ := fun b => (Θ.fwd b).X i.castSucc ω + D.τ * (Θ.fwd b).b i ω
  set ξ : Fin p → ℝ := fun b => (D.step i).incrFun ((Θ.fwd b).sv i) ω
  have hm : empMean (fun b => w b + ξ b) = empMean w + empMean ξ := empMean_add w ξ
  have hsum := sum_pmat_mul (c.Pr D.τ N i.succ) (c.Pb D.τ N i.succ) ξ c'
  change c.Pr D.τ N i.succ * ((w c' + ξ c') - empMean (fun b => w b + ξ b))
      + c.Pb D.τ N i.succ * empMean (fun b => w b + ξ b)
    = c.Pr D.τ N i.succ * (w c' - empMean w) + c.Pb D.τ N i.succ * empMean w
      + ∑ a, c.Pmat D.τ N p i.succ c' a * ξ a
  simp only [InvData.Pmat] at hsum ⊢
  rw [hm, hsum]
  ring

omit [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] in
theorem memLp_Y_succ_step (i : Fin N) (c' : Fin p) :
    MemLp (fun ω => c.Pr D.τ N i.succ * (((Θ.fwd c').X i.castSucc ω + D.τ * (Θ.fwd c').b i ω)
        - empMean (fun b => (Θ.fwd b).X i.castSucc ω + D.τ * (Θ.fwd b).b i ω))
        + c.Pb D.τ N i.succ * empMean (fun b => (Θ.fwd b).X i.castSucc ω + D.τ * (Θ.fwd b).b i ω))
      2 μ := by
  have hw : ∀ b, MemLp (fun ω => (Θ.fwd b).X i.castSucc ω + D.τ * (Θ.fwd b).b i ω) 2 μ :=
    fun b => ((Θ.fwd b).memLp_X _).add (((Θ.fwd b).memLp_b i).const_mul _)
  have hm := memLp_empMean (F := fun ω b => (Θ.fwd b).X i.castSucc ω + D.τ * (Θ.fwd b).b i ω) hw
  exact (((hw c').sub hm).const_mul _).add (hm.const_mul _)

omit [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] in
theorem stronglyMeasurable_Y_succ_step (i : Fin N) (c' : Fin p) :
    StronglyMeasurable[D.ℱ i.castSucc]
      (fun ω => c.Pr D.τ N i.succ * (((Θ.fwd c').X i.castSucc ω + D.τ * (Θ.fwd c').b i ω)
        - empMean (fun b => (Θ.fwd b).X i.castSucc ω + D.τ * (Θ.fwd b).b i ω))
        + c.Pb D.τ N i.succ * empMean (fun b => (Θ.fwd b).X i.castSucc ω + D.τ * (Θ.fwd b).b i ω))
      := by
  have hw : ∀ b, StronglyMeasurable[D.ℱ i.castSucc]
      (fun ω => (Θ.fwd b).X i.castSucc ω + D.τ * (Θ.fwd b).b i ω) :=
    fun b => ((Θ.fwd b).adapted_X _).add (((Θ.fwd b).adapted_b i).const_mul _)
  have hm := stronglyMeasurable_empMean
    (F := fun ω b => (Θ.fwd b).X i.castSucc ω + D.τ * (Θ.fwd b).b i ω) hw
  exact (((hw c').sub hm).const_mul _).add (hm.const_mul _)

variable [NeZero p]

/-- **The Euler solution of the particle FBSDE**: for `R > 0`, `Q, Q̄, Q_T, Q̄_T ≥ 0` and a step
with `1 + κτ > 0`, `1 + (κ + ā)τ > 0`, every exact discrete solution has, at every node `k`,
almost surely on every coordinate, `Y_k = P_k (X_k − X̄_k) + Π_k X̄_k`. -/
theorem Y_ae_eq_particle (hR : 0 < c.R) (hQ : 0 ≤ c.Q) (hQbar : 0 ≤ c.Qbar) (hQT : 0 ≤ c.QT)
    (hQbarT : 0 ≤ c.QbarT) (hκ : 0 < 1 + c.κ * D.τ) (hκa : 0 < 1 + (c.κ + c.abar) * D.τ)
    (hs : Θ.IsScheme) (hf : Θ.Follows (particleCoeffs ν p c) T) (k : Fin (N + 1)) :
    ∀ᵐ ω ∂μ, ∀ c', (Θ.bwd c').Y k ω = c.Pr D.τ N k * ((Θ.fwd c').X k ω
      - empMean (fun b => (Θ.fwd b).X k ω))
        + c.Pb D.τ N k * empMean (fun b => (Θ.fwd b).X k ω) := by
  have hτ0 : 0 ≤ D.τ := D.τ_nonneg
  induction k using Fin.reverseInduction with
  | last =>
    filter_upwards [ae_all_iff.2 fun c' => (hs.bwd c').terminal] with ω h c'
    rw [h c', hf.g c', evalG_particle]
    simp only [InvData.Pr, InvData.Pb, invRic_last]
  | cast i ih =>
    have hb : ∀ a, (Θ.fwd a).b i = fun ω => -(c.κ * (Θ.fwd a).X i.castSucc ω)
        - c.abar * empMean (fun b => (Θ.fwd b).X i.castSucc ω) - c.R⁻¹ * (Θ.bwd a).Y i.castSucc ω :=
      fun a => by rw [hf.b i a]; rfl
    have hfd : ∀ a, (Θ.bwd a).f i = fun ω => -(c.κ * (Θ.bwd a).Y i.castSucc ω)
        - c.abar * empMean (fun b => (Θ.bwd b).Y i.castSucc ω)
        + c.Q * ((Θ.fwd a).X i.castSucc ω - empMean (fun b => (Θ.fwd b).X i.castSucc ω))
        + c.Qbar * empMean (fun b => (Θ.fwd b).X i.castSucc ω) :=
      fun a => by rw [hf.f i a]; rfl
    have hA : ∀ c', _ := fun c' => ((Θ.bwd c').dM_ae_eq_zero_of_Y_succ i ((hs.bwd c').backward i)
      (memLp_Y_succ_step (c := c) i c') (stronglyMeasurable_Y_succ_step i c') _
      (Y_succ_ae_eq_particle_step hs i ih c')).2
    have hdP := invRic_mul_denom hR hQ hQT hκ hτ0 i
    have hdPb := invRic_mul_denom hR hQbar hQbarT hκa hτ0 i
    have hP1 := invRic_denom_pos hR hQ hQT hκ hτ0 (N := N) i.succ
    have hPb1 := invRic_denom_pos hR hQbar hQbarT hκa hτ0 (N := N) i.succ
    filter_upwards [ae_all_iff.2 hA] with ω h c'
    refine particle_backward_solve c.κ c.abar D.τ c.R c.Q c.Qbar _ _ _ _ hR.ne' hP1 hPb1 hdP hdPb
      (fun b => (Θ.fwd b).X i.castSucc ω) (fun b => (Θ.bwd b).Y i.castSucc ω) (fun c'' => ?_) c'
    have := h c''
    simp only [hb, hfd] at this
    exact this

/-- **The integrands of the particle FBSDE**: under the hypotheses of `Y_ae_eq_particle`, the
integrand of the backward coordinate `c` at the step `i` is `∑ₐ (𝖯_{i+1})_{ca} sₐ`, `sₐ` the
forward integrand of the particle `a`, almost surely. -/
theorem Z_ae_eq_particle (hR : 0 < c.R) (hQ : 0 ≤ c.Q) (hQbar : 0 ≤ c.Qbar) (hQT : 0 ≤ c.QT)
    (hQbarT : 0 ≤ c.QbarT) (hκ : 0 < 1 + c.κ * D.τ) (hκa : 0 < 1 + (c.κ + c.abar) * D.τ)
    (hs : Θ.IsScheme) (hf : Θ.Follows (particleCoeffs ν p c) T) (i : Fin N) (c' : Fin p) :
    (Θ.bwd c').Z i =ᵐ[μ] fun _ => ∑ a, c.Pmat D.τ N p i.succ c' a • particleIntegrand ν p c a := by
  have hZ := (Θ.bwd c').Zv_eq_of_Y_succ i ((hs.bwd c').backward i)
    (memLp_Y_succ_step (c := c) i c') (stronglyMeasurable_Y_succ_step i c') _
    (Y_succ_ae_eq_particle_step hs i
      (Y_ae_eq_particle hR hQ hQbar hQT hQbarT hκ hκa hs hf i.succ) c')
  have h2 := congrArg Subtype.val hZ
  simp only [HBackwardData.Zv, coe_toLpMeas, Submodule.coe_sum, Submodule.coe_smul] at h2
  have hs' : ∀ a, (Θ.fwd a).s i = fun _ => particleIntegrand ν p c a := fun a => hf.s i a
  filter_upwards [((Θ.bwd c').memLp_Z i).coeFn_toLp, Lp.coeFn_fun_finsetSum Finset.univ
      (fun a => c.Pmat D.τ N p i.succ c' a • ((Θ.fwd a).sv i).1),
    ae_all_iff.2 fun a => Lp.coeFn_smul (c.Pmat D.τ N p i.succ c' a)
      ((Θ.fwd a).sv i).1,
    ae_all_iff.2 fun a => ((Θ.fwd a).memLp_s i).coeFn_toLp] with ω h3 h4 h5 h6
  rw [← h3, h2, h4]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h5 a, Pi.smul_apply]
  simp only [HForwardData.sv, coe_toLpMeas]
  rw [h6 a, hs' a]

omit [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] in
theorem withLp_sum_fst {A B : Type*} [AddCommGroup A] [AddCommGroup B] {ι : Type*}
    (s : Finset ι) (f : ι → WithLp 2 (A × B)) : (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

omit [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] in
theorem withLp_sum_snd {A B : Type*} [AddCommGroup A] [AddCommGroup B] {ι : Type*}
    (s : Finset ι) (f : ι → WithLp 2 (A × B)) : (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

omit [IsProbabilityMeasure μ] [MeasurableSpace.CountablyGenerated E] [NeZero p] in
/-- The combination `∑ₐ rₐ sₐ` of the forward integrands has Brownian part `σ₀ r` and jump part
`(a, e) ↦ h₀ r_a`. -/
theorem sum_smul_particleIntegrand (r : Fin p → ℝ) :
    (∀ j, (∑ a, r a • particleIntegrand ν p c a).fst j = c.σ₀ * r j)
      ∧ ∀ᵐ m ∂(particleMarks ν p), (∑ a, r a • particleIntegrand ν p c a).snd m = c.h₀ * r m.1 := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [withLp_sum_fst]
    simp only [WithLp.smul_fst]
    simp [particleIntegrand_fst, mul_comm]
  · rw [withLp_sum_snd]
    simp only [WithLp.smul_snd, particleIntegrand_snd]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun a => r a • c.h₀ • particleInd ν p a),
      ae_all_iff.2 fun a => Lp.coeFn_smul (r a) (c.h₀ • particleInd ν p a),
      ae_all_iff.2 fun a => Lp.coeFn_smul c.h₀ (particleInd ν p a),
      ae_all_iff.2 fun a => (indicatorConstLp_coeFn (p := 2) (μ := particleMarks ν p)
        (hs := (measurableSet_singleton a).prod MeasurableSet.univ)
        (hμs := measure_ne_top _ _) (c := (1 : ℝ)))] with m h1 h2 h3 h4
    have h4' : ∀ a, ((particleInd ν p a : Lp ℝ 2 (particleMarks ν p)) : Fin p × E → ℝ) m
        = ({a} ×ˢ Set.univ : Set (Fin p × E)).indicator (fun _ => (1 : ℝ)) m := h4
    rw [h1]
    simp only [h2, h3, Pi.smul_apply, smul_eq_mul]
    simp only [h4', Set.indicator, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    rw [Finset.sum_eq_single m.1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
    ring

/-- **The integrands of the particle FBSDE in coordinates**: under the hypotheses of
`Y_ae_eq_particle`, almost surely `Z_{cj,i} = σ₀ (𝖯_{i+1})_{cj}` and
`U_{c,i}(a, e) = h₀ (𝖯_{i+1})_{ca}` for `count ⊗ ν`-almost every mark `(a, e)`. -/
theorem Z_apply_ae_particle (hR : 0 < c.R) (hQ : 0 ≤ c.Q) (hQbar : 0 ≤ c.Qbar) (hQT : 0 ≤ c.QT)
    (hQbarT : 0 ≤ c.QbarT) (hκ : 0 < 1 + c.κ * D.τ) (hκa : 0 < 1 + (c.κ + c.abar) * D.τ)
    (hs : Θ.IsScheme) (hf : Θ.Follows (particleCoeffs ν p c) T) (i : Fin N) (c' : Fin p) :
    ∀ᵐ ω ∂μ, (∀ j, ((Θ.bwd c').Z i ω).fst j = c.σ₀ * c.Pmat D.τ N p i.succ c' j)
      ∧ ∀ᵐ m ∂(particleMarks ν p), ((Θ.bwd c').Z i ω).snd m
        = c.h₀ * c.Pmat D.τ N p i.succ c' m.1 := by
  filter_upwards [Z_ae_eq_particle hR hQ hQbar hQT hQbarT hκ hκa hs hf i c'] with ω hω
  rw [hω]
  exact sum_smul_particleIntegrand _

/-- **The orthogonal martingale of the particle FBSDE vanishes**: under the hypotheses of
`Y_ae_eq_particle`, `M ≡ 0` almost surely, on every coordinate and at every node. -/
theorem M_ae_eq_zero_particle (hR : 0 < c.R) (hQ : 0 ≤ c.Q) (hQbar : 0 ≤ c.Qbar)
    (hQT : 0 ≤ c.QT) (hQbarT : 0 ≤ c.QbarT) (hκ : 0 < 1 + c.κ * D.τ)
    (hκa : 0 < 1 + (c.κ + c.abar) * D.τ) (hs : Θ.IsScheme)
    (hf : Θ.Follows (particleCoeffs ν p c) T) (c' : Fin p) (k : Fin (N + 1)) :
    (Θ.bwd c').M k =ᵐ[μ] 0 := by
  have hΔ : ∀ i : Fin N,
      (fun ω => (Θ.bwd c').M i.succ ω - (Θ.bwd c').M i.castSucc ω) =ᵐ[μ] 0 := fun i =>
    ((Θ.bwd c').dM_ae_eq_zero_of_Y_succ i ((hs.bwd c').backward i)
      (memLp_Y_succ_step (c := c) i c') (stronglyMeasurable_Y_succ_step i c') _
      (Y_succ_ae_eq_particle_step hs i
        (Y_ae_eq_particle hR hQ hQbar hQT hQbarT hκ hκa hs hf i.succ) c')).1
  filter_upwards [(Θ.bwd c').M_zero, ae_all_iff.mpr hΔ] with ω h0 hω
  have e := cum_telescope (fun k => (Θ.bwd c').M k ω) k
  have hz : cum (fun j : Fin N => (Θ.bwd c').M j.succ ω - (Θ.bwd c').M j.castSucc ω) k = 0 := by
    unfold cum
    exact Finset.sum_eq_zero fun j _ => hω _
  rw [hz] at e
  simp only [Pi.zero_apply] at h0 ⊢
  linarith

/-- **Exact solutions of the particle FBSDE are unique**: under the hypotheses of
`Y_ae_eq_particle`, two exact discrete solutions with almost surely equal initial data are almost
surely equal: states, integrands and martingales, at every node. -/
theorem ae_eq_of_particle (hR : 0 < c.R) (hQ : 0 ≤ c.Q) (hQbar : 0 ≤ c.Qbar) (hQT : 0 ≤ c.QT)
    (hQbarT : 0 ≤ c.QbarT) (hκ : 0 < 1 + c.κ * D.τ) (hκa : 0 < 1 + (c.κ + c.abar) * D.τ)
    {Θ' : HVecTuple D p p} (hs : Θ.IsScheme) (hf : Θ.Follows (particleCoeffs ν p c) T)
    (hs' : Θ'.IsScheme) (hf' : Θ'.Follows (particleCoeffs ν p c) T)
    (h0 : ∀ a, (Θ'.fwd a).X 0 =ᵐ[μ] (Θ.fwd a).X 0) :
    (∀ a k, (Θ'.fwd a).X k =ᵐ[μ] (Θ.fwd a).X k)
      ∧ (∀ c' k, (Θ'.bwd c').Y k =ᵐ[μ] (Θ.bwd c').Y k)
      ∧ (∀ c' i, (Θ'.bwd c').Z i =ᵐ[μ] (Θ.bwd c').Z i)
      ∧ ∀ c' k, (Θ'.bwd c').M k =ᵐ[μ] (Θ.bwd c').M k := by
  have hXall : ∀ k, ∀ᵐ ω ∂μ, ∀ a, (Θ'.fwd a).X k ω = (Θ.fwd a).X k ω := by
    intro k
    induction k using Fin.induction with
    | zero => exact ae_all_iff.2 h0
    | succ i ih =>
      have hsv : ∀ a, (Θ'.fwd a).sv i = (Θ.fwd a).sv i := fun a => by
        have hs_eq : (Θ'.fwd a).s i = (Θ.fwd a).s i := by
          rw [hf'.s i a, hf.s i a]
          rfl
        unfold HForwardData.sv
        exact Subtype.ext ((MemLp.toLp_eq_toLp_iff ((Θ'.fwd a).memLp_s i)
          ((Θ.fwd a).memLp_s i)).mpr (EventuallyEq.of_eq hs_eq))
      filter_upwards [ih, Y_ae_eq_particle hR hQ hQbar hQT hQbarT hκ hκa hs' hf' i.castSucc,
        Y_ae_eq_particle hR hQ hQbar hQT hQbarT hκ hκa hs hf i.castSucc,
        ae_all_iff.2 fun a => (hs'.fwd a) i, ae_all_iff.2 fun a => (hs.fwd a) i]
        with ω h1 h2 h3 h4 h5 a
      rw [h4 a, h5 a, hsv a, hf'.b i a, hf.b i a, evalB_particle, evalB_particle, h2 a, h3 a]
      have hx : (fun b => (Θ'.fwd b).X i.castSucc ω) = fun b => (Θ.fwd b).X i.castSucc ω :=
        funext h1
      rw [hx, h1 a]
  have hY : ∀ c' k, (Θ'.bwd c').Y k =ᵐ[μ] (Θ.bwd c').Y k := fun c' k => by
    filter_upwards [hXall k, Y_ae_eq_particle hR hQ hQbar hQT hQbarT hκ hκa hs' hf' k,
      Y_ae_eq_particle hR hQ hQbar hQT hQbarT hκ hκa hs hf k] with ω h1 h2 h3
    rw [h2 c', h3 c', h1 c']
    have hx : (fun b => (Θ'.fwd b).X k ω) = fun b => (Θ.fwd b).X k ω := funext h1
    rw [hx]
  refine ⟨fun a k => ?_, hY, fun c' i => ?_, fun c' k => ?_⟩
  · filter_upwards [hXall k] with ω h
    exact h a
  · filter_upwards [Z_ae_eq_particle hR hQ hQbar hQT hQbarT hκ hκa hs' hf' i c',
      Z_ae_eq_particle hR hQ hQbar hQT hQbarT hκ hκa hs hf i c'] with ω h1 h2
    rw [h1, h2]
  · filter_upwards [M_ae_eq_zero_particle hR hQ hQbar hQT hQbarT hκ hκa hs' hf' c' k,
      M_ae_eq_zero_particle hR hQ hQbar hQT hQbarT hκ hκa hs hf c' k] with ω h1 h2
    rw [h1, h2]

end HVecTuple

/-! ### The printed Euler solution -/

namespace ParticleRef
open MVFBSDEJ APosteriori

variable (D c) (X₀ : Fin p → Ω → ℝ)

/-- The forward state `X₀ = ξ₀`, `X_{i+1} = Xᵢ + τ (−κ Xᵢ − ā X̄ᵢ 𝟙 − R⁻¹ (Pᵢ X̃ᵢ + Πᵢ X̄ᵢ 𝟙)) + ξᵢ`
of the printed Euler solution. -/
noncomputable def X : Fin (N + 1) → Ω → Fin p → ℝ :=
  Fin.induction (fun ω a => X₀ a ω) fun i Xi ω a =>
    Xi ω a + D.τ * (-(c.κ * Xi ω a) - c.abar * empMean (Xi ω)
      - c.R⁻¹ * (c.Pr D.τ N i.castSucc * (Xi ω a - empMean (Xi ω))
        + c.Pb D.τ N i.castSucc * empMean (Xi ω))) + particleNoise D c i ω a

/-- The backward state `Yₖ = P_k X̃_k + Π_k X̄_k 𝟙` of the printed Euler solution. -/
noncomputable def Y (a : Fin p) (k : Fin (N + 1)) (ω : Ω) : ℝ :=
  c.Pr D.τ N k * (X D c X₀ k ω a - empMean (X D c X₀ k ω)) + c.Pb D.τ N k * empMean (X D c X₀ k ω)

variable {D c X₀}

omit [MeasurableSpace.CountablyGenerated E] in
theorem X_zero (ω : Ω) (a : Fin p) : X D c X₀ 0 ω a = X₀ a ω := by
  simp [X]

omit [MeasurableSpace.CountablyGenerated E] in
theorem X_succ (i : Fin N) (ω : Ω) (a : Fin p) :
    X D c X₀ i.succ ω a = X D c X₀ i.castSucc ω a + D.τ * (-(c.κ * X D c X₀ i.castSucc ω a)
      - c.abar * empMean (X D c X₀ i.castSucc ω) - c.R⁻¹ * Y D c X₀ a i.castSucc ω)
      + particleNoise D c i ω a := by
  simp only [X, Y, Fin.induction_succ]

omit [MeasurableSpace.CountablyGenerated E] in
theorem memLp_X (hX₀ : ∀ a, MemLp (X₀ a) 2 μ) (k : Fin (N + 1)) (a : Fin p) :
    MemLp (fun ω => X D c X₀ k ω a) 2 μ := by
  induction k using Fin.induction generalizing a with
  | zero => simp only [X_zero]; exact hX₀ a
  | succ i ih =>
    simp only [X_succ, Y]
    have hm := memLp_empMean ih
    exact ((ih a).add (((((ih a).const_mul _).neg.sub (hm.const_mul _)).sub
      (((((ih a).sub hm).const_mul _).add (hm.const_mul _)).const_mul _)).const_mul _)).add
      ((D.step i).memLp_incrFun _)

omit [MeasurableSpace.CountablyGenerated E] in
theorem stronglyMeasurable_X (hX₀ : ∀ a, StronglyMeasurable[D.ℱ 0] (X₀ a)) (k : Fin (N + 1))
    (a : Fin p) : StronglyMeasurable[D.ℱ k] fun ω => X D c X₀ k ω a := by
  induction k using Fin.induction generalizing a with
  | zero => simp only [X_zero]; exact hX₀ a
  | succ i ih =>
    simp only [X_succ, Y]
    have hle := D.mono (Fin.castSucc_lt_succ (i := i)).le
    have ih' : ∀ a, StronglyMeasurable[D.ℱ i.succ] fun ω => X D c X₀ i.castSucc ω a :=
      fun a => (ih a).mono hle
    have hm := stronglyMeasurable_empMean ih'
    exact ((ih' a).add (((((ih' a).const_mul _).neg.sub (hm.const_mul _)).sub
      (((((ih' a).sub hm).const_mul _).add (hm.const_mul _)).const_mul _)).const_mul _)).add
      ((D.step i).stronglyMeasurable_incrFun _)

omit [MeasurableSpace.CountablyGenerated E] in
theorem memLp_Y (hX₀ : ∀ a, MemLp (X₀ a) 2 μ) (a : Fin p) (k : Fin (N + 1)) :
    MemLp (Y D c X₀ a k) 2 μ :=
  ((((memLp_X hX₀ k a).sub (memLp_empMean (memLp_X hX₀ k))).const_mul _).add
    ((memLp_empMean (memLp_X hX₀ k)).const_mul _))

omit [MeasurableSpace.CountablyGenerated E] in
theorem stronglyMeasurable_Y (hX₀ : ∀ a, StronglyMeasurable[D.ℱ 0] (X₀ a)) (a : Fin p)
    (k : Fin (N + 1)) : StronglyMeasurable[D.ℱ k] (Y D c X₀ a k) :=
  ((((stronglyMeasurable_X hX₀ k a).sub
    (stronglyMeasurable_empMean (stronglyMeasurable_X hX₀ k))).const_mul _).add
    ((stronglyMeasurable_empMean (stronglyMeasurable_X hX₀ k)).const_mul _))

variable (D c X₀) in
/-- The forward half of the particle `a` of the printed Euler solution. -/
noncomputable def fwd (hX₀ : ∀ a, MemLp (X₀ a) 2 μ)
    (hX₀m : ∀ a, StronglyMeasurable[D.ℱ 0] (X₀ a)) (a : Fin p) : HForwardData D where
  X k ω := X D c X₀ k ω a
  b i ω := -(c.κ * X D c X₀ i.castSucc ω a) - c.abar * empMean (X D c X₀ i.castSucc ω)
    - c.R⁻¹ * Y D c X₀ a i.castSucc ω
  s _ _ := particleIntegrand ν p c a
  memLp_X k := memLp_X hX₀ k a
  adapted_X k := stronglyMeasurable_X hX₀m k a
  memLp_b _ := ((((memLp_X hX₀ _ a).const_mul _).neg.sub
    ((memLp_empMean (memLp_X hX₀ _)).const_mul _)).sub ((memLp_Y hX₀ a _).const_mul _))
  adapted_b _ := ((((stronglyMeasurable_X hX₀m _ a).const_mul _).neg.sub
    ((stronglyMeasurable_empMean (stronglyMeasurable_X hX₀m _)).const_mul _)).sub
    ((stronglyMeasurable_Y hX₀m a _).const_mul _))
  memLp_s _ := memLp_const _
  adapted_s _ := stronglyMeasurable_const

variable (D c X₀) in
/-- The backward half of the coordinate `c'` of the printed Euler solution:
`Zᵢ = ∑ₐ (𝖯_{i+1})_{c'a} sₐ`, `M = 0`, the driver and the terminal value along the state. -/
noncomputable def bwd (hX₀ : ∀ a, MemLp (X₀ a) 2 μ)
    (hX₀m : ∀ a, StronglyMeasurable[D.ℱ 0] (X₀ a)) (c' : Fin p) : HBackwardData D where
  Y := Y D c X₀ c'
  Z i _ := ∑ a, c.Pmat D.τ N p i.succ c' a • particleIntegrand ν p c a
  M _ _ := 0
  f i ω := -(c.κ * Y D c X₀ c' i.castSucc ω) - c.abar * empMean (fun b => Y D c X₀ b i.castSucc ω)
    + c.Q * (X D c X₀ i.castSucc ω c' - empMean (X D c X₀ i.castSucc ω))
    + c.Qbar * empMean (X D c X₀ i.castSucc ω)
  g ω := c.QT * (X D c X₀ (Fin.last N) ω c' - empMean (X D c X₀ (Fin.last N) ω))
    + c.QbarT * empMean (X D c X₀ (Fin.last N) ω)
  memLp_Y := memLp_Y hX₀ c'
  adapted_Y := stronglyMeasurable_Y hX₀m c'
  memLp_Z _ := memLp_const _
  adapted_Z _ := stronglyMeasurable_const
  memLp_M _ := memLp_const 0
  adapted_M _ := stronglyMeasurable_const
  memLp_f i := (((((memLp_Y hX₀ c' _).const_mul _).neg.sub
    ((memLp_empMean (F := fun ω b => Y D c X₀ b i.castSucc ω) fun b => memLp_Y hX₀ b _).const_mul
      _)).add (((memLp_X hX₀ _ c').sub (memLp_empMean (memLp_X hX₀ _))).const_mul _)).add
    ((memLp_empMean (memLp_X hX₀ _)).const_mul _))
  adapted_f i := (((((stronglyMeasurable_Y hX₀m c' _).const_mul _).neg.sub
    ((stronglyMeasurable_empMean (F := fun ω b => Y D c X₀ b i.castSucc ω)
      fun b => stronglyMeasurable_Y hX₀m b _).const_mul _)).add
    (((stronglyMeasurable_X hX₀m _ c').sub
      (stronglyMeasurable_empMean (stronglyMeasurable_X hX₀m _))).const_mul _)).add
    ((stronglyMeasurable_empMean (stronglyMeasurable_X hX₀m _)).const_mul _))
  memLp_g := (((memLp_X hX₀ _ c').sub (memLp_empMean (memLp_X hX₀ _))).const_mul _).add
    ((memLp_empMean (memLp_X hX₀ _)).const_mul _)
  adapted_g := (((stronglyMeasurable_X hX₀m _ c').sub
    (stronglyMeasurable_empMean (stronglyMeasurable_X hX₀m _))).const_mul _).add
    ((stronglyMeasurable_empMean (stronglyMeasurable_X hX₀m _)).const_mul _)
  M_zero := ae_of_all _ fun _ => rfl
  M_mart i := by
    rw [show (fun _ : Ω => (0 : ℝ) - 0) = 0 from funext fun _ => sub_self 0, condExp_zero]
  M_orth i U := by simp

variable (D c X₀) in
/-- **The printed Euler solution of the particle FBSDE** as a vector tuple. -/
noncomputable def tuple (hX₀ : ∀ a, MemLp (X₀ a) 2 μ)
    (hX₀m : ∀ a, StronglyMeasurable[D.ℱ 0] (X₀ a)) : HVecTuple D p p where
  fwd := fwd D c X₀ hX₀ hX₀m
  bwd := bwd D c X₀ hX₀ hX₀m

omit [MeasurableSpace.CountablyGenerated E] in
theorem tuple_fwd_X_zero (hX₀ : ∀ a, MemLp (X₀ a) 2 μ)
    (hX₀m : ∀ a, StronglyMeasurable[D.ℱ 0] (X₀ a)) (a : Fin p) :
    ((tuple D c X₀ hX₀ hX₀m).fwd a).X 0 = X₀ a :=
  funext fun ω => X_zero (D := D) (c := c) ω a

omit [MeasurableSpace.CountablyGenerated E] in
/-- **The printed Euler solution solves the scheme**, for `R > 0`, nonnegative costs,
`1 + κτ > 0` and `1 + (κ + ā)τ > 0`. -/
theorem isScheme_tuple [NeZero p] (hR : 0 < c.R) (hQ : 0 ≤ c.Q) (hQbar : 0 ≤ c.Qbar)
    (hQT : 0 ≤ c.QT) (hQbarT : 0 ≤ c.QbarT) (hκ : 0 < 1 + c.κ * D.τ)
    (hκa : 0 < 1 + (c.κ + c.abar) * D.τ) (hX₀ : ∀ a, MemLp (X₀ a) 2 μ)
    (hX₀m : ∀ a, StronglyMeasurable[D.ℱ 0] (X₀ a)) : (tuple D c X₀ hX₀ hX₀m).IsScheme where
  fwd a i := Eventually.of_forall fun ω => X_succ i ω a
  bwd c' := by
    have hτ0 : 0 ≤ D.τ := D.τ_nonneg
    refine ⟨fun i => ?_, Eventually.of_forall fun ω => ?_⟩
    · set U : Fin p → lpMeas (LevyL2Integrand p (particleMarks ν p)) ℝ (D.ℱ i.castSucc) 2 μ :=
        fun a => toLpMeas (D.ℱ i.castSucc) (memLp_const (particleIntegrand ν p c a))
          stronglyMeasurable_const
      have hZv : ((tuple D c X₀ hX₀ hX₀m).bwd c').Zv i
          = ∑ a, c.Pmat D.τ N p i.succ c' a • U a := by
        refine Subtype.ext (Lp.ext ?_)
        simp only [HBackwardData.Zv, coe_toLpMeas, Submodule.coe_sum, Submodule.coe_smul, U]
        filter_upwards [(((tuple D c X₀ hX₀ hX₀m).bwd c').memLp_Z i).coeFn_toLp,
          Lp.coeFn_fun_finsetSum Finset.univ (fun a => c.Pmat D.τ N p i.succ c' a
            • (memLp_const (μ := μ) (particleIntegrand ν p c a)).toLp _),
          ae_all_iff.2 fun a => Lp.coeFn_smul (c.Pmat D.τ N p i.succ c' a)
            ((memLp_const (μ := μ) (particleIntegrand ν p c a)).toLp _),
          ae_all_iff.2 fun a => (memLp_const (μ := μ) (particleIntegrand ν p c a)).coeFn_toLp]
          with ω h1 h2 h3 h4
        rw [h1, h2]
        change (∑ a, c.Pmat D.τ N p i.succ c' a • particleIntegrand ν p c a) = _
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [h3 a, Pi.smul_apply, h4 a]
      have hdP := invRic_mul_denom hR hQ hQT hκ hτ0 i
      have hdPb := invRic_mul_denom hR hQbar hQbarT hκa hτ0 i
      filter_upwards [HVecTuple.incrFun_sum_smul (D.step i) (fun a => c.Pmat D.τ N p i.succ c' a) U]
        with ω h
      rw [hZv, h]
      have hU : ∀ a, (D.step i).incrFun (U a) ω = particleNoise D c i ω a := fun a => rfl
      simp only [hU]
      have hsum := sum_pmat_mul (c.Pr D.τ N i.succ) (c.Pb D.τ N i.succ)
        (fun a => particleNoise D c i ω a) c'
      simp only [InvData.Pmat] at hsum ⊢
      change Y D c X₀ c' i.succ ω = Y D c X₀ c' i.castSucc ω - D.τ * _ + _ + (0 - 0)
      rw [hsum]
      have hid := particle_forward_identity c.κ c.abar D.τ c.R c.Q c.Qbar (c.Pr D.τ N i.succ)
        (c.Pb D.τ N i.succ) (c.Pr D.τ N i.castSucc) (c.Pb D.τ N i.castSucc) hdP hdPb
        (X D c X₀ i.castSucc ω) (fun a => particleNoise D c i ω a) c'
      have hXs : X D c X₀ i.succ ω = fun b => X D c X₀ i.castSucc ω b
          + D.τ * (-(c.κ * X D c X₀ i.castSucc ω b) - c.abar * empMean (X D c X₀ i.castSucc ω)
            - c.R⁻¹ * (c.Pr D.τ N i.castSucc * (X D c X₀ i.castSucc ω b
              - empMean (X D c X₀ i.castSucc ω)) + c.Pb D.τ N i.castSucc
                * empMean (X D c X₀ i.castSucc ω))) + particleNoise D c i ω b :=
        funext fun b => X_succ i ω b
      simp only [tuple, bwd, Y, hXs]
      rw [hid]
      ring
    · change Y D c X₀ c' (Fin.last N) ω = _
      simp only [Y, InvData.Pr, InvData.Pb, invRic_last]
      rfl

/-- **The printed Euler solution follows the particle FBSDE.** -/
theorem follows_tuple (hX₀ : ∀ a, MemLp (X₀ a) 2 μ)
    (hX₀m : ∀ a, StronglyMeasurable[D.ℱ 0] (X₀ a)) :
    (tuple D c X₀ hX₀ hX₀m).Follows (particleCoeffs ν p c) T where
  b _ _ := rfl
  s _ _ := rfl
  f _ _ := rfl
  g _ := rfl

end ParticleRef

end APosteriori.CoupledFBSDEJ
