/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.TupleCoords
import APosteriori.Grid
import MVFBSDEJ.WellPosedness.System.Coefficients
import MVFBSDEJ.WellPosedness.Examples.MeanField

/-!
# Monte Carlo estimates of the estimator and of the true error on shared paths

The expectations in `Eπ` and `Dπ` are estimated by Monte Carlo over `P` sample paths on the
uniform grid of `N` steps of size `τ = T / N`. On each path `p` a candidate has forward and
backward states `X_{p,k}`, `Y_{p,k}` at the nodes, the integrand `(Z_{p,c·,i}, U_{p,c,i}) ∈
ℝᵈ ⊕₂ L²(ν)` of each backward coordinate at each step and an orthogonal martingale `M_{p,k}`.
The paths carry realised increments `w ↦ I_{p,i} w` of the driver over each step, linear in the
integrand `w` (for `w = (z, u)`, `z · ΔW_{p,i} + ∫_E u dΔÑ_{p,i}`), shared by all candidates
scored on these paths. With the path average `(1/P) ∑_p` in place of each expectation, the
estimate of the true error (1.2) of a candidate against a second one is

`D̂π = maxₖ (1/P) ∑_p |δX_{p,k}|² + maxₖ (1/P) ∑_p |δY_{p,k}|²
  + ∑ᵢ τ (1/P) ∑_p ∑_c ‖δ(Z, U)_{p,c,i}‖² + (1/P) ∑_p |δM_{p,N}|²`,

and the estimate of the estimator of Definition 3.7 with the coefficients read at law inputs
`ϱᵢ` and `ρ` is

`Ê = (1/P) ∑_p |X_{p,0} − ξ_{p,0}|² + (1/P) ∑_p |Y_{p,N} − g(X_{p,N}, ρ)|²
  + maxᵢ (1/P) ∑_p |Cˣ_{p,i}|² + maxᵢ (1/P) ∑_p |Cʸ_{p,i}|²`,

`Cˣ_{p,i} = X_{p,i+1} − X_{p,0} − ∑_{j ≤ i} (b(t_j, Θ_{p,j}, ϱ_j) τ + I_{p,j} (σ, h)(t_j, Θ_{p,j}, ϱ_j))`,
`Cʸ_{p,i} = Y_{p,i+1} − Y_{p,0} + ∑_{j ≤ i} (f(t_j, Θ_{p,j}, ϱ_j) τ − I_{p,j} (Z_{p,j}, U_{p,j}))
  − M_{p,i+1}`.

Under the control-variate law convention of §6.1.1, for coefficients whose law dependence is
through the mean, the coefficients along a candidate `Θ` are read at the exact mean `m^π` of the
unperturbed benchmark plus the sampled change in mean that `Θ` produces against the exact tuple
`Θ^π` on the same paths, `m̂ᵢ = m^π_i + (1/P) ∑_p (Θ_{p,i} − Θ^π_{p,i})`, as the Dirac law at
`m̂ᵢ`; the terminal datum is read at the Dirac law at `m^π_N + (1/P) ∑_p (X_{p,N} − X^π_{p,N})`.

## Main definitions

* `PathCand` — the values of a candidate on `P` sample paths.
* `PathCand.nodeState`, `PathCand.xAt` — the node state `Θ_{p,i} ∈ H` and the forward state
  `X_{p,k} ∈ ℝⁿ` on a path.
* `PathCand.resX`, `PathCand.resY` — the cumulative residual paths read at law inputs.
* `PathCand.estimate` — the Monte Carlo estimate of the estimator read at law inputs.
* `PathCand.trueError` — the Monte Carlo estimate of the true error `D̂π`.
* `PathCand.cvMean`, `PathCand.cvMeanT`, `PathCand.cvEstimate` — the control-variate means and
  the estimate `Êπ` of the estimator under the control-variate law convention.
* `PathCand.SolvesAt` — the values on the paths solve the discrete scheme with the realised
  increments at given law inputs.
-/

open MeasureTheory WithLp MVFBSDEJ.Law MVFBSDEJ.WellPosedness.System

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {P N n m d : ℕ}

/-- The points of the tuple space are measurable, so the Dirac mass at a point is a law of
`P₂(H)`. -/
instance instMeasurableSingletonClassTupleH : MeasurableSingletonClass (TupleH ν n m d) :=
  inferInstance

variable (ν P N n m d) in
/-- **The values of a candidate on `P` sample paths** with `n` forward and `m` backward
coordinates on `N` steps: on each path, the forward and backward states at the nodes, the
integrand `(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν)` of each backward coordinate at each step and the
orthogonal martingale of each backward coordinate at the nodes. -/
structure PathCand where
  /-- The forward states `X_{p,a,k}`. -/
  X : Fin P → Fin n → Fin (N + 1) → ℝ
  /-- The backward states `Y_{p,c,k}`. -/
  Y : Fin P → Fin m → Fin (N + 1) → ℝ
  /-- The integrands `(Z_{p,c·,i}, U_{p,c,i})`. -/
  Z : Fin P → Fin m → Fin N → WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)
  /-- The orthogonal martingales `M_{p,c,k}`. -/
  M : Fin P → Fin m → Fin (N + 1) → ℝ

namespace PathCand
open MVFBSDEJ APosteriori

variable (Θ : PathCand ν P N n m d)

/-- The forward state `X_{p,k} ∈ ℝⁿ` on the path `p` at the node `k`. -/
def xAt (p : Fin P) (k : Fin (N + 1)) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun a => Θ.X p a k

/-- The node state `Θ_{p,i} = (Xᵢ, Yᵢ, Zᵢ, Uᵢ) ∈ H` on the path `p` at the node `i`. -/
noncomputable def nodeState (p : Fin P) (i : Fin N) : TupleH ν n m d :=
  (Θ.xAt p i.castSucc, toLp 2 fun c => Θ.Y p c i.castSucc,
    ((integrandCoordEquiv ν (Fin m) (Fin d)).symm (toLp 2 fun c => Θ.Z p c i)).fst,
    ((integrandCoordEquiv ν (Fin m) (Fin d)).symm (toLp 2 fun c => Θ.Z p c i)).snd)

variable (C : Coeffs ν n m d) (T : ℝ)

/-- The forward integrand `(σ_{a·}, h_a)(tᵢ, Θ_{p,i}, ϱᵢ) ∈ ℝᵈ ⊕₂ L²(ν)` on the path `p`, read at
the law `ϱᵢ`. -/
noncomputable def fwdIntegrand (ϱ : Fin N → P2 (TupleH ν n m d)) (p : Fin P) (i : Fin N)
    (a : Fin n) : WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν) :=
  integrandCoordEquiv ν (Fin n) (Fin d)
    (toLp 2 (C.σ (gridPt T N i) (Θ.nodeState p i) (ϱ i),
      C.h (gridPt T N i) (Θ.nodeState p i) (ϱ i))) a

variable (incr : Fin P → Fin N → WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν) →ₗ[ℝ] ℝ)

/-- **The cumulative forward residual path on the path `p`** read at the law inputs `ϱ`, with the
realised increments `I_{p,j}`:
`Cˣ_{p,i} = X_{p,i+1} − X_{p,0} − ∑_{j ≤ i} (b(t_j, Θ_{p,j}, ϱ_j) τ + I_{p,j} (σ, h)(t_j, Θ_{p,j}, ϱ_j))`,
`τ = T / N`. -/
noncomputable def resX (ϱ : Fin N → P2 (TupleH ν n m d)) (p : Fin P) (i : Fin N) (a : Fin n) :
    ℝ :=
  Θ.X p a i.succ - Θ.X p a 0
    - ∑ j ∈ Finset.Iic i, (T / N * C.b (gridPt T N j) (Θ.nodeState p j) (ϱ j) a
      + incr p j (Θ.fwdIntegrand C T ϱ p j a))

/-- **The cumulative backward residual path on the path `p`** read at the law inputs `ϱ`, with
the realised increments `I_{p,j}`:
`Cʸ_{p,i} = Y_{p,i+1} − Y_{p,0} + ∑_{j ≤ i} (f(t_j, Θ_{p,j}, ϱ_j) τ − I_{p,j} (Z_{p,j}, U_{p,j}))
  − M_{p,i+1}`, `τ = T / N`. -/
noncomputable def resY (ϱ : Fin N → P2 (TupleH ν n m d)) (p : Fin P) (i : Fin N) (c : Fin m) :
    ℝ :=
  Θ.Y p c i.succ - Θ.Y p c 0
    + ∑ j ∈ Finset.Iic i, (T / N * C.f (gridPt T N j) (Θ.nodeState p j) (ϱ j) c
      - incr p j (Θ.Z p c j))
    - Θ.M p c i.succ

/-- **The Monte Carlo estimate of the estimator** of Definition 3.7 on the paths, read at the law
inputs `ϱ` and `ρ`, with the initial data `ξ_{p,0}`:
`(1/P) ∑_p |X_{p,0} − ξ_{p,0}|² + (1/P) ∑_p |Y_{p,N} − g(X_{p,N}, ρ)|²
  + maxᵢ (1/P) ∑_p |Cˣ_{p,i}|² + maxᵢ (1/P) ∑_p |Cʸ_{p,i}|²`. -/
noncomputable def estimate [NeZero N] (ξ₀ : Fin P → Fin n → ℝ)
    (ϱ : Fin N → P2 (TupleH ν n m d)) (ρ : P2 (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (P : ℝ)⁻¹ * ∑ p, ∑ a, (Θ.X p a 0 - ξ₀ p a) ^ 2
    + (P : ℝ)⁻¹ * ∑ p, ∑ c, (Θ.Y p c (Fin.last N) - C.g (Θ.xAt p (Fin.last N)) ρ c) ^ 2
    + Finset.univ.sup' Finset.univ_nonempty
      (fun i => (P : ℝ)⁻¹ * ∑ p, ∑ a, Θ.resX C T incr ϱ p i a ^ 2)
    + Finset.univ.sup' Finset.univ_nonempty
      (fun i => (P : ℝ)⁻¹ * ∑ p, ∑ c, Θ.resY C T incr ϱ p i c ^ 2)

/-- **The Monte Carlo estimate of the true error** (1.2) of a candidate `Θ` against `Θ'` on the
paths, with the step `τ`:
`D̂π = maxₖ (1/P) ∑_p |δX_{p,k}|² + maxₖ (1/P) ∑_p |δY_{p,k}|²
  + ∑ᵢ τ (1/P) ∑_p ∑_c ‖δ(Z, U)_{p,c,i}‖² + (1/P) ∑_p |δM_{p,N}|²`, each squared Euclidean norm
the sum over the coordinates. -/
noncomputable def trueError (Θ' : PathCand ν P N n m d) (τ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
      (fun k => (P : ℝ)⁻¹ * ∑ p, ∑ a, (Θ.X p a k - Θ'.X p a k) ^ 2)
    + Finset.univ.sup' Finset.univ_nonempty
      (fun k => (P : ℝ)⁻¹ * ∑ p, ∑ c, (Θ.Y p c k - Θ'.Y p c k) ^ 2)
    + ∑ i, τ * ((P : ℝ)⁻¹ * ∑ p, ∑ c, ‖Θ.Z p c i - Θ'.Z p c i‖ ^ 2)
    + (P : ℝ)⁻¹ * ∑ p, ∑ c, (Θ.M p c (Fin.last N) - Θ'.M p c (Fin.last N)) ^ 2

/-- **The control-variate mean** of a candidate `Θ` at the node `i`: the exact mean `m^π_i` of the
unperturbed benchmark plus the sampled change in mean `(1/P) ∑_p (Θ_{p,i} − Θ^π_{p,i})` of `Θ`
against the exact tuple `Θ^π` on the same paths. -/
noncomputable def cvMean (Θπ : PathCand ν P N n m d) (mπ : Fin N → TupleH ν n m d)
    (i : Fin N) : TupleH ν n m d :=
  mπ i + (P : ℝ)⁻¹ • ∑ p, (Θ.nodeState p i - Θπ.nodeState p i)

/-- **The terminal control-variate mean** of a candidate `Θ`: the exact terminal state mean
`m^π_N` plus the sampled change in mean `(1/P) ∑_p (X_{p,N} − X^π_{p,N})`. -/
noncomputable def cvMeanT (Θπ : PathCand ν P N n m d) (mπT : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  mπT + (P : ℝ)⁻¹ • ∑ p, (Θ.xAt p (Fin.last N) - Θπ.xAt p (Fin.last N))

/-- **The Monte Carlo estimate `Êπ` under the control-variate law convention**: the estimate of
the estimator with the interior coefficients read at the Dirac laws of the control-variate means
`m̂ᵢ` and the terminal datum at the Dirac law of the terminal control-variate mean. -/
noncomputable def cvEstimate [NeZero N] (Θπ : PathCand ν P N n m d) (ξ₀ : Fin P → Fin n → ℝ)
    (mπ : Fin N → TupleH ν n m d) (mπT : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Θ.estimate C T incr ξ₀ (fun i => P2.dirac (Θ.cvMean Θπ mπ i))
    (P2.dirac (Θ.cvMeanT Θπ mπT))

/-- **The values on the paths solve the discrete scheme** with the realised increments `I_{p,i}`,
the coefficients read at the law inputs `ϱ` and `ρ`, and the initial data `ξ_{p,0}`, `τ = T / N`:
`X_{p,0} = ξ_{p,0}`, `X_{p,i+1} = X_{p,i} + b(tᵢ, Θ_{p,i}, ϱᵢ) τ + I_{p,i} (σ, h)(tᵢ, Θ_{p,i}, ϱᵢ)`,
`Y_{p,i+1} = Y_{p,i} − f(tᵢ, Θ_{p,i}, ϱᵢ) τ + I_{p,i} (Z_{p,i}, U_{p,i}) + M_{p,i+1} − M_{p,i}`,
`Y_{p,N} = g(X_{p,N}, ρ)` and `M_{p,0} = 0`. -/
structure SolvesAt (ξ₀ : Fin P → Fin n → ℝ) (ϱ : Fin N → P2 (TupleH ν n m d))
    (ρ : P2 (EuclideanSpace ℝ (Fin n))) : Prop where
  initial : ∀ p a, Θ.X p a 0 = ξ₀ p a
  forward : ∀ p a (i : Fin N), Θ.X p a i.succ = Θ.X p a i.castSucc
    + T / N * C.b (gridPt T N i) (Θ.nodeState p i) (ϱ i) a
    + incr p i (Θ.fwdIntegrand C T ϱ p i a)
  backward : ∀ p c (i : Fin N), Θ.Y p c i.succ = Θ.Y p c i.castSucc
    - T / N * C.f (gridPt T N i) (Θ.nodeState p i) (ϱ i) c + incr p i (Θ.Z p c i)
    + (Θ.M p c i.succ - Θ.M p c i.castSucc)
  terminal : ∀ p c, Θ.Y p c (Fin.last N) = C.g (Θ.xAt p (Fin.last N)) ρ c
  martingale_zero : ∀ p c, Θ.M p c 0 = 0

end PathCand

end APosteriori
