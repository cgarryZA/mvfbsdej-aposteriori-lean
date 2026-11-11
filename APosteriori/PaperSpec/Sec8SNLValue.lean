/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkSNLValue

/-!
# §6.2.5 of the a-posteriori paper: the value recursion of the state-nonlinear benchmark

Statement and equation numbers refer to the a-posteriori paper at `aef0a71f`. With independent
`ξ ∼ N(0, 1)` and `K ∼ Poisson(ν(E)τ)`, `H_i(s) = E[v_{i+1}(s + σ₀ √τ ξ + h₀ (K − ν(E)τ))]`
(`snlH σ₀ h₀ τ λ v_{i+1}`, `λ = ν(E)`, over the law `snlNoise` of the pair), and the value
recursion is `v_N = g`, `v_i(x) = H_i(x − τ tanh v_i(x)) + τ f(x)` with `f = g = x + ½ tanh x`
(`snlF`).

## Main definitions

* `APosteriori.PaperSpec.sec8_snl_value` — existence and uniqueness of the value recursion, and
  the properties the induction of §6.2.5 proves at every node.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

/-- §6.2.5, the value recursion ("Then `v_i(x)` is determined by
`v_i(x) = H_i(x − τ tanh v_i(x)) + τ f(x)`. Indeed, suppose inductively that `v_{i+1}` is
continuous, increasing and of at most linear growth, as holds for `v_N = g`. Then `H_i` is finite,
continuous and increasing. For `F_i(x, y) := H_i(x − τ tanh y) + τ f(x) − y`, the map `F_i(x, ·)`
is continuous and strictly decreasing, with `lim_{y→−∞} F_i(x, y) = +∞`,
`lim_{y→+∞} F_i(x, y) = −∞`. Hence it has a unique zero `v_i(x)`, which depends continuously on
`x`. Moreover, if `x₂ > x₁`, then `F_i(x₂, y) > F_i(x₁, y)` for every `y` … its zero satisfies
`v_i(x₂) > v_i(x₁)`. … Thus `v_i` is continuous, increasing and of at most linear growth").
For a number of steps `N`, a step `τ > 0`, floors `σ₀, h₀` and a jump intensity `λ = ν(E) ≥ 0`,
with `H[v](s) = E[v(s + σ₀ √τ ξ + h₀ (K − λτ))]`: there is exactly one family
`v_0, …, v_N : ℝ → ℝ` with `v_N = g` and `v_i(x) = H[v_{i+1}](x − τ tanh v_i(x)) + τ f(x)` for
all `i < N` and `x`; and for that family every `v_i` is continuous, strictly increasing and of at
most linear growth, and for every `i < N` the integrand of `H[v_{i+1}](s)` is integrable at every
`s`, `H[v_{i+1}]` is continuous and increasing, `F_i(x, ·)` is continuous and strictly decreasing
with limits `+∞` at `−∞` and `−∞` at `+∞` for every `x`, and `F_i(x₁, y) < F_i(x₂, y)` for
`x₁ < x₂` and every `y`. -/
def sec8_snl_value : Prop :=
  ∀ (N : ℕ) (τ σ₀ h₀ lam : ℝ), 0 < τ → 0 ≤ lam →
    let H := snlH σ₀ h₀ τ lam
    let Rec := fun v : Fin (N + 1) → ℝ → ℝ => v (Fin.last N) = snlF
      ∧ ∀ (i : Fin N) (x : ℝ),
        v i.castSucc x = H (v i.succ) (x - τ * Real.tanh (v i.castSucc x)) + τ * snlF x
    (∃! v, Rec v)
    ∧ ∀ v, Rec v →
      (∀ i, Continuous (v i) ∧ StrictMono (v i) ∧ ∃ C, ∀ x, |v i x| ≤ C * (1 + |x|))
      ∧ ∀ i : Fin N,
        (∀ s, Integrable
          (fun p : ℝ × ℝ => v i.succ (s + σ₀ * Real.sqrt τ * p.1 + h₀ * (p.2 - lam * τ)))
          (snlNoise (Real.toNNReal (lam * τ))))
        ∧ Continuous (H (v i.succ)) ∧ Monotone (H (v i.succ))
        ∧ (∀ x, let F := fun y => H (v i.succ) (x - τ * Real.tanh y) + τ * snlF x - y
            Continuous F ∧ StrictAnti F ∧ Tendsto F atBot atTop ∧ Tendsto F atTop atBot)
        ∧ ∀ x₁ x₂ y, x₁ < x₂ →
          H (v i.succ) (x₁ - τ * Real.tanh y) + τ * snlF x₁ - y
            < H (v i.succ) (x₂ - τ * Real.tanh y) + τ * snlF x₂ - y

end APosteriori.PaperSpec
