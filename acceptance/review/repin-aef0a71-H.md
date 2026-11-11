# Readings by the author of the statements of the state-nonlinear benchmark at `aef0a71f` (§6.2.5)

Each entry reads the manuscript passage at `aef0a71f` (`manuscript/paper/`) and the proposition or
definition side by side. These are readings by the session that wrote the statements
(`by=claude-author`), not independent reviews.

## Definitions

* `APosteriori.snlF`: `x ↦ x + ½ tanh x`, the printed `f(x) = g(x) = x + ½ tanh x`
  (`body.tex:1800`). Faithful.

  <!-- def-review: APosteriori.snlF 29fbc050c7ff42ca5599eb14833d7ce2 by=claude-author -->

* `APosteriori.snlCoeffs ν σ₀ h₀`: the coefficients on `H = ℝ × ℝ × ℝ^{1×1} × L²(ν; ℝ)` with
  `b(t, θ, μ) = −tanh y`, `σ = σ₀` (the `1 × 1` matrix), `h = h₀` (the constant map on the marks,
  `Lp.const`, which needs `ν` finite), `f(t, θ, μ) = snlF x`, `g(x, ρ) = snlF x`, read
  coordinatewise on `ℝ¹`. The printed `b(y) = −tanh y, σ = σ₀, h = h₀, f(x) = g(x) = x + ½ tanh x`
  (`body.tex:1799–1801`); the printed data `σ₀ = h₀ = ½`, `ν(E) = 1` are instances. Reading:
  "`h = h₀`" is a scalar jump amplitude constant in the mark, as the formula
  `h₀(K − ν(E)τ)` for `H_i` (`body.tex:1824`) requires. Faithful.

  <!-- def-review: APosteriori.snlCoeffs 7a96e26140634a583455357c3ec0890d by=claude-author -->

## §6.2.5, monotonicity: `APosteriori.PaperSpec.sec8_snl_admiss`

Manuscript (`body.tex:1806–1813`): "Since `tanh` is increasing, `δb δY − δf δX ≤ −|δX|²`,
`δg δX ≥ |δX|²`, so Assumption (A4) holds with `G = 1, β₁ = 0, β₂ = 1, α = 1`." Convention 3.1
(`body.tex:349–354`) and (A6) ("Every benchmark coefficient is globally Lipschitz in the measure
variable", `appendices.tex:857–858`).

Proposition: over every filtered probability space and finite mark measure, for `T > 0`, all
`σ₀, h₀` and `ξ₀ ∈ L²(Ω, ℱ₀; ℝ)`: the two printed inequalities at all points (with `δb δY =
(−tanh y + tanh y')(y − y')`, `δf δX = (f(x) − f(x'))(x − x')`); `Assumption25` with `G = 1`,
`α = 1`, `β₁ = 0`, `β₂ = 1`; and `JointBorel`, `Assumption22` with `ξ₀` ((A1)), `Assumption23`
with `L = 3/2` ((A2)), `rank 1 = min 1 1` ((A3)), `Convention31` on every grid with
`(G, L, β₁, β₂) = (1, 3/2, 0, 1)`, `AssumptionC1` with `L_μ = 0` ((A6)).

Correspondence:

* The printed claim is the first three conjuncts. The pairing of (A4) has no `δσ`, `δh` terms
  since `σ, h` are constant, so the printed scalar inequality is the interior pairing.
* (A1)–(A3), Convention 3.1 and (A6) are not printed in the passage; they are recorded as
  conjuncts because §7 applies Theorem 4.1 and the plug-in protocol to the benchmark, Convention
  3.1 says the scheme uses representatives at which the inequalities hold at every node, and (A6)
  asserts its bound for every benchmark coefficient. They narrow nothing (they are conclusions).
  The constant `L = 3/2` is not printed (the Lipschitz constants of `b`, `f`, `g` are `1, 3/2,
  3/2`).
* `σ₀, h₀, ν, T` are general; the printed `σ₀ = h₀ = ½`, `ν(E) = 1`, `T = 1` are an instance.

Witness: `APosteriori.Acceptance.sec8_snl_admiss_hypotheses` (`T = 1`, a standard Gaussian initial
datum, the printed `X₀ ∼ N(0, 1)`). Proof: `#print axioms` gives `propext, Classical.choice,
Quot.sound`. Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_snl_admiss ed839d34f480cba1fff63c051cc98ff5 by=claude-author source=B:ssec:snl@33698741fe4133f1ee55b417839e5dc34819a7db64e9c277667699310eafee3b -->

## §6.2.5, the plug-in estimator: `APosteriori.PaperSpec.sec8_snl_plugin`

Manuscript (`body.tex:1893`): "Since the coefficients are law-independent, `Eπ^plug = Eπ`." The
plug-in score of the solver studies is `Eπ^plug(s^A)` of §6.2 (`body.tex:1408–1420`), the
statistic plug-in of Corollary C.2 (`appendices.tex:927–960`); Proposition C.1 defines
`Eπ^plug(ϱ)` at a law flow (`appendices.tex:862–866`).

Proposition: for drivers with integrands in `ℝᵈ ⊕₂ L²(ν)`, a candidate `Θ`, coefficients `C` none
of whose five maps depends on its law argument, and any `ξ₀`: `Θ.EpiPlug C T ξ₀ ϱ ρ = Θ.Epi C T ξ₀`
for every law flow `ϱ` and terminal law `ρ`; and `Θ.EpiStat C T b̃ f̃ g̃ s s_N ξ₀ = Θ.Epi C T ξ₀`
for every statistic path, when `b̃, f̃, g̃` agree with `b, f, g` whatever the statistic.

Correspondence: "law-independent" is the hypothesis on `C` (`snlCoeffs_law_eq` for the
benchmark). Both readings of `Eπ^plug` are covered. For the statistic version the hypothesis that
`b̃, f̃, g̃` ignore the statistic is the reading of "law-independent" for a statistic
representation: a representation of a law-free coefficient may in principle read its statistic
off the range of `Sᵢ`; the paper's statistics feed law-free coefficients through maps that ignore
them. Recorded reading, narrowing the statistic version to such representations.

Witness: `APosteriori.Acceptance.sec8_snl_plugin_hypotheses` (`snlCoeffs` at `σ₀ = h₀ = ½` on the
single-mark space, `ν(E) = 1`, is law-free). Proof: axioms standard. Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_snl_plugin ed839d34f480cba1c0828cc9e4664d21 by=claude-author source=B:sec8:snl-reference@8a91fb959ac481f0a4f31ae2e5addf140617b42d02039836ba94b8886a72d6c3 -->

## §6.2.5, the value recursion: `APosteriori.PaperSpec.sec8_snl_value`

Definitions:

* `APosteriori.snlNoise r`: `N(0, 1) ⊗ Poisson(r)`, the Poisson count read in `ℝ`: the joint law
  of the printed independent `ξ ∼ N(0, 1)`, `K ∼ Poisson(ν(E)τ)` (`body.tex:1819–1822`).
  Faithful.

  <!-- def-review: APosteriori.snlNoise 28ae665240e1cd4f9e00eb2e9fead6c8 by=claude-author -->

* `APosteriori.snlH σ₀ h₀ τ λ v s`: `∫ v(s + σ₀ √τ p₁ + h₀ (p₂ − λτ)) d snlNoise(λτ)(p)`, the
  printed `H_i(s) := E[v_{i+1}(s + σ₀√τ ξ + h₀(K − ν(E)τ))]` (`body.tex:1823–1826`, restated in
  Appendix D.5, `appendices.tex:1447–1451`) with `v = v_{i+1}`, `λ = ν(E)`. The rate is
  `Real.toNNReal (λτ)`, `λτ` for `λ, τ ≥ 0`. A Bochner integral: `0` if the integrand is not
  integrable; the proposition asserts integrability at every node. Faithful.

  <!-- def-review: APosteriori.snlH 347485fd838562dd39d082903abf8d7c by=claude-author -->

Manuscript (`body.tex:1815–1853`): "The exact discrete solution is Markov, `Y_i = v_i(X_i)`,
`v_N = g`. For independent `ξ`, `K` define `H_i(s)`. Then `v_i(x)` is determined by
`v_i(x) = H_i(x − τ tanh v_i(x)) + τ f(x)`. Indeed, suppose inductively that `v_{i+1}` is
continuous, increasing and of at most linear growth … Thus `v_i` is continuous, increasing and of
at most linear growth, closing the backward induction."

Proposition: for every `N`, `τ > 0`, `σ₀, h₀` and `λ ≥ 0`: exactly one family `v : Fin (N+1) →
ℝ → ℝ` with `v_N = snlF` and the printed recursion at every `i < N` and `x`; and for every such
family: each `v_i` continuous, `StrictMono`, `|v_i x| ≤ C(1 + |x|)`; for `i < N`, the integrand
of `H_i(s)` integrable at every `s` ("finite"), `H_i` continuous and `Monotone`, `F_i(x, ·)`
continuous, `StrictAnti`, `→ +∞` at `−∞`, `→ −∞` at `+∞`, and `F_i(x₁, y) < F_i(x₂, y)` for
`x₁ < x₂`.

Correspondence and readings:

* "`v_i(x)` is determined by" is read as existence and uniqueness of the whole family given
  `v_N = g` (the backward induction fixes each `v_i(x)` as the unique zero of `F_i(x, ·)`). The
  existence of the family is the induction the passage writes out.
* "increasing" for `v_i` is strict (the passage proves `v_i(x₂) > v_i(x₁)`); for `H_i` it is read
  weakly, which is what the induction uses (`H_i` is in fact strictly increasing; the weaker
  reading under-claims).
* "depends continuously on `x`": continuity of `v_i`. "at most linear growth": some `C` with
  `|v_i(x)| ≤ C(1 + |x|)`.
* `τ = T/N` and the data `σ₀ = h₀ = ½`, `ν(E) = 1`, `T = 1`, `N = 40` are instances of the
  general `τ, σ₀, h₀, λ`.
* "`v_{i+1}` continuous, increasing, linear growth ⇒ `H_i` finite, continuous, increasing" is
  asserted at the nodes of the family, not as a lemma for every such function (it holds in that
  generality: `continuous_shiftAvg`, `monotone_shiftAvg`, `integrable_shift`).

Witness: `APosteriori.Acceptance.sec8_snl_value_hypotheses` (`τ = 1/40`, `λ = 1`). Proof: axioms
standard. Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_snl_value ed839d34f480cba1d5aa27b25ba1aebf by=claude-author source=B:ssec:snl@33698741fe4133f1ee55b417839e5dc34819a7db64e9c277667699310eafee3b -->

## §6.2.5, the Markov form: `APosteriori.PaperSpec.sec8_snl_markov`

Manuscript (`body.tex:1815–1818`): "The exact discrete solution is Markov, `Y_i = v_i(X_i)`,
`v_N = g`", with `v_i` "determined by" the recursion of `body.tex:1827–1830`.

Proposition: on every enlarged Lévy basis with `d = 1` and finite `ν`, every grid `N ≥ 1`,
`τ = T/N > 0`, all `σ₀, h₀`, every family `v` with `v_N = snlF` and the printed recursion with
`λ = ν(E)` (`ν.real Set.univ`), and every `Θ` with `IsScheme` and `Follows (snlCoeffs ν σ₀ h₀) T`:
`Y_k = v_k(X_k)` almost surely at every node.

Correspondence and readings:

* "Markov, `Y_i = v_i(X_i)`" is the identification of the value process by deterministic
  functions of the state; the functions are those of the recursion, quantified as any family
  satisfying it (by `sec8_snl_value` there is exactly one).
* "The exact discrete solution": every exact discrete solution, whatever its initial value (the
  printed `X₀ ∼ N(0, 1)` is an instance; the identification does not use the initial law). The
  existence of an exact discrete solution at `N = 40`, which the definite article presupposes, is
  not part of this proposition; it is not proved here (see the report: Theorem 3.5 gives it only
  below an unknown `τ₀`, and a construction from `v` needs the one-step Kunita–Watanabe split).
* `ν(E)` in `H_i` and the Poisson rate is `ν.real Set.univ`; the paper's `ν(E) = 1` is an instance.

Witness: `APosteriori.Acceptance.sec8_snl_markov_hypotheses` (a Lévy driver with `ν = δ₀`,
`ν(E) = 1`, an independent `N(0, 1)` initial datum, `σ₀ = h₀ = ½`, `T = 1`, an exact solution on
some fine grid from Theorem 3.5, and the value recursion `snlVal`). Proof: axioms standard.
Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_snl_markov ed839d34f480cba1ddd4265a7e5f4bde by=claude-author source=B:ssec:snl@33698741fe4133f1ee55b417839e5dc34819a7db64e9c277667699310eafee3b -->

## §6.2.5, existence at the printed data (stated, not proved): `APosteriori.PaperSpec.sec8_snl_exists`

Manuscript (`body.tex:1815`): "The exact discrete solution is Markov" presupposes an exact
discrete solution at the printed data (`σ₀ = h₀ = ½`, `ν(E) = 1`, `T = 1`, `X₀ ∼ N(0, 1)`,
`N = 40`). Proposition: on every enlarged Lévy basis with `d = 1`, finite `ν` with `ν(E) = 1`, for
every `ξ₀ ∈ L²(ℱ₀)` with law `N(0, 1)`, a `DiscreteSolution` of `snlCoeffs ν ½ ½` on the grid
`N = 40` of `T = 1` with initial value `ξ₀` exists. Reading: the presupposition, at the printed
data only. Not attached to the inventory (no proof). Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_snl_exists ed839d34f480cba14ed9c7d16b757c94 by=claude-author -->

## §6.2.5, the nonzero martingale (stated, not proved): `APosteriori.PaperSpec.sec8_snl_nonzero_M`

Manuscript (`body.tex:1875–1883`): "Its martingale component is reconstructed pathwise from
`ΔM_i = …`, and is nonzero for this benchmark." Proposition: at the printed data (`ν(E) = 1`,
`σ₀ = h₀ = ½`, `T = 1`, `N = 40`, `X₀ ∼ N(0, 1)`), every exact discrete solution has
`¬ ∀ k, M_k = 0` almost surely. Readings: "nonzero" as not identically zero (equivalently, by the
orthogonality of the increments, `E|M_N|² > 0`); "for this benchmark" at its printed data; "its"
refers to the reference tuple, which approximates the exact discrete solution, so the claim is
read on the exact solution. Not attached to the inventory (no proof). Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_snl_nonzero_M ed839d34f480cba182b3e35cabf64358 by=claude-author -->
