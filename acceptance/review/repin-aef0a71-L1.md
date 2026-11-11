# Readings by the author of the statements restated at `aef0a71f` (§1–§5, Appendices A–B)

Each entry reads the manuscript passage at `aef0a71f` (`manuscript/paper/`) and the proposition or
definition side by side. These are readings by the session that wrote the statements
(`by=claude-author`), not independent reviews. The markers of the earlier readings of the
propositions restated here, and of the definition `APosteriori.discErr`, are retired in place.

## Appendix A.3(ii), the scalar recursion: `APosteriori.PaperSpec.app_wp_scalar_riccati`

Manuscript (`appendices.tex:499–521`): "one decoupled scalar recursion per singular value
`σ_k > 0`, `1 ≤ k ≤ min(m, n)`, `d_i = (d_{i+1} + β₂τσ_k)/(1 + β₁τσ_k d_{i+1})`, `d_N = σ_k`";
"Backward induction preserves `d_i ≥ 0`, since a nonnegative `d_{i+1}` makes the numerator
nonnegative and the denominator at least 1"; "Since the denominator in the scalar recursion is
at least one, `d_i ≤ d_{i+1} + β₂τσ_k`. Iterating from `d_N = σ_k` gives
`d_i ≤ (1 + β₂(T − t_i))σ_k`."

Proposition: for `β₁, β₂ ≥ 0`, `σ > 0`, `T > 0`, every `N ≥ 1` and every `r : Fin (N+1) → ℝ` with
`r_N = σ` and the recursion at `τ = T/N`: `r_k ≥ 0` for every `k`; `1 ≤ 1 + β₁τσ r_{i+1}`;
`r_i ≤ r_{i+1} + β₂τσ`; `r_k ≤ (1 + β₂(T − kτ))σ`.

Correspondence: `t_i = iτ` on the uniform grid; `σ > 0` as printed (the singular values of a `G`
of full rank); `β₁, β₂ ≥ 0` from (A4); `T > 0` the horizon. The four conclusions are the four
printed facts in order. The mesh condition, the bound `K_P` and the zero-singular-value conjunct
of the reading at `3d0a2127` are not printed and are gone; no mesh condition is assumed.

Witness: `APosteriori.Acceptance.app_wp_scalar_riccati_hypotheses` (`β₁ = β₂ = σ = T = 1`, the
recursion exists on every grid). Proof: `#print axioms` gives `propext, Classical.choice,
Quot.sound`. Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.app_wp_scalar_riccati ed839d34f480cba1fd085d7360ea69b0 by=claude-author source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->

## Appendix A.3(ii), the matrix recursion: `APosteriori.PaperSpec.app_wp_matrix_riccati`

Manuscript (`appendices.tex:486–523`): "`P_N = G`, `P_i = (I + β₁τP_{i+1}G*)⁻¹(P_{i+1} + β₂τG)`";
"`I + β₁τP_{i+1}G* = V(I + β₁τD_{i+1}Σᵀ)Vᵀ` has eigenvalues `1 + β₁τσ_k d_{i+1} ≥ 1`, and the
inverted block exists unconditionally"; "Hence `max_{0≤i≤N}‖P_i‖ ≤ (1 + β₂T)‖G‖` on every grid."

Proposition: for every `G ∈ ℝ^{m×n}`, `β₁, β₂ ≥ 0`, `T > 0` and `N ≥ 1` there are `P_0, …, P_N`
with `P_N = G`, the printed recursion at `τ = T/N`, `P_{i+1}Gᵀ` positive semidefinite, the block
`I + β₁τP_{i+1}Gᵀ` positive definite with spectrum in `[1, ∞)`, and `‖P_k‖ ≤ (1 + β₂T)‖G‖` for every
`k`, in the Euclidean operator norm (`GX`).

Correspondence: the recursion and the block's eigenvalues are the printed ones (positive
semidefiniteness of `P_{i+1}Gᵀ` is the printed `P_{i+1}G* = VD_{i+1}ΣᵀVᵀ` with `D ≥ 0`); the last
conjunct is the printed bound on every grid, with no mesh condition, for every `β₁ ≥ 0`. The
proposition holds for every `G`, of any rank; the printed claim, for `G` of full rank ((A3)), is
its instance. The existence of the `P_i` is part of "the inverted block exists unconditionally".

Witness: `APosteriori.Acceptance.app_wp_matrix_riccati_hypotheses` (`β₁ = β₂ = T = 1`). Axioms:
the three standard ones. Verdict: faithful (broader in `G`).

<!-- spec-review: APosteriori.PaperSpec.app_wp_matrix_riccati ed839d34f480cba118f086980d479bb5 by=claude-author source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->

## The threshold `τ_wp`: `APosteriori.PaperSpec.app_wp_tau_wp`

Manuscript (`appendices.tex:480–483`, `568`, `657–660`): "Proposition 3.4 holds for every `E_λ`,
uniformly in `λ`, with `L` replaced by `L′` and `α` by `α_*`; write `τ⋆_stab` for the resulting
threshold"; "For the continuation step, take `τ < τ_wp := τ⋆_stab`"; "proving existence in
Theorem 3.5 with `τ₀ = τ_wp`".

Proposition: functions `τ_stab, C_stab` with `TwoSourceStability` exist; for every such pair,
under the hypotheses of Theorem 3.5 (joint Borel measurability, (A1)–(A4), `G` of full rank), with
`L′ = max(L, β₁‖G‖, β₂‖G‖, ‖G‖)` and `τ_wp = τ⋆_stab = τ_stab(L′, T, ‖G‖, c_G, min(1, α), β₁, β₂)`
at the rank case of `G`: `τ_wp > 0`, and on every grid with Convention 3.1 and `T/N < τ_wp` the
scheme has an exact discrete solution with initial value `ξ₀`.

Correspondence: `τ_wp := τ⋆_stab` is the `let τwp := τstab` (the minimum with
`1/(‖G‖√(β₁β₂))` and `1` of `3d0a2127` is not printed and is gone); `τ⋆_stab` is the threshold of
Proposition 3.4 at `L′` and `α_*` in the two-source form in which Lemma A.1 applies it; the rank
case is an argument of `τ_stab`, so no branch is fixed at `n = m`: the proposition holds for every
`τ_stab` with which the estimate holds, whichever branch produced it.

Witness: `APosteriori.Acceptance.sec4_hypotheses`. Axioms: the three standard ones. Verdict:
faithful.

<!-- spec-review: APosteriori.PaperSpec.app_wp_tau_wp ed839d34f480cba112a4d91990089568 by=claude-author source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b source=B:app:wp-steps@93ebaac768ebdd6b84bac56506de96cef8c9985a45004daca5b926297f2a6dc6 -->

## (A.14): `APosteriori.PaperSpec.app_wp_hom_source_lip` and `APosteriori.PaperSpec.HomSourceLip`

Manuscript (`appendices.tex:570–602`): "define `𝒬(Θ) = (χ, γ, η, φ, ζ)` by `χ_i = b(t_i, Θ_i, μ_i) −
b⁰(Θ_i)`, `γ_i = σ − σ⁰`, `η_i = h(t_i, Θ_i, ·, μ_i) − h⁰(Θ_i)`, `φ_i = f⁰(Θ_i) − f(t_i, Θ_i, μ_i)`,
`ζ = g(X_N, Law(X_N)) − g⁰(X_N)`"; "The stability norm in (3.3) gives (A.14)
`‖𝒬(Θ) − 𝒬(Θ′)‖_src ≤ L_hom‖Θ − Θ′‖_{𝒮_π}`, where `L_hom > 0` depends only on `L′` and `T`."

`HomSourceLip Lhom`: under the hypotheses of Theorem 3.5, with `L′` of (A.13), `Lhom(L′, T) > 0`
and, on every grid with Convention 3.1, for all `Θ, Θ′ ∈ 𝒮_π`,
`∑ᵢ τ E[|δχᵢ|² + |δγᵢ|²_F + ‖δηᵢ‖² + |δφᵢ|²] + E|δζ|² ≤ Lhom(L′, T)² Dπ(Θ, Θ′)`, with `𝒬` evaluated
componentwise as printed (the linear generator `linearGenerator G β₁ β₂` for `b⁰, …, g⁰`).
`app_wp_hom_source_lip`: there is a function `Lhom : ℝ → ℝ → ℝ` with `HomSourceLip Lhom`.

Correspondence:

* "`L_hom > 0` depends only on `L′` and `T`": an existence claim, read as the existence of a
  function of `(L′, T)` alone, quantified before the model; its positivity is asserted at the data
  of every model meeting the hypotheses (where `L′ ≥ ‖G‖ > 0`), the weaker of the two readings.
* The left side is the square of `‖𝒬(Θ) − 𝒬(Θ′)‖_src` with the source norm (3.8) written out,
  `γ` and `η` each a separate squared norm; the right side is the square of the `𝒮_π` norm, which
  is `Dπ` (§3.2, `def_Dpi_norm`). The squared form is equivalent to (A.14) since both sides are
  nonnegative.
* Convention 3.1 on the grid is the setting in which step (iii) evaluates the coefficients at the
  nodes; it is a hypothesis of Theorem 3.5 as the paper reads it.
* The explicit constant `(L + L_lin)√(10 max{1, T} + 4)` of `3d0a2127` is not printed and is not
  a function of `(L′, T)`; it is gone from the statement.

The proof takes `Lhom(L′, T) = 2L′√(10 max{1, T} + 4)`, from the explicit bound with
`L + L_lin ≤ 2L′`. Witness: `APosteriori.Acceptance.app_wp_hom_source_lip_hypotheses` (the linear
benchmark on a grid: the hypotheses together and a candidate). Axioms: the three standard ones.
Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.app_wp_hom_source_lip ed839d34f480cba1462d6c2a9be66261 by=claude-author source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b source=B:eq:hom-source-lip@b13b5faba9c4aa38027440699cbcf5fbb5c70fdc85a7d7a93285725afdbd86e9 -->

Definition of the closure: `APosteriori.PaperSpec.HomSourceLip`, read above. Faithful.

<!-- def-review: APosteriori.PaperSpec.HomSourceLip f8a6bdd6305886b14203a6cdfa452a92 by=claude-author -->

## Lemma A.1: `APosteriori.PaperSpec.lem_contstep`

Manuscript (`appendices.tex:604–616`): "Taking `C_stab` in Proposition 3.4 with the uniform bounds
`L′` and `α_*` from step (i), set `K⋆_stab := √C_stab`, `c⋆ := 1/(2K⋆_stab L_hom)`"; Lemma A.1:
"If `E_{λ₀}` is well-posed in `𝒮_π` for every square-integrable adapted source, then so is
`E_{λ₀+c}` (again for every such source) for every `c ∈ (0, min(c⋆, 1 − λ₀)]`; `c⋆` does not
depend on `λ₀`." Also `appendices.tex:482–483` ("In particular each `E_λ` has at most one
solution in `𝒮_π`") and `564–565` ("the same difference estimate makes the source-to-solution map
`𝓘₀` uniformly Lipschitz").

Proposition: functions `τ_stab, C_stab` with `TwoSourceStability` and a function `Lhom` with
`HomSourceLip` exist; for all such `τ_stab, C_stab` and every such `Lhom`, under the hypotheses of
Theorem 3.5, with `L′`, `τ⋆_stab = τ_stab(L′, …, min(1, α), …)` and `K = √C_stab(L′, …)`:
`τ⋆_stab > 0`, and on every grid with Convention 3.1 and `T/N < τ⋆_stab`, (a) every level
`E_λ`, `λ ∈ [0, 1]`, satisfies `Dπ(Θ, Θ′) ≤ K²(E|X₀ − X′₀|² + E|ζ′ − ζ|² + 𝒫(s′ − s))` for any two
of its solutions with sources `s, s′`; (b) for every `λ ∈ [0, 1]`, every `c ∈ (0, 1 − λ]` with
`2K·Lhom(L′, T)·c ≤ 1` and every square-integrable `ℱ₀`-measurable datum, well-posedness of `E_λ`
at the datum for every source (`GridWPAt`) gives that of `E_{λ+c}`.

Correspondence:

* Reading of `L_hom` (the sentence's constant): (A.14) asserts only that some `L_hom > 0`
  depending on `L′` and `T` exists, so the sentence "set `c⋆ := 1/(2K⋆_stab L_hom)`" refers to an
  `L_hom` with which (A.14) holds; the proposition holds the lemma for every function `Lhom` of
  `(L′, T)` with (A.14) (`HomSourceLip`), and asserts that one exists. I took this reading rather
  than fixing a particular formula because the paper prints none: any fixed formula would be a
  choice the text does not make, and the universal reading contains every such choice as an
  instance.
* `c ≤ c⋆` is `2K L_hom c ≤ 1` (`c⋆ = ∞` when `K = 0`); `c ≤ 1 − λ₀` and `c > 0` are printed;
  "`c⋆` does not depend on `λ₀`": `K` and `Lhom(L′, T)` are fixed before `λ`.
* `K⋆_stab := √C_stab`: `K` at `C_stab(L′, …, α_*, …)`; the proof uses `max(C_stab, 0)`, which is
  `K²`.
* Conjunct (a) carries the two other printed sentences: with equal sources and equal initial
  values it gives `Dπ = 0`, "at most one solution in `𝒮_π`" for each `E_λ`; with equal initial
  values it is the uniform Lipschitz bound of the solution operator `𝓘_λ`, at `λ = 0` the printed
  "`𝓘₀` uniformly Lipschitz".
* The rank case is an argument of `τ_stab` and `C_stab`, so the proposition fixes no branch at
  `n = m`; it holds for every pair with which the two-source estimate holds.
* Well-posedness "for every square-integrable adapted source" is `GridWPAt` at a datum, uniqueness
  up to `Dπ = 0`; the datum is any square-integrable `ℱ₀`-measurable one.

Witness: `APosteriori.Acceptance.sec4_hypotheses`; the iteration of the lemma at the linear
benchmark is `app_wp_finite_continuation_hypotheses`, which instantiates both existence conjuncts.
Axioms: the three standard ones. Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.lem_contstep ed839d34f480cba1c39cb89461a052a7 by=claude-author source=B:lem:contstep@45fa8e75ea6d8b5b237eb930ecfc0aebcd741ce4a97db4821197a521ab47e8fe source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->
