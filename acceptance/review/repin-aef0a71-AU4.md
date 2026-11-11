# Auditor readings at aef0a71f: AU4

Appendix A (appendices.tex 2–661), read against body.tex §2–§3 (the scheme (3.1)–(3.2), the
perturbed scheme (3.5)–(3.6), (3.7)–(3.8), the norm of 𝒮_π, Proposition 3.4, Theorem 3.5).

* `APosteriori.PaperSpec.app_rank_cases` (`B:app:rank-closure`). For m, n ≥ 1, G ∈ ℝ^{m×n} of
  full rank (`G.rank = min m n`) and α, β₁, β₂ with the sign and rank conditions printed in (A4)
  (taken as hypotheses, as lines 359–360 take them from (A4)): G* injective when n > m, G
  injective when m > n (lines 358–359), and Case A (n ≥ m, β₁ > 0, G* injective) or Case B
  (m ≥ n, α, β₂ > 0, G injective) (lines 360–363). The disjunction is stated in every regime,
  which at n = m is the printed dichotomy and for n ≠ m follows from the first two conjuncts.
  Matrices act through `GX G` and its adjoint. Nothing printed is missing. Witness: the four
  rank regimes at explicit matrices, non-degenerate. Verdict: faithful with representation
  choices (G as the operator `GX G`; the case disjunction stated in every regime).
  <!-- spec-review: APosteriori.PaperSpec.app_rank_cases ed839d34f480cba132962c021d061637 by=claude-auditor source=B:app:rank-closure@3104fbbd6c79fb9decd6047baf9270a0244ff5e7f4a669feec1398c7574ebd87 -->
* `APosteriori.PaperSpec.app_rank_floor` (`B:app:rank-closure`, `B:app:rank-floor`). Under the
  sign and rank conditions of (A4), μ⋆ = β₁ (m < n), min{α, β₂} (n < m), max{β₁, min{α, β₂}}
  (n = m) is positive. The if-then-else reproduces the three printed branches of lines 367–371.
  Positivity is not a printed sentence; it is what the factors μ⋆⁻¹ of C_abs and C_stab
  (lines 409, 420) presuppose, and at n = m it is the dichotomy of lines 362–363. True, needed,
  nothing printed is altered. Witness: three regimes and the square benchmark constants with
  β₁ = 0. Verdict: faithful with representation choices (the implicit positivity of μ⋆ made the
  stated conclusion; rank case by comparison of n and m).
  <!-- spec-review: APosteriori.PaperSpec.app_rank_floor ed839d34f480cba1444f9097f8f188fe by=claude-auditor source=B:app:rank-closure@3104fbbd6c79fb9decd6047baf9270a0244ff5e7f4a669feec1398c7574ebd87 source=B:app:rank-floor@b4776ce9f5cb86fac4013821105a549dff961f00efcaf236253be29be5bedb1c -->
* `APosteriori.PaperSpec.app_wp_homotopy` (`B:app:wp`). In the setting of Theorem 3.5 with
  Convention 3.1 on a grid of N steps, for every λ ∈ [0, 1] the level
  `C_λ = (1 − λ) linearGenerator G β₁ β₂ + λ C` (I checked `linearGenerator` against (A.12):
  b⁰ = −β₁G*y, σ⁰ = −β₁G*z, h⁰ = −β₁G*u, f⁰ = β₂Gx, g⁰ = Gx; `interp` is (1 − λ)C₀ + λC, with g
  included) is jointly Borel, satisfies (A2) with L′ = max{L, β₁‖G‖, β₂‖G‖, ‖G‖} of (A.13)
  (lines 456–460), (A4) with β₁, β₂ and α_* = min{1, α} (lines 461–479), and Convention 3.1 at
  L′. The tuple norm in (A2) is the sum of the four channel norms, as printed, so L′ is the right
  constant. (A1) for C_λ is not stated, and the text does not state it. Verdict: faithful with
  representation choices (Convention 3.1 at the grid nodes for C_λ at L′, which step (i) needs
  for "Proposition 3.4 holds for every E_λ").
  <!-- spec-review: APosteriori.PaperSpec.app_wp_homotopy ed839d34f480cba1875ce71299ffc4e6 by=claude-auditor source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->
* `APosteriori.PaperSpec.app_wp_scalar_riccati` (`B:app:wp`). For β₁, β₂ ≥ 0, σ > 0, T > 0 and
  every N, any r on {0, …, N} with r_N = σ and r_i = (r_{i+1} + β₂τσ)/(1 + β₁τσ r_{i+1}),
  τ = T/N: r ≥ 0, denominators ≥ 1, r_i ≤ r_{i+1} + β₂τσ, r_k ≤ (1 + β₂(T − kτ))σ. These are
  lines 499–521 for one singular value σ_k > 0, with no mesh condition, as printed ("on every
  grid"). The recursion fixes r, so the universal reading over r is no weaker. Witness: β = 1,
  σ = 1, T = 1, an r built by reverse induction. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_scalar_riccati ed839d34f480cba1fd085d7360ea69b0 by=claude-auditor source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->
* `APosteriori.PaperSpec.app_wp_matrix_riccati` (`B:app:wp`). For every G ∈ ℝ^{m×n},
  β₁, β₂ ≥ 0, T > 0 and N, there are P_N = G and P_i = (I + β₁τP_{i+1}Gᵀ)⁻¹(P_{i+1} + β₂τG)
  (the recursion of line 489) with P_{i+1}Gᵀ positive semidefinite, I + β₁τP_{i+1}Gᵀ positive
  definite with spectrum in [1, ∞) (lines 504–513, "the inverted block exists
  unconditionally"), and ‖P_k‖ ≤ (1 + β₂T)‖G‖ in operator norm (line 523). Mathlib's `⁻¹` is
  total, but the recursion fixes P, and the positive definiteness makes it the true inverse,
  so the ∃ is not a loophole. It holds for every G, not only of full rank (true by the same SVD:
  zero singular values give d ≡ 0). The diagonalisation P_i = VD_iQᵀ is a proof step and is not
  stated. Verdict: broader (every rank of G; the paper's G of full rank is an instance).
  <!-- spec-review: APosteriori.PaperSpec.app_wp_matrix_riccati ed839d34f480cba118f086980d479bb5 by=claude-auditor source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->
* `APosteriori.PaperSpec.app_wp_linear_base_stab` (`B:app:wp`). For every pair τs, Cs with
  `TwoSourceStability` (asserted to exist), in the setting of Theorem 3.5: on every grid the
  scheme of `linearGenerator G β₁ β₂` is `GridWP` (for every source and every square-integrable
  ℱ₀-measurable datum, a solution with that initial value, unique up to Dπ = 0): "Thus E₀ has a
  unique solution for every square-integrable adapted source" (line 557), after "exists
  unconditionally". Below τ*_stab = τs(L′, T, ‖G‖, c_G, α_*, β₁, β₂, rank case), with
  Convention 3.1, every solution Θ with source s satisfies ‖Θ‖²_{𝒮_π} ≤ C(E|X₀|² + E|ζ|² + 𝒫(s)),
  C = Cs(…) fixed before N (lines 557–563, "C independent of τ, N"). E|X₀|² is E|ξ₀|² for a
  solution with initial value ξ₀. The Lipschitz sentence of lines 564–565 for 𝓘₀ is not here;
  it is the λ = 0 instance of the first conjunct of lem_contstep (same entry). Verdict: faithful
  with representation choices (τ*_stab and C as any functions with which the two-source form of
  Proposition 3.4 holds, with the rank case as an argument; uniqueness as Dπ = 0; every datum).
  <!-- spec-review: APosteriori.PaperSpec.app_wp_linear_base_stab ed839d34f480cba180e42475fa25beea by=claude-auditor source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->
* `APosteriori.PaperSpec.app_wp_complete` (`B:app:wp`). Over any grid drivers with a complete
  integrand space H: (a) a node-by-node L² limit of processes with M₀ = 0, E[ΔMᵢ | ℱᵢ] = 0 and
  ΔMᵢ ⊥ Iᵢ U for every square-integrable ℱᵢ-measurable U has these three properties (the
  admissibility constraints of Definition 3.2 are closed); (b) every Dπ-Cauchy sequence in 𝒮_π
  (`HVecCand`) converges in Dπ to an element of 𝒮_π (lines 565–566). Orthogonality to every
  Iᵢ U, coordinatewise, is the conditional orthogonality of Definition 3.2 (test with 1_B U). The
  measurability of the limit is not in (a); it is carried by (b), whose limit lies in 𝒮_π.
  Witness: grid drivers on ℝ ⊕₂ L²(δ₀). Verdict: broader (all grid drivers with complete H; the
  Lévy grid drivers with H = ℝᵈ ⊕₂ L²(ν) are the paper's instance).
  <!-- spec-review: APosteriori.PaperSpec.app_wp_complete ed839d34f480cba1d8fad6b019e51ced by=claude-auditor source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->
* `APosteriori.PaperSpec.app_wp_full_tuple_complete` (`B:app:wp`). Part (b) of app_wp_complete
  alone: completeness of 𝒮_π, the martingale channel included, in the squared distance Dπ
  (lines 565–566). Completeness in Dπ is equivalent to completeness in the norm. The witness
  (a constant Cauchy sequence) only shows that the hypotheses can hold, which is all a
  hypothesis "Cauchy" needs. Verdict: broader (all grid drivers with complete H).
  <!-- spec-review: APosteriori.PaperSpec.app_wp_full_tuple_complete ed839d34f480cba1b6342a1646cc54e5 by=claude-auditor source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->
* `APosteriori.PaperSpec.app_wp_tau_wp` (`B:app:wp`, `B:app:wp-steps`). For every τs, Cs with
  `TwoSourceStability` (existence asserted): in the setting of Theorem 3.5, τ_wp :=
  τ*_stab = τs(L′, T, ‖G‖, c_G, min{1, α}, β₁, β₂, rank case) > 0, and for every N with
  Convention 3.1 and τ = T/N < τ_wp the Euler scheme has an exact solution with initial value
  ξ₀ (lines 568, 659–660, "proving existence in Theorem 3.5 with τ₀ = τ_wp"). Uniqueness is
  not claimed by this sentence and is not stated. Reading τ*_stab as every threshold valid for
  the two-source estimate is at least as strong as the one threshold the text has in mind.
  The rank-case argument is not in Proposition 3.4's printed list; here it only enlarges the
  set of τs the statement must hold for, so it does not weaken the claim of these passages.
  Verdict: faithful with representation choices (τ*_stab as any valid two-source threshold,
  with the rank case as an argument; Convention 3.1 per grid).
  <!-- spec-review: APosteriori.PaperSpec.app_wp_tau_wp ed839d34f480cba112a4d91990089568 by=claude-auditor source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b source=B:app:wp-steps@93ebaac768ebdd6b84bac56506de96cef8c9985a45004daca5b926297f2a6dc6 -->
* `APosteriori.PaperSpec.app_wp_hom_source_lip` (`B:app:wp`, `B:eq:hom-source-lip`). ∃ a
  function Lhom of two reals with `HomSourceLip Lhom`: (A.14) with L_hom = Lhom(L′, T). What L_hom
  may depend on: in the paper "depends only on L′ and T" (line 602); in Lean Lhom is chosen
  before Ω, ν, n, m, d, G, C, ξ₀, N and is applied to (L′, T) only, so it cannot depend on the
  dimensions, the mark space, G (beyond L′), the grid or the coefficients. The claim is true in
  this form: each source component is bounded by 2L′(sum of channel norms + W₂) or, at the
  terminal node, by 2L′(|δX_N| + W₂), and W₂² ≤ E|δΘᵢ|² (Lemma 2.2), so L_hom² = C·L′²(1 + T)
  works, with no dimension factor. Verdict: faithful with representation choices (see the
  definition below).
  <!-- spec-review: APosteriori.PaperSpec.app_wp_hom_source_lip ed839d34f480cba1462d6c2a9be66261 by=claude-auditor source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b source=B:eq:hom-source-lip@b13b5faba9c4aa38027440699cbcf5fbb5c70fdc85a7d7a93285725afdbd86e9 -->
* `APosteriori.PaperSpec.HomSourceLip` (`B:app:wp`, `B:eq:hom-source-lip`, `B:lem:contstep`).
  For every enlarged Lévy basis, n, m ≥ 1, T > 0, and coefficients with joint Borel measurability,
  (A1)–(A4) at L, α, β₁, β₂ and G of full rank, with L′ as in (A.13): Lhom(L′, T) > 0, and on
  every grid with Convention 3.1, for all Θ, Θ′ ∈ 𝒮_π (`HVecCand`), with
  𝒬(Θ)ᵢ = (b − b⁰, σ − σ⁰, h − h⁰, f⁰ − f)(tᵢ, Θᵢ, Law Θᵢ), i < N, and
  ζ = (g − g⁰)(X_N, Law X_N) (the signs of lines 575–580), Σᵢ τ E[|Δχ|² + |Δγ|²_F + ‖Δη‖²_{L²(ν)}
  + |Δφ|²] + E|Δζ|² ≤ Lhom(L′, T)²·Dπ(Θ, Θ′). The left side is ‖𝒬(Θ) − 𝒬(Θ′)‖²_src of (3.8)
  (σ in `EuclideanSpace` on index pairs = Frobenius, h in `Lp 2 ν`), and Dπ is ‖Θ − Θ′‖²_{𝒮_π}
  of the norm of 𝒮_π, M_N included. In Lemma A.1 it is the hypothesis that fixes the L_hom of
  c⋆ (line 609). Witness: the linear benchmark meets the setting and 𝒮_π is nonempty.
  Verdict: faithful with representation choices (squared form of (A.14); L_hom as a function of
  (L′, T); positivity required at the data of the setting; Convention 3.1 per grid).
  <!-- def-review: APosteriori.PaperSpec.HomSourceLip f8a6bdd6305886b14203a6cdfa452a92 by=claude-auditor -->
* `APosteriori.PaperSpec.lem_contstep` (`B:app:wp`, `B:lem:contstep`). It asserts that valid
  τs, Cs and Lhom exist, then for all of them: in the setting of Theorem 3.5, with L′, α_*,
  τ*_stab = τs(L′, …, α_*, …) and K⋆ = √Cs(L′, …, α_*, …) (lines 604–609), τ*_stab > 0 and,
  on each grid with Convention 3.1 and τ < τ*_stab:
  (1) every level C_λ, λ ∈ [0, 1], and any two of its solutions with sources s, s′ satisfy
  Dπ ≤ K⋆²(E|δX₀|² + ‖s′ − s‖²_src). This is "Proposition 3.4 holds for every E_λ, uniformly in
  λ" (lines 480–482). With s = s′ and equal data it gives "each E_λ has at most one solution"
  (482–483), and with equal data it gives the Lipschitz sentence ‖𝓘_{λ₀}(s¹) − 𝓘_{λ₀}(s²)‖ ≤
  K⋆‖s¹ − s²‖_src, "K⋆ independent of λ₀" (620–625), since K⋆ is fixed outside λ.
  (2) for every λ ∈ [0, 1], c ∈ (0, 1 − λ] with 2K⋆L_hom c ≤ 1 (that is, c ≤ c⋆), and every
  square-integrable ℱ₀-measurable datum ξ, `GridWPAt C_λ ξ` implies `GridWPAt C_{λ+c} ξ`.
  `GridWPAt` is a solution for every source, unique up to Dπ = 0, which is "well-posed … for
  every square-integrable adapted source", with the uniqueness of the Banach step (651–652)
  and the "with sources" of 652–655. c⋆ is computed before λ, which is "c⋆ does not depend on
  λ₀". L_hom is Lhom(L′, T), as in (A.14). The uniqueness and Lipschitz sentences are both
  still stated. K⋆ = 0 gives c⋆ = ∞ (the text's 1/(2K⋆L_hom) is undefined there), which is
  harmless. Witnesses: sec4_hypotheses and, for the premise GridWPAt at λ = 0,
  app_wp_finite_continuation_hypotheses. Verdict: faithful with representation choices
  (K⋆_stab, τ*_stab and L_hom read universally over valid functions, with the rank case as an
  argument; well-posedness at a fixed datum, for every datum; c ≤ c⋆ as 2K⋆L_hom c ≤ 1).
  <!-- spec-review: APosteriori.PaperSpec.lem_contstep ed839d34f480cba1c39cb89461a052a7 by=claude-auditor source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b source=B:lem:contstep@45fa8e75ea6d8b5b237eb930ecfc0aebcd741ce4a97db4821197a521ab47e8fe -->
* `APosteriori.PaperSpec.app_wp_finite_continuation` (`B:app:wp-steps`). For c > 0 and any
  predicate WP of λ with WP 0, and the conclusion form of Lemma A.1 (WP λ → WP(λ + c′) for
  λ ∈ [0, 1], c′ ∈ (0, min{c, 1 − λ}]): WP 1; WP at λᵢ = min{1, ic} for i ≤ ⌈1/c⌉; each step
  λ_{i+1} − λᵢ, i < ⌈1/c⌉, lies in (0, c]; λ_{⌈1/c⌉} = 1. min{1, ic} is the closed form of
  λ_{k+1} = λ_k + min{c⋆, 1 − λ_k}, λ₀ = 0 (lines 657–659). Each step is ≤ 1 − λᵢ by
  construction, so "Lemma A.1 applies at every step" is stated. Verdict: faithful with
  representation choices (well-posedness abstracted as WP; c for c⋆; the closed form of the
  recursion).
  <!-- spec-review: APosteriori.PaperSpec.app_wp_finite_continuation ed839d34f480cba1eb70df0815c207ec by=claude-auditor source=B:app:wp-steps@93ebaac768ebdd6b84bac56506de96cef8c9985a45004daca5b926297f2a6dc6 -->
* `APosteriori.PaperSpec.prop_wp_exist` (`B:app:wp`). In the setting of Theorem 3.5: ∃ τ₀ > 0
  such that for every N with Convention 3.1 and τ = T/N < τ₀ the Euler scheme (3.1)–(3.2) has an
  exact solution in 𝒮_π with initial value ξ₀. This is "the existence assertion of Theorem 3.5"
  (line 428). τ₀ may depend on all the data, which Theorem 3.5 allows. Verdict: faithful with
  representation choices (enlarged basis as a Lévy driver with independent 𝒢₀; Convention 3.1
  as a per-grid hypothesis; the exact solution as `IsScheme ∧ Follows`).
  <!-- spec-review: APosteriori.PaperSpec.prop_wp_exist ed839d34f480cba10cb10b350d73fffe by=claude-auditor source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->

## Not accepted

None. All 14 declarations are accepted against the entries named.
