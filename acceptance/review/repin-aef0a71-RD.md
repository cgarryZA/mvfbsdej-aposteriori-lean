# Author readings at aef0a71f: T7 (Appendix A) and T8 (Appendices C and D)

Line numbers are those of `manuscript/paper/appendices.tex` (app) and `body.tex` (body) at
`aef0a71f`. Each reading compares the passage with the term at commit `6ca8bf1`; for the files
another agent is editing on `repin-aef0a71` (`PaperSpec/AppA.lean`, `AppAThreshold.lean`), the
working-tree diff leaves the terms read here and `TwoSourceStability` unchanged (only docstrings,
`lem_contstep`, `app_wp_hom_source_lip`, `app_wp_tau_wp` and the new `HomSourceLip` change). In
Appendix D the Lean benchmark parameters named `β₁, β₂` (`benchCoeffs`, `fulllawDissipation`,
`correctedFullTupleCoeffs`) are the printed `κ_F, κ_B`: `β₁` multiplies `Gᵀy, Gᵀz, Gᵀu` (forward
feedback, `κ_F`), `β₂` multiplies `Gx` in `f` (backward, `κ_B`); the printed (A4) constants
`β₁ = min{κ_F, λ_min}`, `β₂ = min{κ_B, λ_min}` are the Lean `min β₁ lam`, `min β₂ lam`. Where a
proposition is also attached to entries of other parts (T4–T6), the reading below covers only the
entries named in its bullet.

* `APosteriori.PaperSpec.app_rank_cases` (`B:app:rank-closure`). App 358–363: "By Assumption
  (A3), G* is injective when n>m and G is injective when m>n, and Assumption (A4) then supplies
  β₁>0 when n>m and α,β₂>0 when m>n. We write Case A for n≥m with β₁>0 (G* injective) and Case B
  for m≥n with α,β₂>0 (G injective). When n=m, either β₁>0, or the conditions α+β₁>0 and β₁+β₂>0
  imply α,β₂>0; thus at least one case applies." The term: for m, n ≥ 1, G ∈ ℝ^{m×n} with
  `G.rank = min m n` ((A3) full rank, body 266–267) and reals α, β₁, β₂ with exactly the sign and
  rank conditions of (A4) (body 298–300: α, β₁, β₂ ≥ 0, α+β₁ > 0, β₁+β₂ > 0, m<n → β₁>0, n<m →
  α>0 ∧ β₂>0) as hypotheses, it concludes (m<n → Gᵀ injective) ∧ (n<m → G injective) ∧ ((m≤n ∧
  β₁>0 ∧ Gᵀ injective) ∨ (n≤m ∧ α>0 ∧ β₂>0 ∧ G injective)), Gᵀ as the adjoint of `GX G`.
  Correspondence: the first two conjuncts are the injectivity sentence (n>m is `m < n`); the
  supplied signs are hypotheses, being the last line of (A4) itself; the disjunction is "at least
  one case applies", in every rank regime and in particular at n=m, where the printed argument
  (β₁ = 0 forces α, β₂ > 0) is the proof. Representation: (A3) as the rank equation (injectivity
  of G or Gᵀ follows); each case carries its injectivity as printed in parentheses. Checked by
  hand at n=m: β₁ = 0 gives α > 0 and β₂ > 0 from the two sums. The docstring numbering ("Appendix
  A.1", "Proposition 3.5", "Assumption 2.5") is that of `4fe69c21`; the term is unaffected.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_rank_cases ed839d34f480cba132962c021d061637 by=claude-author source=B:app:rank-closure@3104fbbd6c79fb9decd6047baf9270a0244ff5e7f4a669feec1398c7574ebd87 -->

* `APosteriori.PaperSpec.app_rank_floor` (`B:app:rank-closure`, `B:app:rank-floor`). App 365–372:
  "We set μ⋆ := β₁ (n>m), min{α,β₂} (m>n), max{β₁,min{α,β₂}} (n=m)"; its positivity is
  presupposed by C_abs = C_abs(L,T,‖G‖,c_G,μ⋆⁻¹) (409) and C_stab(…,μ⋆⁻¹) (420), and at
  rank-closure by "Assumption (A4) then supplies β₁>0 when n>m and α,β₂>0 when m>n" (359–360) and
  the n=m dichotomy (362–363). The sentence of `3d0a2127` "At n = m the estimate is run through
  the branch with the larger available coercivity floor" is gone; the three cases are unchanged.
  The term: for all n, m ∈ ℕ and reals α, β₁, β₂ with the (A4) sign and rank conditions (as in
  `app_rank_cases`), 0 < (if m<n then β₁ else if n<m then min α β₂ else max β₁ (min α β₂)).
  Correspondence: the `if` is the three-case display (m<n is n>m); the conclusion is the
  positivity that μ⋆⁻¹ in 409 and 420 requires, which follows in each case from the (A4)
  conditions (n=m: either β₁>0, or α, β₂ > 0 by the dichotomy). Representation: a positivity the
  text presupposes stated as a clause, as decided earlier for this entry; no matrix G (the floor
  depends only on the constants and the rank regime); n, m unrestricted. The term does not say
  which branch is run at n=m, nor does the text any longer (see Findings); the clause does not
  need it. The docstring quotes the deleted phrase "the branch with the larger available
  coercivity floor" and uses `4fe69c21` numbering; the term is unaffected. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_rank_floor ed839d34f480cba1444f9097f8f188fe by=claude-author source=B:app:rank-closure@3104fbbd6c79fb9decd6047baf9270a0244ff5e7f4a669feec1398c7574ebd87 source=B:app:rank-floor@b4776ce9f5cb86fac4013821105a549dff961f00efcaf236253be29be5bedb1c -->

* `APosteriori.PaperSpec.prop_wp_exist` (`B:app:wp`). App 428–429: "We prove the existence
  assertion of Theorem 3.5 by the continuation method", with Theorem 3.5 (body 504–508): "Under
  Assumptions (A1)–(A4) and Convention 3.1, there is τ₀>0 such that for every τ<τ₀ the discrete
  Euler scheme admits a unique solution Θπ ∈ 𝒮π"; App 659–660 "proving existence in Theorem 3.5
  with τ₀ = τ_wp". The term: on the enlarged basis (`enlJoint 𝒢₀ D`, 𝒢₀ independent of the Lévy
  driver), for n, m ≥ 1, T > 0, coefficients C with `JointBorel` (§2.2), (A1) with ξ₀
  (`Assumption22`), (A2) with L (`Assumption23`), (A3) as `G.rank = min m n`, (A4) with G, α, β₁,
  β₂ (`Assumption25`): ∃ τ₀ > 0 such that for every N ≥ 1 with 0 < T/N, Convention 3.1 at the
  nodes with (L, β₁, β₂) and T/N < τ₀, there is a vector tuple over `levyL2GridDriversEnl` that
  `IsScheme` ∧ `Follows C T` (an exact discrete solution, coefficients read along its node
  states and laws) with X₀ = ξ₀ a.s. Correspondence: the existence half of Theorem 3.5, τ₀ chosen
  after the model as in "there is τ₀>0"; uniqueness is `thm_wp`'s. Representation: Convention 3.1
  with the constants of (A2), (A4) ("grid-independent constants", body 350–352) as in
  `prop_pert`; the solution space is the candidate class of `HVecCand` (𝒮π with admissible M).
  The passage is unchanged since `3d0a2127` in this respect. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_wp_exist ed839d34f480cba10cb10b350d73fffe by=claude-author source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->

* `APosteriori.PaperSpec.app_wp_homotopy` (`B:app:wp`). App 431–483: the homotopy (A.12) with
  b⁰ = −β₁G*y, σ⁰ = −β₁G*z, h⁰ = −β₁G*u, f⁰ = β₂Gx, g⁰ = Gx and ψ^λ = (1−λ)ψ⁰ + λψ; "By the
  triangle inequality, the interpolated coefficients satisfy Assumption (A2) uniformly in λ with
  (A.13) L′ := max{L,β₁‖G‖,β₂‖G‖,‖G‖}" (456–460); 𝓜(𝒢^λ) ≤ −β₁E[|G*δY|²+|G*δZ|²_F+‖G*δU‖²] −
  β₂E|GδX|² (466–474); "The terminal datum is coercive with constant (1−λ)+λα ≥ min{1,α} =: α_*"
  (476–477); "Hence Proposition 3.4 holds for every E_λ, uniformly in λ, with L replaced by L′ and
  α by α_*" (479–481). The term: under the hypotheses of `prop_wp_exist` and, for N ≥ 1,
  Convention 3.1 at (L, β₁, β₂), for every λ ∈ [0,1], with `Clam = (linearGenerator G β₁ β₂).interp
  C λ` (componentwise (1−λ)C⁰ + λC, terminal included; `linearGenerator` is exactly (A.12)'s
  right column) and L′ the max of (A.13): `JointBorel T Clam` ∧ (A2) for Clam with L′ ∧ (A4) for
  Clam with G, α_* = `min 1 α`, β₁, β₂ ∧ Convention 3.1 for Clam at (L′, β₁, β₂). Correspondence:
  the (A2) conjunct is (A.13) (interior sum form and terminal bound, L′ ≥ ‖G‖ for g⁰); the
  interior field of the (A4) conjunct is the 𝓜 display; its terminal field is the coercivity
  with α_*; its `Constants` field holds at (α_*, β₁, β₂) (α_* > 0 when α > 0, and α_* = 0 only
  with β₁ > 0). Representation: the hypotheses of Proposition 3.4 at every E_λ are stated, and
  the application of Proposition 3.4 itself (the estimate uniform in λ, "at most one solution",
  482–483) is the first part of `lem_contstep`, not this clause; joint Borel measurability and
  Convention 3.1 for Clam make explicit what "Proposition 3.4 holds for every E_λ" needs and the
  text leaves implicit; (A1) for Clam is neither printed nor stated. Checked by hand: each linear
  piece of C⁰ hits a different variable, so (1−λ)max{β₁,β₂}‖G‖ + λL bounds every channel by L′;
  terminal pairing (1−λ)E|GδX|² + λE⟨δg,GδX⟩ ≥ α_*E|GδX|². Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_homotopy ed839d34f480cba1875ce71299ffc4e6 by=claude-author source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->

* `APosteriori.PaperSpec.app_wp_linear_base_stab` (`B:app:wp`). App 557–563: "Thus E₀ has a
  unique solution for every square-integrable adapted source. For τ<τ⋆_stab, Proposition 3.4
  with the uniform constants of step (i), applied against the zero solution, gives
  ‖Θ‖²_{𝒮π} ≤ C(E|ξ₀|²+‖s‖²_src) with C independent of τ,N", τ⋆_stab being the threshold of
  Proposition 3.4 at L′, α_* (481). The term: ∃ τs Cs with `TwoSourceStability τs Cs` (the
  two-source form of Proposition 3.4, functions of (L,T,‖G‖,c_G,α,β₁,β₂) and the rank case), and
  for all such τs, Cs, under the hypotheses of `prop_wp_exist`, with τ⋆_stab = τs(L′,T,‖G‖,c_G,
  min 1 α,β₁,β₂, rank case) and K = Cs(same): on every grid N ≥ 1, (a) `GridWP` for the linear
  generator (for every source s and every square-integrable 𝓕₀-measurable datum a solution with
  that initial value, unique up to Dπ = 0), and (b) if Convention 3.1 holds for C and T/N <
  τ⋆_stab, every tuple solving the linear scheme with source s satisfies max E|X_k|² + max E|Y_k|² +
  Σ τ E‖Zv_i‖² + E|M_N|² ≤ K(E|X₀|² + s.pζ + s.normSq). Correspondence: (a) is the "unique solution
  for every source", on every grid as printed (the τ-restriction begins with the next sentence);
  (b) is the bound: the left side is (3.6) (`Zv` the pair (Z,U) in ℝᵈ ⊕₂ L²(ν), so its squared
  norm is |Z|²_F + ‖U‖²), the right side is E|ξ₀|² + E|ζ|² + 𝒫 = E|ξ₀|² + ‖s‖²_src by (3.8)
  (body 481–482; `normSq` sums χ, (γ,η) and φ), C = K independent of τ, N. Representation: the
  threshold and constant are those of every admissible choice of Proposition 3.4's functions, not
  one fixed choice; GridWP asks every initial datum (stronger than "E₀", which has ξ₀); the
  Convention 3.1 of C is a standing hypothesis of Theorem 3.5 the bound does not use. Not
  stated: "the same difference estimate makes … 𝓘₀ uniformly Lipschitz" (564–565), which
  `lem_contstep`'s level estimate carries. The docstring quotes "E|ζ|²+𝒫" of `3d0a2127` and
  cites Proposition 3.5 and Theorem 3.6; the term is unaffected. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_linear_base_stab ed839d34f480cba180e42475fa25beea by=claude-author source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->

* `APosteriori.PaperSpec.app_wp_complete` (`B:app:wp`). App 565–566: "The admissibility
  constraints on M are closed linear conditions in L², so 𝒮π is complete." Admissibility (body
  374–387): M₀ = 0, E_i[ΔM_i] = 0, E_i[ΔM_iΔW_iᵀ] = 0 and E_i[ΔM_i(∫a dÑ_i)ᵀ] = 0 for every
  𝓕_{t_i}-measurable a. The term: over any grid drivers with a complete integrand space H, (1)
  for coordinate processes Mʲ (each node in L²) with M_0ʲ = 0, E[ΔMᵢʲ | 𝓕ᵢ] = 0 and ⟨IᵢU,
  ΔMᵢʲ⟩_{L²} = 0 for every square-integrable 𝓕ᵢ-measurable U, converging node by node in L² to
  M′, the limit M′ has the same three properties; and (2) every sequence of `HVecCand`s that is
  Cauchy for Dπ converges in Dπ to some `HVecCand`. Correspondence: (1) is "closed … in L²"; (2)
  is "𝒮π is complete", Dπ(Θ,Θ′) = ‖Θ − Θ′‖²_{𝒮π} of (3.6). Representation: the conditional
  orthogonalities as orthogonality in L² to IᵢU over all 𝓕ᵢ-measurable integrands U (equivalent,
  U ranging over products with indicators of 𝓕ᵢ-sets), coordinatewise scalar M; the Lévy grid
  drivers an instance of the generic H (broader); completeness as sequential completeness for the
  squared distance, limits modulo a.s. equality. The sentence is as at `3d0a2127`. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_complete ed839d34f480cba1d8fad6b019e51ced by=claude-author source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->

* `APosteriori.PaperSpec.app_wp_full_tuple_complete` (`B:app:wp`). App 566: "so 𝒮π is
  complete", 𝒮π the product of (body 402–403) with the admissible M. The term: over any grid
  drivers with complete H, every sequence of `HVecCand`s (states, integrands and an admissible
  orthogonal M, the candidate class of 𝒮π) Cauchy for Dπ has a Dπ-limit in that class.
  Correspondence: the completeness of the full tuple space including the martingale component,
  in the squared 𝒮π distance of (3.6). Representation: as in `app_wp_complete` (generic H,
  sequential completeness, a.s. classes); it is the second conjunct of `app_wp_complete` stated
  alone. Unchanged at this revision. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_full_tuple_complete ed839d34f480cba1b6342a1646cc54e5 by=claude-author source=B:app:wp@cbc399524af874c6b367ad9b69f31e81b05c2877d5aa5cfc6eafefd4e7b8fe7b -->

* `APosteriori.PaperSpec.app_wp_finite_continuation` (`B:app:wp-steps`). App 657–659: "Starting
  from λ₀=0 and setting λ_{k+1}:=λ_k+min{c⋆,1−λ_k}, Lemma A.1 applies at every step and λ_k=1
  after ⌈1/c⋆⌉ steps". The term: for every c > 0 and every predicate WP on ℝ with WP 0 and the
  step property (λ ∈ [0,1], WP λ, 0 < c′ ≤ min(c, 1−λ) ⇒ WP(λ+c′), the conclusion of Lemma A.1
  with c⋆ = c): WP 1, WP(min(1, ic)) for all i ≤ ⌈1/c⌉, each step min(1,(i+1)c) − min(1,ic), i <
  ⌈1/c⌉, lies in (0, c], and min(1, ⌈1/c⌉c) = 1. Correspondence: λ_i = min(1, ic) is the closed
  form of the recursion (if λ_k = min(1,kc) then λ_k + min(c, 1−λ_k) = min(1,(k+1)c)); "applies at
  every step" is that each step lies in (0, min(c, 1 − λ_i)]; "λ_k = 1 after ⌈1/c⋆⌉ steps" is the
  last conjunct; WP 1 is well-posedness of E₁. Representation: well-posedness abstracted to a
  predicate, Lemma A.1 to its hypothesis; the sequence in closed form. Unchanged text. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_finite_continuation ed839d34f480cba1eb70df0815c207ec by=claude-author source=B:app:wp-steps@93ebaac768ebdd6b84bac56506de96cef8c9985a45004daca5b926297f2a6dc6 -->

* `APosteriori.PaperSpec.rem_lawplugin_sample_split` (`B:rem:lawplugin`). App 990–993: "Fix a
  realisation of the training and independent pilot data. The approximation rule and pilot
  statistics s^A are then fixed, while Θ̂ remains random on the evaluation space of Section 6.2,
  on which all laws, statistics and expectations below are taken"; §6.2 (body 1405–1406, 1411–1412)
  makes the scoring batch "independent of the training and pilot data" and says "Conditional on
  the trained parameters and the pilot statistics s^A, all laws and expectations refer to the
  fresh evaluation trajectories". The term: for probability spaces (Θ, Q), (Ξ, P) and a jointly
  measurable F : Θ → Ξ → ℝ integrable for Q ⊗ P, the conditional expectation of F(θ,x) given the
  first coordinate is θ ↦ ∫F(θ,x)dP(x), Q ⊗ P-a.e. Correspondence: θ is the realised (approximation
  rule, s^A), x the evaluation randomness, the product measure the printed independence; the
  conclusion is that, the realisation fixed, expectations are taken over the evaluation space
  only. Representation: a generic independence statement with no estimator in it; the
  realisation as a random element of an abstract measurable space. The docstring and the scope
  note still say "the realised candidate and pilot law" / "a frozen law" where the remark now
  freezes the statistic path s^A; the term names no law, so it is unaffected. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_lawplugin_sample_split ed839d34f480cba183f486fee2ee9818 by=claude-author source=B:rem:lawplugin@e66bd335ac90f9a4eb8fa0f9c0fdf91c94d116146d7b3434130f9c1ec2d45074 -->

* `APosteriori.PaperSpec.rem_exact_effectivity` (`B:app:exact-eff-proof`). App 1101–1127: "In the
  scalar state-law affine benchmark with deterministic jump profile h₀(e), let V_i := Ẑ_i − Z_i and
  H_i := Û_i − U_i be arbitrary square-integrable 𝓕_{t_i}-measurable integrands, with X,Y,M
  unchanged", A := Σ τE[|V_i|² + ‖H_i‖²], "σ = σ₀ − κ_F Z and h(e) = h₀(e) − κ_F U(e)", and
  "Dπ = A, Eπ = (1+κ_F²)A". The term: on the enlarged basis over a Lévy driver with d = 1 and any
  σ-finite ν, for every grid with τ = T/N > 0, all ā, c̄, Ḡ, β₁, β₂ ∈ ℝ, σ₀ and h₀ ∈ L²(ν), an exact
  discrete solution Θπ (`IsScheme`, `Follows` `benchCoeffs ν 1 ā c̄ Ḡ β₁ β₂ σ₀ h₀`, X₀ = ξ₀) and a
  candidate Θ whose X, Y, M agree a.s. with those of Θπ: Dπ(Θ,Θπ) = Σ τ E‖Ẑ_i − Z_i‖² and Eπ(Θ) =
  (1 + β₁²)·(the same sum). Correspondence: `benchCoeffs` at n = m = d = 1, G = 1 is the
  §6.1.1 benchmark (body 967–968; G⁺G = 1) with σ = σ₀ − β₁z, h = h₀ − β₁u, so β₁ = κ_F and the
  factor 1 + β₁² is the printed 1 + κ_F²; the candidate's integrand is the pair (Ẑ, Û) in ℝ ⊕₂
  L²(ν), so the sum is A; Θ ranging over all candidates with Θπ's X, Y, M is "arbitrary
  square-integrable integrands". Representation: the scalar benchmark with free ā, c̄, Ḡ, β₂, σ₀
  and no admissibility condition on the parameters, and h₀ any element of L²(ν) (the printed
  deterministic profile, and the single mark of §6.1.1, are instances), so broader in the data
  only; Eπ at the candidate's own laws with initial datum ξ₀. Checked: with X, Y, M fixed, b, f,
  g and the boundary residuals are unchanged, C_iˣ = κ_F S_i, C_iʸ = −S_i, max E|S_i|² = A by the
  conditional isometries. Docstring: "Remark 6.1" and "β₁" (`4fe69c21`); the term is unaffected.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity ed839d34f480cba1d08f37c2799d963e by=claude-author source=B:app:exact-eff-proof@736b2dd5cfc2a1b32ab3e135b762a7edf3b5b60250debeb5b3e9c69bff3c0af8 -->

* `APosteriori.PaperSpec.rem_exact_effectivity_ratio_corr` (`B:app:exact-eff-proof`). App
  1126–1127: "Dπ/Eπ = (1+κ_F²)⁻¹ (A>0)". The term: under the hypotheses of `rem_exact_effectivity`
  and A > 0, Eπ > 0 and Dπ/Eπ = 1/(1 + β₁²), β₁ = κ_F as there. Correspondence: the ratio display,
  with its condition A > 0; Eπ > 0 is what makes the quotient the printed one rather than Lean's
  x/0 = 0. Representation: as in `rem_exact_effectivity`. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity_ratio_corr ed839d34f480cba18513cc687a8742c2 by=claude-author source=B:app:exact-eff-proof@736b2dd5cfc2a1b32ab3e135b762a7edf3b5b60250debeb5b3e9c69bff3c0af8 -->

* `APosteriori.PaperSpec.rem_exact_effectivity_driver` (`B:app:exact-eff-proof`). App 1118–1127:
  "By the conditional increment isometries and Brownian–Poisson orthogonality, E|S_i|² = Σ_{j≤i}
  τE[|V_j|² + ‖H_j‖²]" and then Dπ = A, Eπ = (1+κ_F²)A. The term: for any `HGridDrivers` on
  ℝ ⊕₂ L²(ν) (increments isometric up to τ and orthogonal to the past) with τ = T/N, T ≥ 0, node
  σ-algebras inside a filtration 𝓕 (`LeFiltration`), and the same exact solution, candidate and
  `benchCoeffs` hypotheses as `rem_exact_effectivity`: Dπ = Σ τE‖Ẑ_i − Z_i‖² and Eπ = (1+β₁²)·(that
  sum). Correspondence: the identity, derived from exactly the two properties the passage
  invokes; the Lévy grid drivers of `rem_exact_effectivity` are one instance. Representation:
  broader driver class (the printed Brownian–Poisson driver an instance), β₁ = κ_F, data as in
  `rem_exact_effectivity`. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity_driver ed839d34f480cba1eb5bbcae4a8e7f03 by=claude-author source=B:app:exact-eff-proof@736b2dd5cfc2a1b32ab3e135b762a7edf3b5b60250debeb5b3e9c69bff3c0af8 -->

* `APosteriori.PaperSpec.app_inventory_admissible` (`B:app:inv-admiss`). App 1132–1164: "The
  benchmark satisfies Assumptions (A1)–(A4), so Theorem 4.1 applies. Take G=1 (n=m=d=1; Assumption
  (A3) holds with c_G=1)"; "Under Q,Q̄,R,Q_T,Q̄_T>0, Assumption (A4) holds with β₁=0,
  β₂=min{Q,Q̄}>0, α=min{Q_T,Q̄_T}>0". The term: for n ≥ 1, T > 0, R, Q, Q̄, Q_T, Q̄_T > 0, all κ, ā,
  σ₀, h₀ ∈ L²(ν), any σ-finite ν, and ξ₀ 𝓕₀-measurable in L²: the inventory coefficients
  (`inventoryCoeffs`: b = −κx − ā m_X − R⁻¹y, σ = σ₀, h = h₀, f = −κy − ā m_Y + Q(x − m_X) + Q̄ m_X,
  g = Q_T(x − 𝔟) + Q̄_T 𝔟, matching body 1580–1582) satisfy `JointBorel`, (A1) with ξ₀, (A2) with an
  explicit L, (A4) with G = 1, α = min(Q_T,Q̄_T), β₁ = 0, β₂ = min(Q,Q̄), rank 1 = min n n and
  s_min(1)⁻² = 1, Convention 3.1 on every grid with (L, 0, min(Q,Q̄)), (A6) (`AssumptionC1`) with
  L_μ = L, and the time regularity (A5) (`CoeffTimeRegular`). Correspondence: (A1)–(A4) and the
  printed constants are the first six conjuncts; with Convention 3.1 they are the hypothesis list
  of Theorem 4.1, so "Theorem 4.1 applies" is their composition with `thm_discrete`; κ, ā free
  is the absence of a restriction on the crowding parameters. Representation: G = I_n with scalar
  parameters (printed n = m = d = 1 an instance), general ν and h₀ ∈ L²(ν), an explicit L where
  the passage prints none; the (A6) and (A5) conjuncts go beyond this passage (A6 for every
  benchmark is printed at app 856–857, entry `B:ass:offdiag`), harmlessly stronger. The
  "Since n = m … Case B" sentence is read under `app_inventory_reported_constants`. Docstring:
  "Assumptions 2.2–2.5", "Assumption 2.4" (`4fe69c21`); the term is unaffected. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_admissible ed839d34f480cba15eea9ad66dcdc61b by=claude-author source=B:app:inv-admiss@72d30183fa618e9aeae22072ff642e04ef1fb660577ba9558259e8aeab474836 -->

* `APosteriori.PaperSpec.app_inventory_pairing` (`B:app:inv-admiss`). App 1135–1154: δb = −κδX −
  āx̄ − R⁻¹δY, −δf = κδY + āȳ − Q(δX − x̄) − Q̄x̄ (x̄ = E δX, ȳ = E δY), the cancellations, and
  E[⟨δb,δY⟩ + ⟨−δf,δX⟩] = −Q E|δX − x̄|² − R⁻¹E|δY − ȳ|² − Q̄x̄² − R⁻¹ȳ². The term: for real x, y
  ∈ L²(P)
  and all κ, ā, R, Q, Q̄, with mx = E x, my = E y: ∫[(−κx − ā mx − y/R)y + (κy + ā my − Q(x − mx) −
  Q̄ mx)x] = −Q Var x − R⁻¹ Var y − Q̄ mx² − R⁻¹ my². Correspondence: x, y are δX, δY; the integrand
  is the printed pairing with the printed δb and −δf; the right side is the display. Checked by
  hand: κ-terms cancel pointwise, ā-terms cancel in expectation, −E y²/R = −R⁻¹(Var y + my²).
  Representation: the scalar identity for arbitrary L² differences (the diagonal inputs are
  instances), no sign conditions (none is needed for an identity). Unchanged display. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_pairing ed839d34f480cba153320cf01165ca13 by=claude-author source=B:app:inv-admiss@72d30183fa618e9aeae22072ff642e04ef1fb660577ba9558259e8aeab474836 -->

* `APosteriori.PaperSpec.app_inventory_without_adjoint` (`B:app:inv-admiss`). App 1148–1149: "the
  second because the backward mean term is the adjoint of the forward crowding term; without this
  cancellation an additional restriction on ā would be required". The term: for T, R, Q̄ > 0 and
  ā² ≥ 4Q̄/R, the scalar inventory coefficients without the adjoint term
  (`inventoryCoeffsNoAdjoint`: f without −ā m_Y, otherwise as `inventoryCoeffs`) satisfy (A4) with
  G = 1 for no α, β₁, β₂. Correspondence: "would be required" read as: without the term,
  monotonicity fails for some ā under the cost positivity the passage assumes, so a restriction
  on ā is needed; the term gives the region ā² ≥ 4Q̄/R explicitly (the mean block −Q̄x̄² − āx̄ȳ −
  ȳ²/R is then not negative definite, while (A4) requires β₁ + β₂ > 0). Representation: the
  sentence as the failure statement on an explicit range; n = 1; κ, Q, Q_T, Q̄_T free.
  Unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_without_adjoint ed839d34f480cba146d481453f40eb5f by=claude-author source=B:app:inv-admiss@72d30183fa618e9aeae22072ff642e04ef1fb660577ba9558259e8aeab474836 -->

* `APosteriori.PaperSpec.app_inventory_beta1_forced` (`B:app:inv-admiss`). App 1156–1157: "The
  additive noise contributes no δZ- or δU-coercive terms, so β₁=0 is unavoidable." The term: for
  n ≥ 1, T > 0, a nontrivial integrand channel (d ≥ 1 or ν ≠ 0) and all parameters, if
  `inventoryCoeffs` satisfy (A4) with G = 1 and some α, β₁, β₂, then β₁ = 0. Correspondence:
  "unavoidable" as: no (A4) constants with β₁ > 0 exist (β₁ ≥ 0 is part of (A4)); the
  nontrivial channel is the reason the coercive terms would be needed (printed d = 1 satisfies
  it). Representation: general n, d, ν, h₀ ∈ L²(ν). The docstring also quotes a §6.2.4 sentence
  ("The forward jump size h₀ is independent of U, … branch") that is no longer printed; the term is
  unaffected. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_beta1_forced ed839d34f480cba1eab65638de5ee804 by=claude-author source=B:app:inv-admiss@72d30183fa618e9aeae22072ff642e04ef1fb660577ba9558259e8aeab474836 -->

* `APosteriori.PaperSpec.app_inventory_reported_constants` (`B:app:inv-admiss`). App 1157–1164:
  "Since n=m, the reliability estimate uses Case B with coercivity parameter min{α,β₂}" and "the
  parameters of Section 6.2.4 give β₂=min{1,0.8}=0.8 and α=min{0.9,0.7}=0.7", Case B being "m≥n with
  α,β₂>0 (G injective)" (app 361). The term: min(1, 4/5) = 4/5 ∧ min(9/10, 7/10) = 7/10 ∧ min(7/10,
  4/5) = 7/10 ∧ `GX (1 : 1×1)` injective. Correspondence: the two printed minima; the floor
  min{α,β₂} of Case B at the reported values, 0.7; the injectivity of G = 1 that Case B requires
  (with n = m = 1 and α, β₂ > 0 the other Case B conditions). Representation: "uses Case B with
  min{α,β₂}" read as Case B's conditions holding with that floor, evaluated; the evaluation 0.7 is
  not printed but is the printed min at the printed values (also μ⋆ = max{0, 0.7} of app 370).
  The new wording ("Case B" for "the G-injective case") changes no conjunct. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_reported_constants ed839d34f480cba1e8fe76fadd5ce22c by=claude-author source=B:app:inv-admiss@72d30183fa618e9aeae22072ff642e04ef1fb660577ba9558259e8aeab474836 -->

* `APosteriori.PaperSpec.rem_direct_benchmark_mono` (`B:rem:direct-benchmark-mono`). App
  1340–1366: M := [[κ_B + c̄, −|ā|√c_G/2], [−|ā|√c_G/2, κ_F]]; "By Sylvester's criterion, M is
  positive definite if and only if κ_B + c̄ > 0, (κ_B + c̄)κ_F > ¼ā²c_G"; "When M is positive
  definite, … Assumption (A4) holds with β₁ = min{κ_F,λ_min(M)}, β₂ = min{κ_B,λ_min(M)}, α = 1,
  provided κ_B ≥ 0, with κ_B > 0 when m > n, and ḡ ≥ 0". The term: (1) for every G and all ā, c̄,
  β₁, β₂, the 2×2 matrix [[β₂ + c̄, −|ā|√c_G/2], [·, β₁]] (c_G = s_min(G)⁻²) is `PosDef` iff 0 <
  β₂ + c̄
  ∧ ā²c_G/4 < (β₂ + c̄)β₁; (2) on any filtered probability space, for n, m ≥ 1, T > 0, G of full
  rank, β₁ > 0, β₂ ≥ 0, n < m → β₂ > 0, Ḡ ≥ 0 and ā²c_G/4 < (β₂ + c̄)β₁: λ_min := `benchLambdaMin`
  > 0 and `benchCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀` satisfies (A4) with G, α = 1, `min β₁ lam`, `min β₂
  lam`. Correspondence: β₁, β₂ of `benchCoeffs` are κ_F (feedback on Gᵀy, Gᵀz, Gᵀu) and κ_B (on
  Gx in f), so the matrix is the printed M with its (1,1) entry κ_B + c̄ and (2,2) entry κ_F; (1)
  is Sylvester's criterion; in (2), β₁ > 0 with the determinant condition is the positive
  definiteness of M (it forces κ_B + c̄ > 0), β₂ ≥ 0 / n < m → β₂ > 0 / Ḡ ≥ 0 are "provided κ_B ≥ 0,
  with κ_B > 0 when m > n, and ḡ ≥ 0" (Ḡ = ḡ), and `min β₁ lam`, `min β₂ lam` are the printed
  (A4) constants β₁, β₂. `lambdaMin2` is the smaller root of the 2×2 characteristic polynomial.
  Representation: (1) for every G (c_G = 0 if s_min = 0, harmless); full rank, (A3) of the
  benchmark, explicit; σ₀, h₀, ν general. The display 1350–1354 is a proof step. Docstring
  quotes the `4fe69c21` wording (β̂₁, β̂₂, "Assumption 2.5"); the term is unaffected. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_direct_benchmark_mono ed839d34f480cba1d5346d56f7467a81 by=claude-author source=B:rem:direct-benchmark-mono@ffc707a72830d8f54881fe3f5323eb3d52beb085a90e95dbfc74dc1e22367d94 -->

* `APosteriori.PaperSpec.tab_certcard_scalar` (`B:rem:direct-benchmark-mono`). App 1366–1371:
  "Every reported setting has κ_B > 0, ḡ > 0 and satisfies the criterion", the scalar settings of
  §6.1.1 (body 979–980, 1004) being κ_F = κ_B ∈ {1, 2, 0.3}, ā = c̄ = ḡ = 0.2, G = 1. The term:
  for T > 0, any σ-finite ν, σ₀, h₀ and β ∈ {1, 2, 3/10}, with λ := β + (1 − √2)/10: λ > 0 ∧
  `benchLambdaMin 1 (1/5) (1/5) β β` = λ ∧ (A4) for `benchCoeffs ν 1 (1/5) (1/5) (1/5) β β σ₀ h₀`
  with α = 1, β₁ = β₂ = λ ∧ β > 0 ∧ 1/5 > 0. Correspondence: positional (β, β) is κ_F = κ_B = β;
  λ_min of [[β + 0.2, −0.1], [−0.1, β]] is β + 0.1 − 0.1√2 (checked by hand: 0.9586, 1.9586,
  0.2586), so min{β, λ} = λ and the (A4) conjunct is Remark D.1's constants at these settings;
  λ > 0 is the criterion; β > 0 and 1/5 > 0 are κ_B > 0 and ḡ > 0. Representation: σ₀ arbitrary
  (covers σ₀ = 0 of body 1005), ν arbitrary (only c_G = 1 enters M). Renaming only since
  `3d0a2127`. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.tab_certcard_scalar ed839d34f480cba133cb38b53eab430e by=claude-author source=B:rem:direct-benchmark-mono@ffc707a72830d8f54881fe3f5323eb3d52beb085a90e95dbfc74dc1e22367d94 -->

* `APosteriori.PaperSpec.tab_certcard_rank_geometry` (`B:rem:direct-benchmark-mono`). App
  1366–1371: "Every reported setting has κ_B > 0, ḡ > 0 and satisfies the criterion … each vector
  rank case is checked with its own c_G = s_min(G)⁻²", the rank cases of §6.1.1 (body 984–1002):
  κ_F = κ_B = 1, ā = c̄ = ḡ = 0.15, G = (1, 0.5) (m=1, n=2), [[1, 0.3], [0.2, 1]], (1, 0.5)ᵀ (m=2,
  n=1). The term: those three matrices (Gwide 1×2, Gsquare 2×2, Gtall 2×1, the same entries) have
  rank 1, 2, 1, each satisfies (0.15)²c_G/4 < (1 + 0.15)·1 with its own c_G = s_min⁻², and 0 < 1,
  0 <
  3/20. Correspondence: full possible rank is (A3); the inequality is the determinant condition
  (κ_B + c̄)κ_F > ā²c_G/4 at κ = 1; κ_B + c̄ = 1.15 > 0 is the other half of the criterion,
  immediate;
  0 < 1 and 0 < 3/20 are κ_B > 0 and ḡ > 0. Checked: c_G = 0.8, 1.7719, 0.8 give 0.0045, 0.0100,
  0.0045 < 1.15. Representation: the matrices from the printed table (body 996–999, macros
  `vector.G.*`); the module docstring's "The manuscript does not print the three rank-case
  matrices" is stale (they are printed). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.tab_certcard_rank_geometry ed839d34f480cba1f821d495c5d2f2f7 by=claude-author source=B:rem:direct-benchmark-mono@ffc707a72830d8f54881fe3f5323eb3d52beb085a90e95dbfc74dc1e22367d94 -->

* `APosteriori.PaperSpec.rem_direct_benchmark_mono_floors` (`B:rem:direct-benchmark-mono`). App
  1367–1370: "For the reported feedback choices κ_F = κ_B = 1, 2, 0.3 at c_G = ν(E) = 1, the
  corresponding two-decimal lower bounds for λ_min(M) are 0.95, 1.95 and 0.25" (macros
  `apocert.betaOne/betaStrong/betaWeak`, `\monoBaseVal` etc. in figs/aposteriori_mono.tex). The
  term: with λ(β) = `benchLambdaMin 1 (1/5) (1/5) β β`: 0.95 ≤ λ(1) < 0.96 ∧ 1.95 ≤ λ(2) < 1.96 ∧
  0.25 ≤ λ(0.3) < 0.26. Correspondence: G = 1 is c_G = 1, couplings 0.2 the base setting, (β, β)
  = (κ_F, κ_B); λ(β) = β + (1 − √2)/10 = 0.9586, 1.9586, 0.2586. Representation: "two-decimal
  lower bound" read as the two-decimal truncation (a lower bound that is within 0.01), which is
  stronger than a mere lower bound with two decimals; the new wording prints the reading the
  clause already had. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_direct_benchmark_mono_floors ed839d34f480cba1f3401436164f15a3 by=claude-author source=B:rem:direct-benchmark-mono@ffc707a72830d8f54881fe3f5323eb3d52beb085a90e95dbfc74dc1e22367d94 -->

* `APosteriori.PaperSpec.rem_joint_admiss_lipschitz` (`B:rem:direct-benchmark-mono`). App
  1373–1384: "the mean map satisfies |m_X(μ) − m_X(ϱ)| ≤ W₂(μ,ϱ) and ‖G⁺G‖ ≤ 1, so Assumption (A2)
  holds with L := max{κ_F‖G‖, κ_B‖G‖, |ā| + |c̄|‖G‖, ‖G‖max{1,|ḡ|}}"; "only b,f,g change with the
  law,
  so Assumption (A6) holds with L_μ := max{|ā|, |c̄|‖G‖, |ḡ|‖G‖}"; "… and ω ≡ 0". The term: on any
  filtered probability space, for n, m ≥ 1, T > 0, every G, all ā, c̄, Ḡ, σ₀, h₀ and β₁, β₂ ≥ 0:
  `benchCoeffs` satisfies (A2) with L = max(max(β₁‖G‖, β₂‖G‖), max(|ā| + |c̄|‖G‖, ‖G‖max(1,|Ḡ|)))
  ∧ `AssumptionC1` (the (A6) bound of app 844–857 for b, σ, h, f and g) with L_μ ∧ ω(τ) = 0 for
  every τ. Correspondence: L and L_μ are the printed ones with β₁ = κ_F, β₂ = κ_B, Ḡ = ḡ;
  `timeModulus T C τ = 0` is ω ≡ 0 (B:eq:omega). Representation: the paragraph derives these
  without the monotonicity hypotheses, so the term asks only β₁, β₂ ≥ 0, the range in which the
  printed κ‖G‖ (not |κ|‖G‖) are Lipschitz constants; every G (not only full rank). Checked: the
  four interior channels sum to at most κ_F‖G‖(|δy|+|δz|+‖δu‖) + κ_B‖G‖|δx| + (|ā| + |c̄|‖G‖)W₂.
  Renaming only. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_joint_admiss_lipschitz ed839d34f480cba11fb4789a75cfc073 by=claude-author source=B:rem:direct-benchmark-mono@ffc707a72830d8f54881fe3f5323eb3d52beb085a90e95dbfc74dc1e22367d94 -->

* `APosteriori.PaperSpec.rem_joint_admiss` (`B:rem:direct-benchmark-mono`). App 1357–1384: (A4)
  with β₁ = min{κ_F,λ_min}, β₂ = min{κ_B,λ_min}, α = 1 under the provisos, (A2) with L, (A6) with
  L_μ, and "Time independence gives Convention 3.1 at every node and ω ≡ 0" (1384). The term:
  under the hypotheses of part (2) of `rem_direct_benchmark_mono` (full rank, β₁ > 0, β₂ ≥ 0, n <
  m → β₂ > 0, Ḡ ≥ 0, determinant condition): λ_min > 0 ∧ (A2) with L ∧ (A4) with G, 1, `min β₁
  lam`, `min β₂ lam` ∧ Convention 3.1 on every grid N with (L, min β₁ lam, min β₂ lam) ∧ (A6)
  (`AssumptionC1`) with L_μ ∧ ω ≡ 0. Correspondence: one set of constants supplying each printed
  hypothesis; "Convention 3.1 at every node" as the node conditions on every uniform grid with
  the same, grid-independent constants. Representation: as in the two clauses above; β₁, β₂ =
  κ_F, κ_B. Renaming only. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_joint_admiss ed839d34f480cba1c32a2491ca4778f8 by=claude-author source=B:rem:direct-benchmark-mono@ffc707a72830d8f54881fe3f5323eb3d52beb085a90e95dbfc74dc1e22367d94 -->

* `APosteriori.PaperSpec.rem_joint_admiss_every_t` (`B:rem:direct-benchmark-mono`). App 1384: "Time
  independence gives Convention 3.1 at every node", the node conditions of Convention 3.1 (body
  349–352) being the Lipschitz and monotonicity inequalities. The term: under the same hypotheses
  as `rem_joint_admiss`, (A2) with L ∧ (A4) with G, 1, min β₁ lam, min β₂ lam ∧ for every t ∈
  [0, T], `LipInteriorAt` at t with L ∧ `Mono27At` at t with (min β₁ lam, min β₂ lam).
  Correspondence: time independence makes the inequalities hold at every t, not only dt-a.e.,
  hence at every node of every grid. Representation: "every node" strengthened to every
  t ∈ [0,T] (the nodes t_i are such t). Unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_joint_admiss_every_t ed839d34f480cba189f2b9369017bdfd by=claude-author source=B:rem:direct-benchmark-mono@ffc707a72830d8f54881fe3f5323eb3d52beb085a90e95dbfc74dc1e22367d94 -->

* `APosteriori.PaperSpec.rem_fulllaw_dissipation_schur` (`B:rem:fulllaw-dissipation`). App
  1389–1415: the 4×4 M with rows (κ_B, −λ_X√c_G/2, 0, 0), (−λ_X√c_G/2, κ_F − λ_Y, −λ_Z/2,
  −λ_Uν(E)/2), (0, −λ_Z/2, κ_F, 0), (0, −λ_Uν(E)/2, 0, κ_Fν(E)); "For κ_F, ν(E) > 0 the diagonal
  (Z,U) block is positive definite, and eliminating it shows that M is positive definite if and
  only if the Schur complement … is, that is, κ_B > 0, κ_B[κ_F − λ_Y − (λ_Z² + λ_U²ν(E))/(4κ_F)] >
  λ_X²c_G/4". The term: for β₁ > 0, νE > 0, cG ≥ 0 and all λ's: [[β₁,0],[0,β₁νE]] is PosDef ∧
  (`fulllawDissipation β₁ β₂ νE cG …` PosDef ↔ S PosDef) ∧ (S PosDef ↔ 0 < β₂ ∧ λ_X²cG/4 < β₂[β₁ −
  λ_Y − (λ_Z² + λ_U²νE)/(4β₁)]), S the printed 2×2 Schur complement. Correspondence:
  `fulllawDissipation` has β₂ at (0,0) and β₁ in the three other diagonal places, so positional
  (β₁, β₂) = (κ_F, κ_B) and the matrix is the printed M; the three conjuncts are the three
  printed statements. Representation: c_G ≥ 0 explicit (for √c_G). Renaming only. Verdict:
  faithful.
  <!-- spec-review: APosteriori.PaperSpec.rem_fulllaw_dissipation_schur ed839d34f480cba15e22d336372ad5ed by=claude-author source=B:rem:fulllaw-dissipation@a635c084a9686000f7e1465d620dc313755028bc79b8485be7f74037eb60002a -->

* `APosteriori.PaperSpec.rem_fulllaw_dissipation_min_corr` (`B:rem:fulllaw-dissipation`). App
  1416–1422: "For the parameters of Section 6.1.2, κ_F = κ_B = ν(E) = c_G = 1 and
  (λ_X,λ_Y,λ_Z,λ_U) =
  (0.15, 0.10, 0.08, 0.06), the spectrum of M is {1,1,(38−√17)/40,(38+√17)/40}. Thus λ_min(M) =
  (38−√17)/40 ≥ 0.84" (`\flLamVal`, `\monoFullLawVal`). The term: `IsLeast (spectrum ℝ
  (fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06)) ((38 − √17)/40)` ∧ 0.84 < (38 − √17)/40.
  Correspondence: the least element of the spectrum is λ_min = (38−√17)/40; the strict bound
  implies the printed ≥ 0.84. Checked by hand: (0,0,3,−4) and, in the reduced 3×3 block on
  (e₀, e₁, (0,0,4,3)/5), (2,0,−3) are eigenvectors for 1; the other two have sum 1.9 and product
  0.891875 = 1427/1600, so (38 ± √17)/40; λ₋ ≈ 0.84692. Representation: strict for the printed
  ≥ (stronger); "Thus λ_min" as the least eigenvalue. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_fulllaw_dissipation_min_corr ed839d34f480cba10c6fe7f963a8d0cc by=claude-author source=B:rem:fulllaw-dissipation@a635c084a9686000f7e1465d620dc313755028bc79b8485be7f74037eb60002a -->

* `APosteriori.PaperSpec.fulllaw_certificate_assumption25` (`B:rem:fulllaw-dissipation`). App
  1389–1392: "The direct construction of Remark D.1 extends to the full-tuple benchmark of Section
  6.1.2: with the component means ordered v = …, the 4×4 dissipation matrix is M", i.e. positive
  definiteness of M yields (A4) as in Remark D.1 (α = 1, positive interior constants). The term:
  on any filtered probability space, for finite ν with ν(E) > 0, all T, β₁ > 0, β₂ > 0, λ's, σ₀,
  h₀: if `fulllawDissipation β₁ β₂ ν(E) 1 λ_X λ_Y λ_Z λ_U` is PosDef, then ∃ b₁, b₂ > 0 with (A4)
  for `correctedFullTupleCoeffs ν β₁ β₂ λ_X λ_Y λ_Z λ_U σ₀ h₀` at G = 1, α = 1, b₁, b₂.
  Correspondence: `correctedFullTupleCoeffs` is the printed benchmark (body 1138–1141: b = 𝔪 − κ_F
  y,
  σ = σ₀ − κ_F z, h = h₀ − κ_F u, f = κ_B x, g = x, 𝔪 = λ_X EX + λ_Y EY + λ_Z EZ + λ_U E∫U dν), with
  positional (β₁, β₂) = (κ_F, κ_B) as in `fulllawDissipation`; G = 1, so c_G = 1. "Extends" is read
  as the existence of positive constants for every admissible parameter set. Representation:
  existence of the constants (the remark's general sentence prints none; the explicit
  α = 1, β₁ = β₂ = 0.84 at the §6.1.2 parameters (1434–1437) is a new clause, not this one); κ_F,
  κ_B > 0 explicit; any finite ν of positive mass where §6.1.2 has ν(E) = 1. The pointer
  "Remark D.2 gives the corresponding full-tuple certificate" removed from Remark D.1 carried no
  clause. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.fulllaw_certificate_assumption25 ed839d34f480cba18b44bb63af641258 by=claude-author source=B:rem:fulllaw-dissipation@a635c084a9686000f7e1465d620dc313755028bc79b8485be7f74037eb60002a -->

## Findings

No proposition read here fails to state its printed text; all 27 readings are written. To look at:

1. `B:app:rank-floor` / `B:app:stab-closure`: at n = m the text no longer says which case is run.
   The printed C_abs(…, μ⋆⁻¹) and C_stab(…, μ⋆⁻¹) (app 409, 420) need the branch that attains
   μ⋆ = max{β₁, min{α,β₂}}; running Case A with a small β₁ gives constants in β₁⁻¹. The claim is
   achievable (choose the branch) but the choice is now implicit. `app_rank_floor` is unaffected
   (it asserts positivity only); the paper should restore one sentence.
2. Stale scope notes: `B:app:rank-floor` ("lines 205-365–372"; "presupposed by 'available
   coercivity floor' … (lines 409 and 261)" should read "by the dependence of C_abs, C_stab on
   μ⋆⁻¹ (lines 409 and 420)"; its title still says "Prop 3.5" and "the branch with the larger
   available floor"); `B:app:rank-closure` ("lines 215-374–396" → 374–396); `B:app:wp` (title:
   "scalar map nondecreasing and its invariant interval", "L_lin", "Prop 3.5"; note lists
   `app_wp_linear` for `app_wp_linear_base_stab` and still names `L_lin`); `B:app:wp-steps`
   ("(lines 568–583)" → line 568); `B:app:inv-admiss` (note names `app_inventory_cancellation`
   for `app_inventory_pairing`; title "satisfies 2.2-2.5"); `B:app:exact-eff-proof` (title in
   β₁ for κ_F); `B:rem:direct-benchmark-mono` (body of the note in β̂, β notation before its
   appended κ sentence); `B:rem:lawplugin` (note says `rem_lawplugin_sample_split` "reads it for a
   frozen law"; the remark now freezes s^A).
3. Docstrings at `4fe69c21`/`3d0a2127` numbering or wording on unchanged terms: `app_rank_floor`
   (quotes the deleted "branch with the larger available coercivity floor"), `app_rank_cases`,
   `app_wp_linear_base_stab` ("E|ζ|²+𝒫", Prop 3.5, Thm 3.6), `rem_exact_effectivity*` ("Remark
   6.1", β₁), `app_inventory_*` ("Assumptions 2.2–2.5"), `app_inventory_beta1_forced` (quotes a
   §6.2.4 sentence no longer printed), `rem_direct_benchmark_mono` (β̂₁, β̂₂),
   `rem_lawplugin_sample_split` ("realised candidate and pilot law"), and the module docstring of
   `PaperSpec/AppDCertificates.lean` ("The manuscript does not print the three rank-case
   matrices"; they are printed at body 990–1001). None changes a term.
4. Coverage within `B:app:wp`: "at most one solution in 𝒮π" for each E_λ (app 482–483) and "𝓘₀
   uniformly Lipschitz" (564–565) are carried only by the level estimate of `lem_contstep`, which
   is being restated now; its restatement should keep that first part.
5. Gap the triage also noted, true but not argued: "E₀ has a unique solution for every source"
   (557) on every grid; for τ ≥ τ⋆_stab uniqueness follows from the ansatz by backward induction,
   not from step (i). `app_wp_linear_base_stab` asserts it on every grid (GridWP), which is the
   printed claim.
6. Overlap: `rem_exact_effectivity_ratio_corr`, `app_inventory_admissible`,
   `app_inventory_beta1_forced`, `tab_certcard_*`, `rem_direct_benchmark_mono_floors`,
   `rem_joint_admiss*`, `rem_fulllaw_dissipation_min_corr` and
   `fulllaw_certificate_assumption25` are also attached to body or macro entries of T4–T6; these
   readings cover only the T7/T8 entries named in each bullet.
7. The new clause for (A4) with α = 1, β₁ = β₂ = 0.84 (app 1434–1437) and the pairing identity
   (1423–1432) are not yet stated; `fulllaw_certificate_assumption25` does not state them.
