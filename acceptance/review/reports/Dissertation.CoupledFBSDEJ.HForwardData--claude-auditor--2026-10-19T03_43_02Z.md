### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HForwardData
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 7c4cbbc20569f9c20000000000000000 (pl-fp-v1:2ca1baeaf741ce34fa5b75407ed37cd776a0282d5b33f2cee4628855f9003de4)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:30:42Z):
Reading of def:Dissertation.CoupledFBSDEJ.HForwardData.

Paper context (body.tex §3, l.323-490; Definition 3.2; Lemma 3.3; §3.4 Definitions 3.9-3.10):
uniform grid t_i = i tau, tau = T/N; filtration F_{t_i} (enlarged Brownian-Poisson basis);
increments Delta W_i in R^d, Delta N~_i(de) = N~((t_i,t_{i+1}],de); for an F_{t_i}-measurable
integrand pair (Z,U) in R^{m x d} x L2(nu;R^m) the stochastic increment
Z Delta W_i + int_E U Delta N~_i in R^m.
Exact discrete scheme, i = 0..N-1:
  Delta X_i = b_i tau + sigma_i Delta W_i + int_E h_i Delta N~_i,          X_0 = xi_0,
  Delta Y_i = -f_i tau + Z_i Delta W_i + int_E U_i Delta N~_i + Delta M_i,  Y_N = g(X_N, Law X_N),
coefficients at the nodes psi_i = psi(t_i, X_i, Y_i, Z_i, U_i, mu_i), mu_i = Law(X_i,Y_i,Z_i,U_i),
h_i in L2(nu;R^n). Tuple Theta = (X,Y,Z,U,M): X_i in R^n, Y_i in R^m, M_i in R^m for i <= N;
Z_i in R^{m x d}, U_i in L2(nu;R^m) for i < N; all F_{t_i}-adapted and square-integrable;
M admissible with M_0 = 0 (Def. 3.2: E_i[Delta M_i]=0, E_i[Delta M_i Delta W_i^T]=0,
E_i[Delta M_i (int a Delta N~_i)^T]=0 for all F_{t_i}-measurable L2 integrands a).
Candidate (Def. 3.9) need not satisfy the scheme; its coefficients are evaluated along it at
its own law; residuals C^X, C^Y, r_0^X, r_T^Y.
Equalities of random variables are a.s. (or in L2).

Paper notion: the forward part of a discrete tuple with its coefficient values: the state
(X_i)_{i<=N} in R^n, the drift values b_i in R^n, diffusion values sigma_i in R^{n x d}
(Frobenius), jump-coefficient values h_i in L2(nu;R^n) (possibly combined with sigma_i as
one integrand in R^{n x d} x L2(nu;R^n)), i < N.
Faithful Lean structure: a record with exactly these field types (random variables per grid
index into the paper's spaces with the paper's norms); no invariants needed in the record
itself (scheme equation, adaptedness, evaluation of b,sigma,h along the tuple are separate).
Comparison (verdict recorded 2026-10-19T03:39:59Z):
Lean context read (Dissertation/CoupledFBSDEJ/HGridHalves.lean:133-247, HGridTuple.lean:62-74,
HGridVector.lean:61-93, Aposteriori/HVecFollows.lean:123-151, Aposteriori/HVecNodeState.lean,
OneStep/L2IncrementStep.lean, and the uses in PaperSpec/B/Sec4.lean). The vector tuple is a
family of scalar coordinate halves over common drivers D : HGridDrivers μ N H; at the Lévy
drivers H = ℝᵈ ⊕₂ L²(ν) (LevyL2Integrand) and the integrand of backward coordinate c is
(row c of Z, coordinate c of U), of forward coordinate a is (row a of σ, coordinate a of h),
identified isometrically by integrandCoordEquiv (nodeState/zuAt). The Section 4 propositions
use D = levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ (hτ : 0 < T/N) N and add, beside IsScheme,
Follows C T and X_0 = ξ₀ a.e. as separate hypotheses.

Comparison for def:Dissertation.CoupledFBSDEJ.HForwardData (HGridHalves.lean:133-147).
Lean fields: X : Fin (N+1) → Ω → ℝ; b : Fin N → Ω → ℝ; s : Fin N → Ω → H; MemLp 2 of all;
X_i ℱ_i-strongly measurable, b_i, s_i ℱ_i-strongly measurable (i < N).
Against my reading: the forward state and the coefficient values of ONE forward coordinate a:
X^a_i (i ≤ N), b^a_i (i < N) and the combined forward integrand s^a_i = (row a of σ_i,
coordinate a of h_i) ∈ ℝᵈ ⊕₂ L²(ν) at the Lévy drivers; the vector (X, b, σ, h) is the family
over a (HVecTuple.fwd, xAt, evalB/evalS). Types and index ranges match; adaptedness and L²
are bundled (true for the paper's objects under its assumptions; evalAlong supplies them for
the coefficient values). No invariant is missing for the container.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) One scalar forward coordinate per record; the vector forward data is the family over
a : Fin n in HVecTuple. (2) σ_i and h_i are carried together as the combined forward
integrand s_i ∈ H (row a of σ_i, coordinate a of h_i at the Lévy drivers), isometric to the
paper's channels via integrandCoordEquiv. (3) L² and adaptedness are bundled as fields
(strong measurability for the augmented node σ-algebras). No change of meaning.
Disagreements with the author's review (shown 2026-10-19T03:42:46Z): No disagreement on the content. The review describes the forward coordinate half and the Euler
step correctly. Two remarks: the initial condition X_0 = ξ₀ is not part of HForwardData.IsScheme
(the Section 4 propositions impose it separately, which is correct); and I classify these units
"faithful with representation choices" (scalar coordinate; σ and h carried together as the
combined forward integrand s ∈ H).
