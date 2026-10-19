### B:abstract, B:app:wp, B:cor:uniq, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HVecTuple.evalB
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 04b3cad50987a2d62db5b4fa9836573b (pl-fp-v1:c13a600f22b0198bbffa5a519c03acadbd6b96babe76643715ff8ba49ce74471)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:33Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:14Z):
Reading of def:Dissertation.CoupledFBSDEJ.HVecTuple.evalB.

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

Paper notion: the backward coefficient evaluation along the tuple ("evalB" = evaluate the
Backward data / or evaluate b): given the model coefficients, the tuple's backward data with
f_i := f(t_i, X_i, Y_i, Z_i, U_i, mu_i), mu_i = Law(X_i,Y_i,Z_i,U_i), i < N, and terminal
value g(X_N, Law(X_N)) (or, if it evaluates the drift b, b_i := b(t_i, Theta_i, mu_i)).
Faithful definition: exactly this evaluation at the node t_i = gridPt i, at the tuple's OWN
law (the law of the interior 4-tuple as a measure on H; the terminal law of X_N alone), with
the paper's index ranges. Pitfalls: evaluating at a different time (t_{i+1}), at a law of
only part of the tuple when the coefficient takes the full-tuple law, or at a junk law when
the tuple is not measurable.
Comparison (verdict recorded 2026-10-19T03:41:11Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecTuple.evalB (Aposteriori/HVecFollows.lean:123-125).
Lean: evalB Θ C T i a ω = C.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i)) a.
Against my reading (the alternative "evaluates the drift b"): b_i = b(t_i, Θ_i, μ_i), here its
coordinate a, at the node t_i = gridPt T N i (not t_{i+1}), the node state
Θ_i = (X_i, Y_i, Z_i, U_i) ∈ H (nodeState: xAt/yAt at i, zuAt i), and the law of the whole
interior 4-tuple as a P₂(H) law (lawP2; the node state is always L², memLp_nodeState, so the
Dirac junk branch never applies). Index i < N. Coefficient b is the model's Coeffs.b (full
tuple law argument). Pitfalls of my reading are avoided.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Coordinate a of the ℝⁿ-valued drift (the vector is the family over a). (2) The node time
is gridPt T N i with T a parameter; the propositions use drivers with τ = T/N, so it is t_i.
(3) The law is lawP2 μ (nodeState i), which is the genuine law because node states of an
HVecTuple are square integrable. No change of meaning.
Disagreements with the author's review (shown 2026-10-19T03:43:19Z): No disagreement: evalB is b(t_i, Θ_i, Law Θ_i)_a with t_i = gridPt T N i and the law lawP2 of the
(always square-integrable) node state, so no junk Dirac law arises. Classified "faithful with
representation choices" (coordinate a; node time through the parameter T, matched to the
drivers' τ = T/N by the propositions).
