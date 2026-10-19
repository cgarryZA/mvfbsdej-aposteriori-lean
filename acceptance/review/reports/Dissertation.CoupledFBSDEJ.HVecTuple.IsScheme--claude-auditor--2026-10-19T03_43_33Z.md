### B:abstract, B:app:wp, B:cor:uniq, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:intro:equiv, B:prop:discerr, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HVecTuple.IsScheme
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash d0bfa353b77af8530000000000000000 (pl-fp-v1:ffa43d56920361e8a63ddd6967ea8a8b634a1a4c1de024eca5316b00eb6df28e)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:33Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:14Z):
Reading of def:Dissertation.CoupledFBSDEJ.HVecTuple.IsScheme.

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

Paper notion: the tuple solves the discrete Euler scheme (B:eq:dfwd)-(B:eq:dbwd): for all
i < N the forward step Delta X_i = b_i tau + sigma_i Delta W_i + int h_i Delta N~_i and the
backward step Delta Y_i = -f_i tau + Z_i Delta W_i + int U_i Delta N~_i + Delta M_i, with
the terminal condition Y_N = g(X_N, Law X_N) and the initial condition X_0 = xi_0, where the
coefficient values are evaluated along the tuple at its own law (with Follows). Faithful
predicate: conjunction of the forward and backward scheme equations (a.s.) for every
i < N, terminal condition, and (either here or in the propositions) X_0 = xi_0 and the
Follows identification. If X_0 = xi_0 or Follows are omitted here they must be imposed by
the propositions that mean "exact discrete solution".
Comparison (verdict recorded 2026-10-19T03:41:11Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecTuple.IsScheme (HGridVector.lean:88-93).
Lean: fwd : ∀ a, (Θ.fwd a).IsScheme; bwd : ∀ c, (Θ.bwd c).IsScheme.
Against my reading: the conjunction of the forward step relation (every coordinate a, every
i < N) and the backward step relation with terminal condition (every coordinate c, every
i < N), a.s.; coordinatewise this is exactly (B:eq:dfwd)-(B:eq:dbwd) without the initial
condition and without the coefficient identification. As my reading allowed, X_0 = ξ₀ and
Follows are imposed by the propositions (PaperSpec/B/Sec4.lean: Θπ.IsScheme → Θπ.Follows C T →
(∀ a, (Θπ.fwd a).X 0 =ᵐ ξ₀ a) → ...). M_0 = 0 and admissibility are in the halves.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Coordinatewise conjunction of the scalar forward and backward Euler relations (the vector
relations are their families over coordinates). (2) The initial condition X_0 = ξ₀ and the
coefficient identification (Follows) are not part of IsScheme; the propositions that mean
"exact discrete solution" add both explicitly. (3) Increments enter through a.e.-equal
representatives; equalities a.s. No change of meaning where used.
Disagreements with the author's review (shown 2026-10-19T03:43:19Z): No disagreement: IsScheme is the coordinatewise conjunction of the forward and backward Euler
relations. Note (not a disagreement) that it contains neither X_0 = ξ₀ nor the coefficient
identification; the propositions add both.
