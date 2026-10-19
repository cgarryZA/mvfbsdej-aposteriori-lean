### B:abstract, B:app:wp, B:cor:uniq, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:prop:discerr, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HVecTuple.Follows.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 03f84998fbcb61190000000000000000 (pl-fp-v1:295350b8dae73708c5166cc622b709f16ac9ecece2984c1a663a2bb344814345)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:33Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:14Z):
Reading of def:Dissertation.CoupledFBSDEJ.HVecTuple.Follows.mk.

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

Paper notion: none separately; constructor of the Follows predicate. Faithful iff its
arguments are exactly the defining identities of Follows (coefficient values = coefficients
evaluated along the tuple at its own law, i < N, plus terminal g).
Comparison (verdict recorded 2026-10-19T03:41:11Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecTuple.Follows.mk (HVecFollows.lean:143-147).
Lean: constructor of Follows from the four families of equalities (b, s, f, g). Against my
reading: exactly the defining identities of Follows, nothing else imposed. Same meaning and
representation choices as Follows.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Coordinatewise: each coordinate of b, f, g and the combined forward integrand
(row a of σ, coordinate a of h) via integrandCoordEquiv. (2) Equality of the data fields with
the evaluations as functions, not merely a.s.; harmless since the fields are data and a
follower with the same state exists (follows_following). (3) The grid time is gridPt T N i
with T a parameter of Follows; the propositions instantiate the drivers at τ = T/N, so the
nodes agree. (4) The law is lawP2 μ (nodeState i), the genuine law for the always-L² node
state. No change of meaning.
Disagreements with the author's review (shown 2026-10-19T03:43:19Z): One qualification of the review's last clause: a tuple that solves the scheme (IsScheme) and
follows C (Follows C T) is an exact discrete solution only together with the initial condition
X_0 = ξ₀ and with drivers whose step is τ = T/N (Follows evaluates at gridPt T N i with T a free
parameter); the Section 4 propositions supply both (levyL2GridDriversEnl at hτ : 0 < T/N, and
(Θπ.fwd a).X 0 =ᵐ ξ₀ a), so the propositions are right. Otherwise no disagreement; equality of
the fields with the evaluations is everywhere (stronger than a.s.), harmless since a follower
always exists (follows_following).
