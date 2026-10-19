### B:abstract, B:app:wp, B:cor:uniq, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:prop:discerr, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HBackwardData.M
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9f925abd1185e35d1658734e0904ab5e (pl-fp-v1:24b74648c56864d99e591496f391fb607a793f18aaced65b3a8a6828921b2531)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:40Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:30:25Z):
Reading of def:Dissertation.CoupledFBSDEJ.HBackwardData.M.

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

Paper notion: the fifth channel M = (M_i)_{i<=N}, the discrete Kunita-Watanabe orthogonal
martingale, R^m-valued, F_{t_i}-adapted, square-integrable, M_0 = 0, admissible (Def. 3.2).
Faithful field: an R^m-valued random variable per grid index i (Omega -> R^m, Euclidean),
defined for i <= N (values beyond N junk/unused). As a field projection it carries no
invariant; M_0 = 0 and admissibility must be imposed by the predicates/specs using it.
Comparison (verdict recorded 2026-10-19T03:39:32Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HBackwardData.M (HGridHalves.lean:158-159).
Lean: M : Fin (N+1) → Ω → ℝ, the orthogonal-martingale field of one backward coordinate,
with (in the record) MemLp 2, ℱ_i-adaptedness, M_0 = 0 a.e., martingale increments and
orthogonality to the step increments. Against my reading: per grid index i ≤ N a random
variable; scalar coordinate M^c of the paper's ℝᵐ-valued M (the vector is the family over c in
HVecTuple.bwd, whose Euclidean norm squared is the sum over c, as eMN uses). Projection
carries no invariants itself; the record supplies them. No junk (Fin (N+1) indexing).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — The field is one scalar coordinate of the paper's vector-valued object (indexed by the
backward/forward coordinate in HVecTuple); the vector is recovered as the family over the
coordinates with the Euclidean norm (sum of coordinate squares). Index ranges are exact
(Fin (N+1) or Fin N), so no junk values arise. No change of meaning.
Disagreements with the author's review (shown 2026-10-19T03:42:31Z): No disagreement. The review describes the field correctly; I classify it as "faithful with
representation choices" because it is one scalar coordinate (or the combined Brownian-jump
integrand of one coordinate) of the paper's vector object, recovered as the family over the
coordinates.
