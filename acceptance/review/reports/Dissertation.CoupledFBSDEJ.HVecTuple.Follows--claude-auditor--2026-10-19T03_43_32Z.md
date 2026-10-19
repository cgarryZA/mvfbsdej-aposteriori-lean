### B:abstract, B:app:wp, B:cor:uniq, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:prop:discerr, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HVecTuple.Follows
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 60763655de362e6f0000000000000000 (pl-fp-v1:af9043ea246844860271108b6b23f633a81a37a0c2a84be2e8b500acbe393d94)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:32Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:14Z):
Reading of def:Dissertation.CoupledFBSDEJ.HVecTuple.Follows.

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

Paper notion (name suggests: the tuple's coefficient data "follow" the model coefficients):
the stored coefficient values equal the model's coefficients evaluated along the tuple at its
OWN law: b_i = b(t_i, X_i, Y_i, Z_i, U_i, Law(X_i,Y_i,Z_i,U_i)), likewise sigma_i, h_i (as
L2(nu;R^n)-valued, h(t_i,Theta_i,e,mu_i)), f_i, for i < N, and g = g(X_N, Law(X_N)). The law
is the law of the interior tuple (full-tuple law in P2(H)), the terminal law that of X_N.
Faithful predicate: exactly these identities (a.s. or pointwise in omega), with the law the
pushforward of P under the tuple at node i (not an arbitrary measure); for all i < N.
Comparison (verdict recorded 2026-10-19T03:41:11Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecTuple.Follows (Aposteriori/HVecFollows.lean:143-151),
with evalB/evalS/evalF/evalG (l.123-141), nodeState/xAt/zuAt (HVecNodeState.lean), lawP2.
Lean: ∀ i a, (fwd a).b i = evalB C T i a; ∀ i a, (fwd a).s i = evalS C T i a;
∀ i c, (bwd c).f i = evalF C T i c; ∀ c, (bwd c).g = evalG C c; where
evalB i a ω = C.b (gridPt T N i) (nodeState i ω) (lawP2 μ (nodeState i)) a,
evalS i a ω = integrandCoordEquiv (σ, h)(gridPt T N i, nodeState i ω, lawP2 μ (nodeState i)) a,
evalF analogously with f, evalG c ω = C.g (xAt N ω) (lawP2 μ (xAt N)) c.
Against my reading: the coefficient values equal the model's coefficients at the node t_i,
the node state Θ_i = (X_i, Y_i, Z_i, U_i) and its OWN law (full interior-tuple law in P₂(H));
terminal g(X_N, Law X_N): exactly. The law is lawP2, the genuine pushforward since node states
of an HVecTuple are square integrable (memLp_nodeState), so the Dirac junk branch never
applies. The forward integrand is (row a of σ, coordinate a of h) via integrandCoordEquiv, the
coordinate form of (σ_i, h_i). All i < N, all coordinates. Equalities are of functions
(everywhere), stronger than a.s., but the fields are data and a follower with the same state
always exists (follows_following), so no case is lost. The time is gridPt T N i with T a
parameter: consistency with the drivers' τ = T/N is supplied by the propositions, which take
D = levyL2GridDriversEnl at hτ : 0 < T/N.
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
