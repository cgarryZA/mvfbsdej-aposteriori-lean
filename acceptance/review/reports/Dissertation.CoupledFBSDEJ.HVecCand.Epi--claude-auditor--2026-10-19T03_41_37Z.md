### B:abstract, B:def:Epi, B:discussion, B:eq:intro-epi, B:eq:intro-equiv, B:intro:equiv, B:prop:benchreg, B:prop:lawbridge, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:ssec:matched, B:ssec:rank, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel: Dissertation.CoupledFBSDEJ.HVecCand.Epi
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9d339a46aa27739b306889a8f666d864 (pl-fp-v1:a85e4a8d6e51945259e6af3c7f23c2e0015a63580992e1ef0dda3bdc315a18d4)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:37Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:41Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecCand.Epi (locked before any Lean).

Paper notion (Def 3.8, body.tex l.570-585; (1.3)): for a candidate Theta^ in S_pi, with the
coefficients evaluated along the candidate at its OWN law mu^_i := Law(X^_i, Y^_i, Z^_i, U^_i),
 r_0^X = X^_0 - xi_0,  r_T^Y = Y^_N - g(X^_N, Law(X^_N)),
 C_i^X = X^_{i+1} - X^_0 - sum_{j=0}^{i} ( b^_j tau + sigma^_j Delta W_j + int_E h^_j dNtilde_j ),
 C_i^Y = Y^_{i+1} - Y^_0 + sum_{j=0}^{i} ( f^_j tau - Z^_j Delta W_j - int_E U^_j dNtilde_j )
         - M^_{i+1},
 Epi = E|r_0^X|^2 + E|r_T^Y|^2 + max_{0<=i<=N-1} E|C_i^X|^2 + max_{0<=i<=N-1} E|C_i^Y|^2,
with psi^_j = psi(t_j, X^_j, Y^_j, Z^_j, U^_j, mu^_j), h^_j(e) = h(t_j, ..., e, mu^_j), t_j = j tau.
A faithful Lean Epi must have exactly these four terms with:
 * the sums inclusive of j = i (j from 0 to i) and C indexed i = 0..N-1 (max over i < N);
 * signs: C^X subtracts the forward increments; C^Y ADDS f tau and subtracts the Brownian and
   jump martingale increments and M^_{i+1};
 * the law argument of the interior coefficients = the law of the candidate's own 4-tuple
   (X,Y,Z,U) at node j (full-tuple law; a state-law-only version would be a specialisation),
   and the terminal law = Law(X^_N) under P;
 * coefficients evaluated at the node time t_j (left endpoint);
 * xi_0 the model's initial datum (a random variable), g the model's terminal datum;
 * squares of norms, expectations.
Edge cases: junk integrals for non-integrable terms (harmless under S_pi); laws as pushforward
measures (Measure.map) - if the random variable is not measurable, map gives 0 (junk) - harmless
for measurable candidates; max over i < N needs N >= 1 (paper's N >= 1).
Comparison (verdict recorded 2026-10-19T03:40:21Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecCand.Epi:
Epi C T xi0 = sum_a E(X_{a,0} - xi0_a)^2 + sum_c E(Y_{c,N} - g_c(X_N, Law X_N))^2
            + sup'_{i in Fin N} sum_a E (resX i a)^2 + sup'_{i in Fin N} sum_c E (resY i c)^2,
with [NeZero N]; evalG c = C.g (xAt N) (lawP2 mu (xAt N)) c; resX, resY the cumulative paths.
Against the reading:
 * Four terms with squared Euclidean norms as coordinate sums: yes.
 * r_0^X = X_0 - xi_0 with xi_0 the model's initial datum (argument): yes.
 * r_T^Y = Y_N - g(X_N, Law(X_N)), terminal law = law of the candidate's own X_N: yes (lawP2 is
   the image measure for square-integrable X_N; dirac 0 junk only for non-L^2, unreachable).
 * max over i = 0..N-1 (Fin N, nonempty by NeZero): yes.
 * C^X, C^Y: see resX/resY: inclusive sums j = 0..i, signs as printed, coefficients at node time
   t_j = gridPt T N j = j T/N, at the candidate's node state (X_j, Y_j, Z_j, U_j) and its OWN
   full-tuple law lawP2 mu (nodeState j) in P_2(H): yes.
 * Grid consistency: node times come from T and N, step weights from D.tau; every statement uses
   the drivers levyL2GridDriversEnl ... (hτ : 0 < T/N) N, whose tau is T/N, so they agree.
 * Junk branches: incr returns 0 if a coefficient evaluation is not square-integrable/adapted;
   the paper's statements assume (2.3) JointBorel and the nodewise Lipschitz bound, under which
   the evaluations are adapted and square-integrable (HVecFollows docs, adapted_evalS/memLp_evalS).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Squared Euclidean norms written as coordinate sums.
(2) Node times t_j = jT/N come from (T, N) while the step weight is D.tau; all statements
instantiate D with tau = T/N, so these coincide.
(3) Laws via lawP2 (image measure for square-integrable variables, dirac 0 otherwise) and
increments via HGridDrivers.incr (0 off its domain): the junk branches are unreachable for
candidates in S_pi and coefficients satisfying (2.3) and the nodewise Lipschitz bound, which the
paper's discrete results assume (Convention 3.1).
(4) Coefficients C are the model's (b, sigma, h, f, g) on the full tuple space with full-tuple law
argument; the jump/diffusion pair enters per forward coordinate as (sigma_{a.}, h_a).
Disagreements with the author's review (shown 2026-10-19T03:40:28Z): No disagreement on the formula. The review does not record the junk branches and the grid
bookkeeping that make it faithful: node times t_j = jT/N come from (T, N) while the step weight is
D.tau (consistent only because the statements instantiate the drivers with tau = T/N); laws are
lawP2 (dirac 0 for non-square-integrable variables) and the forward increments are
HGridDrivers.incr (0 off its domain), both unreachable for candidates in S_pi under (2.3) and the
nodewise Lipschitz bound.
