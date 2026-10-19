### B:abstract, B:def:Epi, B:discussion, B:eq:intro-epi, B:eq:intro-equiv, B:intro:equiv, B:prop:benchreg, B:prop:lawbridge, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:ssec:matched, B:ssec:rank, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel: Dissertation.CoupledFBSDEJ.HVecCand.resY
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 00e54a28cc5b4bef352e5f1672a4a0a6 (pl-fp-v1:10cd8c22835fda81562986a906af9c5e75ddb17c343be63fefc1b33e75326fdb)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:38Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:42Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecCand.resY (locked before any Lean).

The paper's backward residual. Two paper objects could be meant:
 (a) the terminal residual r_T^Y = Y^_N - g(X^_N, Law(X^_N)) (Def 3.8);
 (b) the backward cumulative residual path (3.5):
     C_i^Y = Y^_{i+1} - Y^_0 + sum_{j=0}^{i} ( f^_j tau - Z^_j Delta W_j
                                               - int_E U^_j(e) Delta Ntilde_j(de) ) - M^_{i+1},
     i = 0..N-1, f^_j = f(t_j, X^_j, Y^_j, Z^_j, U^_j, Law(X^_j,Y^_j,Z^_j,U^_j)).
Whichever it is, it must match exactly: for (a), the terminal law argument is Law(X^_N) (the
candidate's own terminal state law) and the index is N; for (b), the signs (+ f tau, - Z dW,
- int U dNtilde, - M^_{i+1}), the inclusive sum j = 0..i, the M term at i+1 (not M^_i or
Delta M^), and the candidate's own law. Note M^_0 = 0 makes "- M^_{i+1}" equal to
"- (M^_{i+1} - M^_0)"; a version subtracting M^_{i+1} - M^_0 would agree under M_0 = 0 (a harmless
choice only when M_0 = 0 is imposed). Shifted indexing harmless as for resX.
Comparison (verdict recorded 2026-10-19T03:40:21Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecCand.resY (meaning (b): the cumulative backward
residual path):
resY C T i c omega = Y_{c,i+1} - Y_{c,0} + cum (j |-> tau * evalF j c - incr j (Z c j)) (i+1)
                     - M_{c,i+1},
i.e. Y^_{i+1} - Y^_0 + sum_{j=0}^{i} (f^_j tau - Z^_j Delta W_j - int U^_j dNtilde_j) - M^_{i+1}
coordinatewise, with evalF j c = f(t_j, Theta_j, Law Theta_j)_c (own full-tuple law, node time) and
incr j (Z c j) = Z_{c.,j}.Delta W_j + int U_{c,j} dNtilde_j at the Levy step (Z c j is in incr's
domain by the structure fields, so no junk).
Signs (+ f tau, - martingale increments, - M_{i+1}), inclusive sum, M at i+1: as printed in (3.5).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Coordinatewise: one real residual per backward coordinate c.
(2) The Brownian and jump martingale terms enter as the single increment I_j(Z_{c.,j}, U_{c,j}) of
the Levy step, equal a.e. to Z_{c.,j} Delta W_j + int U_{c,j} dNtilde_j.
(3) The partial sum is cum ... (i+1) with cum exclusive, i.e. the printed sum j = 0..i; step
weight D.tau (= T/N in the statements).
Disagreements with the author's review (shown 2026-10-19T03:40:29Z): none
