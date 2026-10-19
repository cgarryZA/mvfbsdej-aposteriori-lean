### B:rem:direct-benchmark-mono: Dissertation.PaperSpec.B.rem_direct_benchmark_mono
Pins: manuscript B None; project 6efd2a07b85a65093cd1b04064154b61a877b18a; hash ed839d34f480cba1e75efbd3a7d95373 (pl-fp-v1:841d9e947e69702ca3a49671555783a5f717a0ef3b7011a3b898d1b6b841b92c)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T08:06:13Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T07:45:37Z):
# Reading: spec:Dissertation.PaperSpec.B.rem_direct_benchmark_mono (Remark D.2: determinant
# criterion and the terminal/interior monotonicity bounds)

Setting: linear benchmark of Sec. 7.1.1 in general dimensions n, m, d with G in R^{m x n} of
full rank (c_G = s_min(G)^{-2}, G^+ Moore-Penrose):
 b = abar G^+G E X - beta1 G* y, sigma = sigma0 - beta1 G* z, h(e) = h0 - beta1 G* u(e),
 f = beta2 G x + cbar G E X, g = G x + Gbar G E X  (state-law: only the mean of X enters).
Inputs: diagonal pairs (Theta, Law Theta), (Theta', Law Theta') of square-integrable random
tuples (the inequalities are in expectation; deterministic inputs are only the worst case of
the cross term, not the scope of the claim). Terminal inputs X_T, X'_T in L^2(F_T; R^n).

The remark claims:
 (a) terminal monotonicity with alpha = 1: E<dg_T, G dX_T> >= E|G dX_T|^2, because the extra
     term is Gbar |G E dX_T|^2 >= 0 (so it needs Gbar >= 0; the benchmark has Gbar = 0.2);
 (b) interior: the backward mean contribution is -cbar |G E dX|^2 <= 0 (needs cbar >= 0), the
     only indefinite term is abar <G^+G E dX, G* E dY>, bounded using
     |G^+G E dX|^2 <= c_G E|G dX|^2; it is controlled by positive definiteness of
     M = [[beta2 + cbar, -abar sqrt(c_G)/2], [-abar sqrt(c_G)/2, beta1]] together with the
     beta1-coercive Z,U terms; so Ass. 2.5 (interior) holds (with constants, per Remark D.4,
     betahat_i = min(beta_i, lambda_min(M)) -- D.2 itself says "hence Assumption 2.5");
 (c) determinant criterion: with both diagonal entries positive (beta1 > 0, beta2 + cbar > 0),
     M positive definite <-> (beta2 + cbar) beta1 > abar^2 c_G / 4;
 (d) all reported settings satisfy it (covered by the floors clause, unit _floors, for the
     scalar ones).
A faithful statement for this clause: for all dimensions, full-rank G, parameters with
beta1 > 0, beta2 >= 0 (or beta2 + cbar > 0), cbar >= 0, Gbar >= 0, abar real:
 (c) PD(M) <-> det condition; (a) terminal inequality with alpha = 1 for all square-integrable
 X_T, X'_T (on a probability space; laws induced); (b) under the det condition, the interior
 monotonicity inequality of Ass. 2.5 holds for all diagonal input pairs (random, with their own
 laws) with nonnegative constants beta1', beta2' meeting Ass. 2.5's constraints (e.g.
 min(beta_i, lambda_min)); the constants should be explicit or at least exist with the
 constraint set (alpha + beta1' > 0, beta1' + beta2' > 0, beta1' > 0 if m < n,
 alpha, beta2' > 0 if m > n).
Narrower if: only deterministic inputs; only the scalar case m=n=d=1; only fixed parameters;
only one of (a),(b),(c). Mismatched if the inequality form differs from Ass. 2.5 (e.g. the
pairing sign or the G-weights). Broader is fine (e.g. the bound for general abar sign).
Comparison (verdict recorded 2026-10-19T07:56:36Z):
# Comparison: rem_direct_benchmark_mono (Remark D.2)

Lean: PaperSpec/B/AppDAdmissibility.lean:53-79. Two conjuncts.

(1) Determinant criterion. For all n, m, G, abar, cbar, beta1, beta2 with beta1 > 0 and
beta2 + cbar > 0 ("both diagonal entries being positive"): the matrix
!![beta2 + cbar, -abar sqrt(c_G)/2; -abar sqrt(c_G)/2, beta1] with c_G = (sMin G ^ 2)^{-1} is
PosDef <-> abar^2 c_G / 4 < (beta2 + cbar) beta1. Exactly the printed "positive definiteness is
exactly the determinant condition". (sMin is the smallest singular value: sqrt of the least
eigenvalue of G^T G for n <= m, of G G^T for m < n - the paper's s_min(G) for full-rank G; for a
rank-deficient G the junk c_G = 0^{-1} = 0 makes the iff a trivially true extra case.)

(2) Monotonicity bounds. Over an ARBITRARY filtered probability space (F, P) (the paper's is the
standing basis; broader), any sigma-finite countably generated nu, any n, m >= 1, d, T > 0, any
G of full rank (G.rank = min m n), any sigma0, h0, and parameters with beta1 > 0, beta2 >= 0,
(n < m -> beta2 > 0), cbar >= 0, Gbar >= 0 and the determinant condition:
 lam := benchLambdaMin = lambdaMin2 (beta2 + cbar) (-abar sqrt(c_G)/2) beta1
     = ((p + r) - sqrt((p - r)^2 + 4 q^2))/2 - the smallest eigenvalue of the printed matrix;
 0 < lam, and Assumption25 F P T G 1 (min beta1 lam) (min beta2 lam) (benchCoeffs ...):
 - terminal inequality E<dg, G dX_T> >= 1 * E|G dX_T|^2 for all F_T-measurable L^2 X_T, X'_T
   (the printed "terminal inequality holds with alpha = 1", which needs Gbar >= 0: hypothesis);
 - interior inequality (2.7) for a.e. t over all pairs in D_t (random F_t-measurable L^2 tuples
   with their own laws, expectations, integrability of the pairing) with constants
   min(beta1, lam), min(beta2, lam) - the printed "satisfy this condition and hence
   Assumption 2.5", with Remark D.4's explicit constants (stronger than "some constants");
 - the admissible-constant constraints (Constants): with alpha = 1 and lam > 0 they hold, and
   the m > n clause needs beta2 > 0 - hence the hypothesis (n < m -> 0 < beta2). The printed
   claim covers the reported settings, all with beta1 = beta2 > 0, cbar = Gbar = 0.2 >= 0, so the
   sign hypotheses lose no printed case (and cbar >= 0, Gbar >= 0 are the "favourable signs").
benchCoeffs is the printed benchmark (b = abar G^+G m_X - beta1 G^T y, sigma = sigma0 - beta1
G^T z, h = h0 - beta1 G^T u, f = beta2 G x + cbar G m_X, g = G x + Gbar G barycentre).

Witness rem_direct_benchmark_mono_hypotheses: G = 1 of rank 1, beta1 = 1 > 0, beta2 + cbar =
1 + 1/5 > 0, and the determinant condition at abar = 1/5 - the base reported setting. The
remaining hypotheses of (2) (T > 0, signs) are trivially met there. Not vacuous.

Claimed at this revision: yes (Remark D.2, appendices.tex:1103).

Verdict: broader (arbitrary filtered probability space, all dimensions/ranks, all parameters
meeting the hypotheses, explicit constants).
Witness: —
Verdict: broader — Broader than printed: (2) is stated over every filtered probability space (F, P), every mark
space, all n, m >= 1, d, T > 0, every full-rank G and all parameters with beta1 > 0, beta2 >= 0
(beta2 > 0 if n < m), cbar, Gbar >= 0 and the determinant condition, and gives the explicit
constants alpha = 1, min(beta_i, lambda_min) (Remark D.4) rather than only "Assumption 2.5 holds".
The printed claim is the instance F := the standing enlarged filtration, nu := the single unit
mark, T := 1, sigma0 = h0 := 0.5, abar = cbar = Gbar := 0.2, beta1 = beta2 in {1, 2, 0.3} at
G = 1 (c_G = 1), and beta1 = beta2 = 1 with the rank-regime matrices G (c_G = s_min(G)^{-2}).
Conjunct (1), the determinant criterion, is stated in the printed generality.
Disagreements with the author's review (shown 2026-10-19T08:06:06Z): none
