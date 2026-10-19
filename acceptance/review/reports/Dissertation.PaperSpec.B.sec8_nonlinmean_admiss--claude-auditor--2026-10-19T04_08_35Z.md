### B:conv:nodewise, B:ssec:nonlinear-mean: Dissertation.PaperSpec.B.sec8_nonlinmean_admiss
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1e2a18446e6d5ff75 (pl-fp-v1:3b7f8ed0afac67f2c6cd7462c253591ab1a59c78849191edea50739a0ee0c092)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:08:35Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:44:22Z):
# Reading: spec sec8_nonlinmean_admiss — nonlinear-mean benchmark satisfies Assumptions 2.2-2.5
# (with the base scalar floor) and Convention 3.1 on every grid

Paper (body.tex 1605-1621; Convention 3.1 at 361-370; Remarks B:rem:direct-benchmark-mono,
B:rem:joint-admiss). Benchmark: scalar n = m = d = 1, G = 1, T = 1, X_0 ~ N(0.75, 1) (so
xi_0 in L^2(F_0)), m = E[X], unit-rate Poisson noise (single mark, nu(E) = 1):
  b = 0.2 m - y,  sigma = 0.5 - z,  h = 0.5 - u,  f = x + 0.2 m + lambda tanh(m/0.5),
  g = x + 0.2 m,  lambda in {0, 1}.
For lambda = 0 this is the base scalar linear benchmark (beta_1 = beta_2 = 1, abar = cbar = Gbar
= 0.2, sigma_0 = h_0 = 0.5), whose monotonicity floor is lambda_min of [[1.2, -0.1], [-0.1, 1]]
(certified 0.95). The tanh term is globally Lipschitz (constant 2 lambda in m) and contributes
-lambda (m_1 - m_2)(tanh(m_1/0.5) - tanh(m_2/0.5)) <= 0 to the interior pairing, so "the base
monotonicity bound is preserved".

Clause: the benchmark (for lambda in {0,1}) satisfies
 * Assumption 2.2 (xi_0 in L^2(F_0); origin values b(.,0,delta_0) = 0, sigma = 0.5, h = 0.5,
   f(.,0,delta_0) = 0 in L^2(0,T));
 * Assumption 2.3 (Lipschitz, some L, e.g. including 2 lambda for the tanh term; terminal part
   for g);
 * Assumption 2.4 (G = 1 full rank, c_G = 1);
 * Assumption 2.5 with alpha = 1 (terminal: E<dg, dX> = E|dX|^2 + 0.2(E dX)^2) and interior
   constants equal to the floor of the scalar base benchmark (beta_1' = beta_2' = min(1,
   lambda_min) or the certified 0.95 — "with the floor of the scalar benchmark"), satisfying the
   side conditions;
 * Convention 3.1: the coefficients are time-independent, so the interior inequalities of 2.3
   and 2.5 hold at EVERY t in [0,T], hence at every node of every grid, with grid-uniform
   constants.
What a faithful formal statement must contain: both lambda = 0 and lambda = 1 (or all lambda >= 0,
broader and harmless; NOT negative lambda), the exact coefficients above with the law through
the mean of X, the full set 2.2-2.5 (not only monotonicity), the monotonicity constants being
those of the base benchmark (same for lambda = 0 and 1), and the nodewise/every-t form required by
Convention 3.1 (for all N, all nodes, constants independent of N). The pairs range over genuine
diagonal inputs (random tuples with own laws) on the standing basis. Narrower if only some
assumptions are covered, a different (smaller) floor is used without saying, or only lambda = 1.
Comparison (verdict recorded 2026-10-19T04:01:57Z):
# Comparison: spec sec8_nonlinmean_admiss vs reading r40

Lean (PaperSpec/B/Sec8NonlinearMean.lean:72-89): for every filtered probability space, every
FINITE countably generated mark measure nu, every T > 0, lam >= 0 and xi_0 in L^2(F_0; R), with
C = nonlinMeanCoeffs nu lam and lamF = 1 + (1 - sqrt 2)/10:
  JointBorel T C, Assumption22 with xi_0, Assumption23 with L = 1 + 2 lam, Assumption25 with
  G = 1, alpha = 1, beta_1 = beta_2 = lamF, Convention31 on every grid N with (L, lamF, lamF),
  AssumptionC1 with L_mu = L, and timeModulus = 0.
nonlinMeanCoeffs = benchCoeffs (G = 1, abar = cbar = Gbar = 1/5, beta_1 = beta_2 = 1,
sigma_0 = 1/2, h_0 = the constant 1/2 in L^2(nu)) with the driver term lam tanh(m_X / (1/2)) added
to f: b = 0.2 m - y, sigma = 0.5 - z, h = 0.5 - u, f = x + 0.2 m + lam tanh(m/0.5), g = x + 0.2 E X —
exactly §8.2.2's coefficients.
Against r40:
* Assumptions 2.2, 2.3, 2.5 (with the terminal part, alpha = 1) and (2.3) joint Borel: present.
  Assumption 2.4 (G full rank) is not restated; with G = 1 it is the trivial fact rank 1 = 1 —
  harmless omission.
* "with the floor of the scalar benchmark": lamF = 1 + (1 - sqrt 2)/10 = 1.1 - 0.1 sqrt 2 is exactly
  lambda_min of the base dissipation matrix [[1.2, -0.1], [-0.1, 1]] (certified 0.95 in the paper),
  so beta_1' = beta_2' = min(1, lambda_min) = lamF, the same for every lam: "the base monotonicity
  bound is preserved". OK.
* Convention 3.1 "on every grid, time-independently": Convention31 for all N (interior bounds at
  every node t_i, i < N, with constants independent of N) and zero time modulus. OK.
* L = 1 + 2 lam accounts for the tanh term (Lipschitz 2 lam in m). OK.
* Generality: lam >= 0 (the paper's lam in {0,1}; negative lam correctly excluded), any finite nu
  (paper: unit-rate single mark), any square-integrable F_0-measurable xi_0 (paper: N(0.75, 1)),
  any T > 0 (paper: T = 1), any filtered probability space — broader.
* Extra conclusions (Assumption C.1, zero modulus) are true additions, harmless.
* Witness: shows 0 < T = 1, lam in {0, 1} and xi_0 = 0 measurable/L^2 — hypotheses satisfiable
  (all hypotheses are elementary).
Verdict: broader.
Witness: —
Verdict: broader — Broader than the printed benchmark: stated for every lam >= 0 (paper: lam in {0,1}), every finite
mark measure nu (paper: unit-rate single mark), every T > 0 (paper: T = 1), every square-integrable
F_0-measurable initial datum (paper: X_0 ~ N(0.75, 1)) on any filtered probability space.
Instantiation giving the printed claim: lam = 0 and lam = 1, nu = the Dirac mass at the single
mark, T = 1, xi_0 with law N(0.75, 1) on the standing basis; then the benchmark satisfies (2.3),
Assumptions 2.2, 2.3 (L = 1 + 2 lam), 2.5 with alpha = 1 and the base floor beta_1 = beta_2 =
1 + (1 - sqrt 2)/10 (lambda_min of the base 2x2 dissipation matrix), and Convention 3.1 on every
grid. Assumption 2.4 (G = 1 of full rank) is trivial and not restated.
Disagreements with the author's review (shown 2026-10-19T04:08:29Z): Agreement on the content. On classification, the proposition is broader than the printed
benchmark. It covers every lam >= 0 (paper: lam in {0,1}), every finite mark measure (paper: a
unit-rate single mark), every T > 0 (paper: T = 1) and every square-integrable F_0-measurable
initial datum (paper: X_0 ~ N(0.75, 1)). The review should therefore record the instantiation
rather than "faithful". The witness uses xi_0 = 0, not the printed N(0.75,1) datum; this is
harmless because the hypothesis is only that xi_0 is square integrable and F_0-measurable.
Assumption 2.4 (G = 1 of full rank) is not restated; it is trivial, and the review could say so.
