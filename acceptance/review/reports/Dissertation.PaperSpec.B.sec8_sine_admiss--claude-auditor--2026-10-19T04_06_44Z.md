### B:conv:nodewise, B:ass:offdiag: Dissertation.PaperSpec.B.sec8_sine_admiss
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1f35744e4a6fde3db (pl-fp-v1:4762930e3380098d4178e80b3a02a9a886cf37395ed396e091259de54d3647f1)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:06:44Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:40Z):
Reading (locked before any Lean): sec8_sine_admiss — §8.1.3 (body.tex:1315-1335) with
Convention 3.1 and Assumption C.1.

Sine benchmark: n = m = d = 1, G = 1, b = 0, sigma = sigma0, h = h0 (constant; single mark, the
forward step X_{i+1} = X_i + sigma0 DeltaW_i + h0 DeltaN~_i), f(x) = beta2 x, g(x) = a x +
eps sin(k x), with a - eps k > 0 (paper: = 0.4), beta1 = 0, beta2 > 0 (paper: 0.5); no law
dependence; time-independent.
Claim: it satisfies Assumptions 2.2 (xi0 in L^2(F_0); origin values in L^2), 2.3 (Lipschitz:
e.g. L = max(beta2, a + |eps k|)), 2.4 (G = 1 full rank), 2.5 (terminal alpha = a - eps k > 0 by
g' >= a - eps k; interior with beta1 = 0, beta2; side conditions alpha + beta1 > 0, beta1 +
beta2 > 0, square case so the G-branch), and Convention 3.1 at every node of every grid (hence
every t, with constants independent of the grid), and Assumption C.1 (trivially: coefficients
law-free, so L_mu = 0 or any value).
Faithful statement: for the benchmark's parameters (general a, eps, k with a > |eps k| or the
reported ones, beta2 > 0, any sigma0, h0, nu single mark with finite mass), there exist constants
with which all these hypotheses hold at every t in [0,T], uniformly in N; the monotonicity
quantified over genuine diagonal inputs (random tuples with own laws). The initial datum is a
parameter xi0 in L^2(F_0).
Comparison (verdict recorded 2026-10-19T03:50:30Z):
Comparison: sec8_sine_admiss (AppDBenchAdmiss.lean:57-75).
- sineCoeffs: b = 0, sigma = sigma0, h = h0 (h0 an arbitrary element of L^2(nu; R): broader than the
  single mark), f = beta2 x, g(x) = a x + eps sin(kx); law-free, time-independent. Matches §8.1.3.
- Hypotheses: T > 0, eps >= 0, k >= 0, a - eps k > 0, beta2 > 0, xi0 F_0-measurable in L^2. The
  sign conditions eps, k >= 0 are implicit in the paper's bound g' >= a - eps k (false for eps k < 0
  in general); a - eps k > 0 is the printed alpha > 0.
- Conclusions: JointBorel (2.3 measurability); Assumption 2.2 (xi0, origin values); 2.3 with
  L = max(beta2, a + eps k); 2.5 with G = 1, alpha = a - eps k, beta1 = 0, beta2 (+ admissible
  constants, square case); Convention 3.1 for every N with the same L, 0, beta2 (uniform in the
  grid); Assumption C.1 with L_mu = L (interior for all t in [0,T], theta, all mu, rho; terminal
  for all x, rho, rho'); time modulus identically 0 (time-independence). Assumption 2.4 is trivial
  for G = 1.
- Monotonicity over genuine diagonal inputs (Mono27At / terminal over F_T-measurable L^2 inputs).
- Filtration, nu arbitrary: broader.
- Witness: Gaussian xi0 and the printed alpha = 1 - (3/10)*2 = 2/5 = 0.4, beta2 = 1/2 - the reported
  values. Non-vacuous.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:06:35Z): none
