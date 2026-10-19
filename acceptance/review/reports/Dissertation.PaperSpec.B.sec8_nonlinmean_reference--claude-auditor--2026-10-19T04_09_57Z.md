### B:ssec:nonlinear-mean: Dissertation.PaperSpec.B.sec8_nonlinmean_reference
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba13bf9428c3397a15c (pl-fp-v1:d0d0f5363c01c4f2abd19213b6460b7993bc1af1e5260a8e29f342c4b9285e17)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:09:57Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:42Z):
Reading (locked before any Lean): sec8_nonlinmean_reference — §8.2.2 (body.tex:1605-1636).

Model: T = 1, n = m = d = 1, single mark rate 1 (unit-rate Poisson), mean m = E X,
b = 0.2 m - y, sigma = 0.5 - z, h = 0.5 - u, f = x + 0.2 m + lambda tanh(m/0.5), g = x + 0.2 m,
lambda in {0, 1}, X_0 with E X_0 = 0.75 (X_0 ~ N(0.75, 1)).
Claim: the exact discrete solution has Y_i = A_i X_i + C_i with A_i = 1 (Riccati with P_N = 1),
Z^pi_i = U^pi_i = 1/4, M^pi = 0, and (m_i, C_i) solve the coupled recurrences
  C_N = 0.2 m_N, C_i = ((0.2 A_{i+1} + 0.2) m_i tau + lambda tau tanh(m_i/0.5) + C_{i+1}) /
  (1 + A_{i+1} tau), m_0 = 0.75, m_{i+1} = m_i + tau [0.2 m_i - (A_i m_i + C_i)], m_i = E X_i.
Faithful statement: for every N and lambda (in {0,1} or general), the exact discrete solution
(any solution of the scheme) has this form with (m, C) solving the recurrences — or conversely,
for any (m, C) solving the coupled recurrences, the tuple X (forward Euler with Y = X + C),
Y = X + C, Z = U = 1/4, M = 0 solves the scheme, with m_i = E X_i. The conclusion includes A_i = 1,
Z = U = 1/4, M = 0 and the recurrences. Must be on the scheme of the paper (own laws).
Comparison (verdict recorded 2026-10-19T04:00:47Z):
Comparison: sec8_nonlinmean_reference (Sec8NonlinearMean.lean:91-131).
- Model: nonlinMeanCoeffs = benchCoeffs at G = 1, abar = cbar = Gbar = 0.2, beta1 = beta2 = 1,
  sigma0 = h0 = 0.5, plus the driver term lam tanh(m/0.5): b = 0.2m - y, sigma = 0.5 - z,
  h = 0.5 - u, f = x + 0.2m + lam tanh(m/0.5), g = x + 0.2 m — exactly §8.2.2. lam any real
  (printed {0, 1}); any finite nu (printed: unit-rate single mark) — broader.
- Hypotheses: A the printed scalar Riccati recursion (A_N = 1); Theta any exact discrete solution
  (IsScheme + Follows); X_0 ~ N(0.75, 1).
- Conclusions: A_k = 1 at every node; m_0 = E X_0 = 0.75; deterministic offsets C_k with
  Y_k = A_k X_k + C_k a.s.; C_N = 0.2 m_N; the printed C-recursion with denominator 1 + A_{i+1} tau;
  the printed mean recursion m_{i+1} = m_i + tau(0.2 m_i - (A_i m_i + C_i)) with m_i = E X_i;
  Z_i = 1/4 and U_i = 1/4 (nu-a.e.) a.s.; M = 0. All printed components of the reference.
- Stated for every exact solution (existence from well-posedness; witness exhibits one).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:09:49Z): none
