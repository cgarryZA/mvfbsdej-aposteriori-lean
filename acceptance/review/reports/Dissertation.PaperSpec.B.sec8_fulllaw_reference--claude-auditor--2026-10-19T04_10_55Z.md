### B:ssec:fulllaw-setup: Dissertation.PaperSpec.B.sec8_fulllaw_reference
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba180ab31bf798c6777 (pl-fp-v1:4bec79b63b6c66b26e41c49b7fad30872e3ef3da0ebad92641a1f8a6c7adb997)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:10:55Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:43Z):
Reading (locked before any Lean): sec8_fulllaw_reference — §8.1.2 (body.tex:1296-1310).

Full-tuple benchmark (scalar, G = 1, single mark nu(E) = 1, b = m - beta1 Y with m =
lambda_X E X + lambda_Y E Y + lambda_Z E Z + lambda_U E int U dnu, sigma = sigma0 - beta1 Z,
h = h0 - beta1 U, f = beta2 X, g = x).
Claim: the exact discrete solution is affine, Y_i = A_i X_i + C_i, with A_i the scalar Riccati
recursion (A_N = 1, A_i = (A_{i+1} + beta2 tau)/(1 + beta1 tau A_{i+1})), Z_i, U_i the
corresponding deterministic feedbacks (A_{i+1} sigma0/(1 + beta1 A_{i+1}), A_{i+1} h0/(1 + beta1
A_{i+1})), and xbar_i = E X_i, C_i solving
  m_i = lambda_X xbar_i + lambda_Y (A_i xbar_i + C_i) + lambda_Z Z_i + lambda_U nu(E) U_i,
  xbar_{i+1} = xbar_i + tau (m_i - beta1 (A_i xbar_i + C_i)),
  (1 + beta1 tau A_{i+1}) C_i = C_{i+1} + tau A_{i+1} m_i,  xbar_0 = E X_0, C_N = 0.
Faithful statement: for every N (and the reported or general parameters), the exact discrete
solution has this form, or equivalently (given uniqueness) for any (xbar, C) solving the coupled
recursion, the corresponding affine tuple (with M = 0) solves the scheme with xbar_i = E X_i.
Own-law evaluation of the full-tuple statistic.
Comparison (verdict recorded 2026-10-19T04:05:49Z):
Comparison: sec8_fulllaw_reference (Sec8FullLaw.lean:34-72).
- Setting: standing basis, d = 1, any finite nu and h0 in L^2(nu) (printed: single mark, nu(E) = 1),
  any beta1, beta2 >= 0, lambda's, sigma0; the full-tuple benchmark (correctedFullTupleCoeffs = the
  printed coefficients, see sec8_fulllaw_admiss); A the printed scalar Riccati recursion.
- Theta: every exact discrete solution (IsScheme + Follows).
- Conclusions: denominators >= 1 (solvability); exists C with C_N = 0 and Y_k = A_k X_k + C_k a.s.
  (affine); Z_i = kappa_{i+1} sigma0 and U_i = kappa_{i+1} h0 nu-a.e. (deterministic feedbacks,
  kappa = A/(1 + beta1 A)); M = 0; and with xbar_k = E X_k (so xbar_0 = E X_0) and m_i =
  lX xbar_i + lY (A_i xbar_i + C_i) + lZ E Z_i + lU E int U_i dnu (= lU kappa int h0 dnu, which is
  lU nu(E) U_i for the printed single-mark constant profile): xbar_{i+1} = xbar_i + tau(m_i -
  beta1(A_i xbar_i + C_i)) and (1 + beta1 tau A_{i+1}) C_i = C_{i+1} + tau A_{i+1} m_i — the printed
  coupled recursion.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:10:50Z): none
