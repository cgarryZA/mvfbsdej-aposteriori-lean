### B:ssec:contmark: Dissertation.PaperSpec.B.sec8_contmark_reference
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba105148ffd6d881d8d (pl-fp-v1:cd0586ed56c9ed3e3fea229c2d18c693dd16979412c24cb412f0559cf92dd295)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:10:31Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:43Z):
Reading (locked before any Lean): sec8_contmark_reference — §8.1.4 (body.tex:1356-1375).

Continuous-mark benchmark: E = [0,1], nu = Lambda de (Lambda > 0), scalar n = m = d = 1, G = 1,
the linear benchmark coefficients of Table 1 except h(e) = h0 chi(e) - beta1 U(e) with
chi(e) = 1 + (sqrt 2/2) cos(pi e) (b = abar E X - beta1 Y, sigma = sigma0 - beta1 Z,
f = beta2 X + cbar E X, g = X + Gbar E X).
Claim: the exact discrete solution satisfies Y_i = A_i X_i + p_i with p_i deterministic and A_i the
scalar Riccati recursion A_N = 1, A_i = (A_{i+1} + beta2 tau)/(1 + beta1 tau A_{i+1}) (the
compensated integral has zero conditional mean), and the exact jump integrand is
U_i(e) = A_{i+1} h0 chi(e) / (1 + beta1 A_{i+1}) as an element of L^2(nu) (nu-a.e. e, a.s.).
Faithful statement: on the standing basis with this mark space (genuine compensated-Poisson
integral of L^2(nu) integrands), for every N (and parameters with 1 + beta1 A_{i+1} != 0, e.g.
beta1, beta2 >= 0), the (unique) exact discrete solution has these two properties. Must not take
the affine form as hypothesis if derived; a "this tuple solves the scheme" form is acceptable.
Comparison (verdict recorded 2026-10-19T04:02:55Z):
Comparison: sec8_contmark_reference (Sec8ContMark.lean:39-63).
- Setting: standing basis with marks in R and any sigma-finite nu (contains E = [0,1], nu = Lambda de
  as Lambda * Lebesgue restricted to [0,1]); scalar linear benchmark at G = 1 with any abar, cbar,
  Gbar, sigma0, beta1, beta2 >= 0; jump floor h0 = h chi nu-a.e. with chi(e) = 1 + (sqrt 2/2)
  cos(pi e) (so h(e) = h0 chi(e) - beta1 U(e) as printed); grid tau = T/N.
- A: the printed scalar Riccati recursion A_N = 1, A_i = (A_{i+1} + tau beta2)/(1 + tau beta1 A_{i+1}).
- Theta: every exact discrete solution (IsScheme + Follows benchCoeffs).
- Conclusions: Y_k = A_k X_k + p_k a.s. with deterministic p_k at every node; and a.s., nu-a.e.,
  U_i(e) = A_{i+1} h chi(e)/(1 + beta1 A_{i+1}) at every step. Exactly the clause (the affine
  coefficient is the Riccati A; the exact jump integrand is the printed mark-dependent profile).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:10:23Z): none
