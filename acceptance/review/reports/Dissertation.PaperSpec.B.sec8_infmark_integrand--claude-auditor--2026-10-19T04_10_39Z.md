### B:rem:finiteinf, B:rem:benchreg-inf, B:ssec:infmark: Dissertation.PaperSpec.B.sec8_infmark_integrand
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba159e02a5ad754f9b0 (pl-fp-v1:f34177fc427d3d8c1890bec64ed0d5b43adb1c8979dc8e35d81c65a17d1c418b)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:10:39Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:43Z):
Reading (locked before any Lean): sec8_infmark_integrand — §8.1.5 (body.tex:1388-1416).

Infinite-activity benchmark: E = (0,1], nu(de) = Lambda e^{-2} de (sigma-finite, nu(E) = infinity,
int e dnu = infinity, int e^2 dnu = Lambda), scalar linear benchmark with h(e) = h0 chi_infty(e) -
beta1 U(e), chi_infty(e) = e chi(e), chi(e) = 1 + (sqrt 2/2) cos(pi e). Feature span V_J =
span{q_0, ..., q_{J-1}}, q_j(e) = e phi_j(e), phi_j the cosine basis of L^2([0,1]) (phi_0 = 1,
phi_j = sqrt 2 cos(j pi e)), J = 4.
Claim: the affine decoupling has the same form (Y_i = A_i X_i + p_i, the same scalar Riccati A),
the pointwise KW identification U_i = A_{i+1} h_i is independent of nu(E), and the exact jump
integrand is U_i(e) = A_{i+1} h0 chi_infty(e) / (1 + beta1 A_{i+1}), which lies in V_J
(chi_infty = q_0 + q_1/2).
Faithful statement: on the standing basis with this sigma-finite infinite nu (genuine compensated
integral of L^2(nu) integrands, not a cutoff), for every N, the exact discrete solution has the
affine form with the Riccati A and the printed U_i (as L^2(nu) element), and U_i in V_J (J = 4,
or any J >= 2). Narrower if stated only for finite nu or a cutoff measure.
Comparison (verdict recorded 2026-10-19T04:04:06Z):
Comparison: sec8_infmark_integrand (Sec8InfMark.lean:132-162).
- Setting: standing basis driven by the genuine PRM with intensity nuInf Lambda = Lambda e^{-2} de on
  (0, 1] (sigma-finite, infinite mass; the full measure, no cutoff), Lambda > 0; scalar linear
  benchmark at G = 1 with any abar, cbar, Gbar, sigma0, beta1, beta2 >= 0; jump floor h0 = h chi_infty
  nu-a.e. with chi_infty(e) = e chi(e); grid tau = T/N; A the printed scalar Riccati recursion.
- Theta: every exact discrete solution (IsScheme + Follows).
- Conclusions: (affine decoupling of the same form) Y_k = A_k X_k + p_k with deterministic p_k; and
  a.s., nu-a.e., U_i(e) = A_{i+1} h chi_infty(e)/(1 + beta1 A_{i+1}) (the pointwise KW
  identification, independent of nu(E) = infinity), and U_i = kappa_i h q_0 + (kappa_i h/2) q_1 with
  q_j(e) = e phi_j(e) the weighted features (phi_0 = 1, phi_j = sqrt 2 cos(j pi e)): so U_i lies in
  V_J = span{q_0, ..., q_{J-1}} for every J >= 2, in particular J = 4.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:10:31Z): none
