### B:conv:nodewise, B:ass:offdiag, B:rem:joint-admiss, B:subsec:benchmark-protocol, B:tab:certcard: Dissertation.PaperSpec.B.rem_joint_admiss
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba18222393b19492a08 (pl-fp-v1:87b8f95093634282ec58994c786001dd5c49b35bff83dd87695824de31aba2be)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:08:34Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:41Z):
Reading (locked before any Lean): rem_joint_admiss — Remark D.4 (appendices.tex:1158-1206).

Statement: for each setting of the linear benchmark (G in R^{m x n} full rank, c_G =
s_min(G)^{-2}, coefficients b = abar G^+G E X - beta1 G^T Y, sigma = sigma0 - beta1 G^T Z,
h(e) = h0 - beta1 G^T U(e), f = beta2 G X + cbar G E X, g = G X + Gbar G E X, single mark nu(E),
with lambda_min > 0 the smallest eigenvalue of the 2x2 matrix [[beta2+cbar, -abar sqrt(c_G)/2],
[., beta1]]), the ONE set of constants
  alpha = 1, beta1^ = min{beta1, lambda_min}, beta2^ = min{beta2, lambda_min},
  L = max{beta1||G||, beta2||G||, |abar| + |cbar| ||G||, ||G|| max{1, |Gbar|}},
satisfies simultaneously: Assumption 2.3 (interior and terminal, every t), Assumption 2.5
(interior with beta1^, beta2^; terminal with alpha = 1 — needs Gbar >= 0), Convention 3.1 for
every N (every node, constants grid-independent), Assumption C.1 with L_mu = L, and omega = 0
(Assumption 6.4 trivially). Clause also mentions Assumptions 2.2 and 2.4 (integrability: xi0 in
L^2, constant origin values in L^2; G full rank) and the side conditions (alpha + beta1^ > 0,
beta1^ + beta2^ > 0, beta1^ > 0 if m < n, alpha, beta2^ > 0 if m > n).
Faithful statement: quantified over the family of settings (or at least all reported settings:
beta1 = beta2 in {1, 2, 0.3}, abar = cbar = Gbar = 0.2, rank regimes, sigma0 in {0.5, 0}), with
the printed constants exactly, over genuine diagonal inputs, every t in [0,T]. Lambda_min > 0
as hypothesis (or verified at the reported settings).
Comparison (verdict recorded 2026-10-19T03:55:56Z):
Comparison: rem_joint_admiss (AppDAdmissibility.lean:31-51).
- Family: the linear benchmark (benchCoeffs: b = abar G^+G m_X - beta1 G^T y, sigma = sigma0 -
  beta1 G^T z, h = h0 - beta1 G^T u, f = beta2 G x + cbar G m_X, g = Gx + Gbar G bary(rho)), G full
  rank (Assumption 2.4), n, m > 0, T > 0, any sigma0 (including 0) and h0, any sigma-finite nu.
- Hypotheses: beta1 > 0, beta2 >= 0, (n < m -> beta2 > 0), cbar >= 0, Gbar >= 0 and the
  determinant condition (equivalently lambda_min > 0 with positive diagonal). All reported
  settings (beta1 = beta2 in {1, 2, 0.3}, abar = cbar = Gbar = 0.2, rank regimes) satisfy them; the
  witness checks the base scalar setting. Gbar >= 0 is needed for alpha = 1; cbar >= 0 is the
  paper's "favourable sign" (D.2) — the printed remark is about the reported settings, which meet it.
- Constants exactly as printed: alpha = 1, beta1^ = min(beta1, lambda_min), beta2^ = min(beta2,
  lambda_min), L = max{beta1||G||, beta2||G||, |abar| + |cbar| ||G||, ||G|| max{1, |Gbar|}}.
- Conclusions (one set of data for all): lambda_min > 0; JointBorel; Ass 2.2 (xi0 F_0, L^2); Ass 2.3
  with L; Ass 2.5 with (G, 1, beta1^, beta2^) incl. admissible constants; Convention 3.1 for every N
  with the same (L, beta1^, beta2^) — grid-uniform; Ass C.1 with L_mu = L; omega = 0.
- Over genuine diagonal inputs; filtration arbitrary (broader).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:08:29Z): none
