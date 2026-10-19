### B:conv:nodewise, B:ass:offdiag, B:ssec:lqinv, B:app:inv-admiss: Dissertation.PaperSpec.B.app_inventory_admissible
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1b9e9d250aee689f5 (pl-fp-v1:3297007f5586655cf6f1b87f0aa2bc07f7744324ad7279a2559d24938c0ea6b5)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:08:16Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:41Z):
Reading (locked before any Lean): app_inventory_admissible — §8.2.4 and Appendix D.2
(body.tex:1660-1713, appendices.tex:1056-1096), with Convention 3.1 and Assumption C.1.

Inventory model (scalar n = m = d = 1, G = 1, single mark of rate nu(E)): with m_X(mu), m_Y(mu)
the X- and Y-means of the tuple law,
  b = -kappa x - abar m_X(mu) - y / R,   sigma = sigma0,   h = h0,
  f = -kappa y - abar m_Y(mu) + Q (x - m_X(mu)) + Qbar m_X(mu),
  g(x, rho) = Q_T (x - mean(rho)) + Qbar_T mean(rho).
Claims: (a) under cost positivity Q, Qbar, R, Q_T, Qbar_T > 0 ALONE (kappa, abar arbitrary real,
sigma0, h0 arbitrary) the model satisfies Assumptions 2.2-2.5 with beta1 = 0, beta2 =
min{Q, Qbar}, alpha = min{Q_T, Qbar_T} (and some Lipschitz L depending on the parameters), and
Convention 3.1 at every node of every grid (time-independent); (b) it satisfies Assumption C.1
(some L_mu); (c) it lies in the beta1 = 0, G-injective branch (alpha, beta2 > 0, m = n, G = 1
injective); possibly also (d) beta1 = 0 is forced (no beta1 > 0 works since delta Z, delta U do
not appear). Canonical numbers beta2 = 0.8, alpha = 0.7.
Faithful statement: for all parameters with the positivity hypotheses (and no restriction on
kappa, abar), the interior monotonicity over genuine diagonal inputs (random tuples with own laws,
means E dX, E dY) with beta1 = 0, beta2 = min(Q, Qbar); terminal over all X_T, X'_T in L^2 with
alpha = min(Q_T, Qbar_T); Lipschitz with a finite L; integrability; G full rank; nodewise at every
t; C.1. Requiring extra conditions (e.g. on kappa or abar) would be narrower.
Comparison (verdict recorded 2026-10-19T03:55:16Z):
Comparison: app_inventory_admissible (AppDAdmissibility.lean:92-108).
- inventoryCoeffs (BenchmarkInventory.lean:50): b = -kappa x - abar m_X(mu) - y/R, sigma = sigma0,
  h = h0, f = -kappa y - abar m_Y(mu) + Q(x - m_X) + Qbar m_X, g = Q_T(x - mean rho) + Qbar_T mean rho.
  Exactly the Hamiltonian system's coefficients (f read off -dY = [...]dt), generalised to n = m
  coordinates with G = I (scalar case n = 1 included); nu arbitrary sigma-finite, h0 in L^2(nu).
- Hypotheses: n > 0, T > 0, cost positivity R, Q, Qbar, Q_T, Qbar_T > 0 ONLY; kappa, abar, sigma0,
  h0 arbitrary (no restriction on the crowding parameters); xi0 F_0-measurable L^2.
- Conclusions: JointBorel; Ass 2.2; Ass 2.3 with an explicit finite L; Ass 2.5 with G = I,
  alpha = min(Q_T, Qbar_T), beta1 = 0, beta2 = min(Q, Qbar) — the printed constants — including
  admissibility of the constants (alpha, beta2 > 0: the beta1 = 0, G-injective branch); Convention 3.1
  on every grid with (L, 0, min(Q, Qbar)); Ass C.1 with L_mu = L; Assumption 6.4
  (CoeffTimeRegular: time-independent coefficients).
- Monotonicity over genuine diagonal inputs (means E dX, E dY under the tuple laws).
- "beta1 = 0 is forced" is commentary of App. D.2 not in this unit's clauses; the clause "lies in
  the beta1 = 0, G-injective branch" is the satisfaction with beta1 = 0, alpha, beta2 > 0, G = I.
- Witness at the canonical parameters (beta2 = 0.8, alpha = 0.7) expected; hypotheses are only
  positivity, clearly satisfiable.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:08:06Z): none on the verdict. Small note: the App. D.2 sentence "beta1 = 0 is forced" is not stated by the
proposition (it shows the assumptions hold with beta1 = 0, not that no beta1 > 0 works); none of
this unit's clauses requires it ("lies in the beta1 = 0, G-injective branch" is satisfaction in
that branch), so it does not affect the verdict.
