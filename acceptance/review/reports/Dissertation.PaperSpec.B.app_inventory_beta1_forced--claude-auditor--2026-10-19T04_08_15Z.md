### B:ssec:lqinv, B:app:inv-admiss: Dissertation.PaperSpec.B.app_inventory_beta1_forced
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba101e70609778e5312 (pl-fp-v1:ef22020d0734a7a7eef81ee2dff7062ba0f81b6ed909104f07ab22c4f3fa48a9)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:08:15Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:43:15Z):
# Reading: spec app_inventory_beta1_forced — additive Brownian noise forces beta_1 = 0

Paper: body.tex 1696-1698 ("The forward jump size h_0 is independent of U, so the model lies in
the beta_1 = 0, G-injective branch of Assumption 2.5") and appendices.tex 1086-1087 ("The
additive noise leaves no dZ, dU on the left, so beta_1 = 0 is forced."). Inventory model
(scalar, G = 1): b = -kappa x - abar E X - y/R, sigma = sigma_0 (constant), h = h_0 (constant),
f = -kappa y - abar E Y + Q(x - E X) + Qbar E X, g = Q_T(x - E X) + Qbar_T E X.

Claim (clause "even if nu = 0"): if the interior inequality of Assumption 2.5 holds for the
inventory coefficients with constants beta_1, beta_2 >= 0 (for a.e. t in [0,T], T > 0, and all
diagonal pairs), then beta_1 = 0. Reason: take diagonal pairs differing only in Z (deterministic
dZ != 0, dX = dY = dU = 0, with their laws): db = dsigma = dh = df = 0 (sigma is additive, f and
b do not depend on Z, and the law statistics E X, E Y do not change), so the left side is 0 while
the right side is -beta_1 |dZ|^2; hence beta_1 <= 0. Only the Brownian channel is used, so the
conclusion holds for every jump intensity, including nu = 0 (no jumps; U-channel trivial).

What a faithful formal statement must contain: arbitrary inventory parameters (kappa, abar,
Q, Qbar, R, Q_T, Qbar_T, sigma_0, h_0; cost positivity may be assumed but is not needed), any
mark space/intensity nu including the zero measure, T > 0 (with T = 0 the a.e.-t condition is
vacuous and beta_1 is not forced), and: for all beta_1, beta_2 (>= 0) [and alpha], if the
inventory model satisfies Assumption 2.5's interior inequality with them (or Assumption 2.5 in
full), then beta_1 = 0. Quantifier: for every admissible constant tuple. Narrower if nu is
required nonzero/finite or the conclusion is only for specific parameters; mismatched if it
proves something else (e.g. that beta_1 = 0 is admissible rather than forced). Vacuity check:
the hypothesis must be satisfiable (it is: beta_1 = 0, beta_2 = min(Q, Qbar) under cost
positivity) — otherwise the implication would be trivially true.
Comparison (verdict recorded 2026-10-19T03:59:46Z):
# Comparison: spec app_inventory_beta1_forced vs reading r38

Lean (PaperSpec/B/AppDCertificates.lean:57-67): for every filtered probability space, every
sigma-finite countably generated nu (the zero measure included), all n, d, T, kappa, abar, R, Q,
Qbar, Q_T, Qbar_T, alpha, beta_1, beta_2, sigma_0, h_0: if 0 < n, 0 < d, 0 < T and
Assumption25 F P T (G = I_n) alpha beta_1 beta_2 (inventoryCoeffs ...), then beta_1 = 0.
inventoryCoeffs (checked under c30): b = -kappa x - abar m_X - y/R, sigma = sigma_0, h = h_0,
f = -kappa y - abar m_Y + Q(x - m_X) + Qbar m_X, g = Q_T(x - bary) + Qbar_T bary — the inventory
model WITH the adjoint term, additive noise.
Against r38:
* Conclusion beta_1 = 0 from Assumption 2.5 (which includes the admissible constants, hence
  beta_1 >= 0): OK — "forced".
* "even if nu = 0": nu arbitrary sigma-finite, including 0; the argument uses only the Z channel:
  OK.
* T > 0 required (otherwise the a.e.-t condition is vacuous): OK. d > 0 (a Brownian channel to vary
  Z): the paper's d = 1; needed and harmless.
* Parameters arbitrary (no cost positivity needed) and dimension n arbitrary with G = I_n — broader
  than the scalar inventory model; the scalar n = d = 1 model is an instance.
* Witness: on a one-point space, the canonical-like inventory parameters (Q = 1, Qbar = 4/5,
  Q_T = 9/10, Qbar_T = 7/10, kappa = 1/2, abar = 3/10, R = 1, sigma_0 = 1/2, nu = Dirac) satisfy
  Assumption 2.5 with beta_1 = 0, alpha = 0.7, beta_2 = 0.8 — the hypothesis is satisfiable, so
  the implication is not vacuous.
Verdict: broader.
Witness: —
Verdict: broader — Broader: stated for the vector inventory system on R^n with G = I_n, for arbitrary (not
necessarily cost-positive) parameters and any sigma-finite nu including 0, any Brownian dimension
d >= 1. Instantiation giving the printed claim: n = d = 1, G = 1, the paper's cost-positive
parameters (e.g. Q = 1, Qbar = 0.8, Q_T = 0.9, Qbar_T = 0.7), sigma_0, h_0 the additive noise
levels, nu the jump intensity (or nu = 0), T > 0: any constants with which the inventory model
satisfies Assumption 2.5 have beta_1 = 0.
Disagreements with the author's review (shown 2026-10-19T04:08:08Z): Agreement on the content. On the classification I differ: the proposition is stated for the
vector inventory system on R^n with G = I_n and arbitrary, not necessarily cost-positive,
parameters. The paper's model is scalar and cost-positive. So the proposition is broader, and the
review should give the instantiation n = d = 1 at the paper's costs, rather than "faithful". The
witness proves Assumption 2.5 with beta_1 = 0 on a one-point space with the trivial filtration.
That is enough for non-vacuity, though it is not the standing Lévy basis.
