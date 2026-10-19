### B:conv:nodewise, B:ass:offdiag: Dissertation.PaperSpec.B.sec8_fulllaw_admiss
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba16f9e3ac259261b9f (pl-fp-v1:1939371dfd1517ec0d037ebc0d3aad012652dfc774e0ad892f8939c1f0a3bb47)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:07:21Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:41Z):
Reading (locked before any Lean): sec8_fulllaw_admiss — §8.1.2 (body.tex:1282-1313), Remark D.5,
with Convention 3.1, Assumption C.1.

Full-tuple benchmark: n = m = d = 1, G = 1, single mark with nu(E) = 1 (finite), b = m_t -
beta1 Y where m_t is the linear statistic lambda_X E X + lambda_Y E Y + lambda_Z E Z + lambda_U
E int_E U dnu of the tuple law, sigma = sigma0 - beta1 Z, h(e) = h0 - beta1 U(e), f = beta2 X,
g(x, rho) = x; beta1 = beta2 = 1, sigma0 = h0 = 0.5, T = 1, lambda = (0.15, 0.10, 0.08, 0.06).
Claim: satisfies Assumptions 2.2-2.5 and Convention 3.1 at every t (time-independent, uniform in
N) and Assumption C.1. Monotonicity: interior inequality via the 4x4 dissipation matrix with
lambda_min = (38 - sqrt 17)/40 > 0.84 (so constants e.g. min(beta, lambda_min)); terminal alpha =
1 (g = x). Lipschitz: |m(mu) - m(mu')| <= K W_2(mu, mu') with K the norm of the linear functional
on H; C.1 holds since b depends on the measure only through m(mu), Lipschitz in W_2 for ARBITRARY
mu, rho in P_2(H) (not only diagonal).
Faithful statement: at the reported parameters (or a general family containing them), exist
constants L, alpha > 0, beta1', beta2' (side conditions) and L_mu such that all of 2.2-2.5 hold at
every t in [0,T] over genuine diagonal inputs, and C.1 holds for all t, theta, mu, rho. The law
statistic must be the genuine means under the tuple law mu on H (including the U-mean
int_E u dnu).
Comparison (verdict recorded 2026-10-19T03:52:56Z):
Comparison: sec8_fulllaw_admiss (AppDBenchAdmiss.lean:33-55).
- Coefficients correctedFullTupleCoeffs (BenchmarkFullTuple.lean:160): b = lX m_X + lY m_Y + lZ m_Z
  + lU int m_U dnu - beta1 y (mean of the tuple law; int of the mean = mean of int u dnu), sigma =
  sigma0 - beta1 z, h = h0 - beta1 u, f = beta2 x, g = x. Exactly §8.1.2 (the word "corrected" in
  the name does not change the printed coefficients).
- Hypotheses: T > 0, beta1, beta2 > 0, finite nu with nu(E) > 0, the printed 4x4 dissipation matrix
  of Remark D.3 (fulllawDissipation, at c_G = 1) positive definite, xi0 F_0-measurable L^2.
- Conclusions: JointBorel; Ass 2.2; Ass 2.3 with L = max(beta1+beta2+|lX|+|lY|+|lZ|+|lU| nu(E)^{1/2}, 1);
  exists beta1^, beta2^ > 0 with Ass 2.5 (G = 1, alpha = 1) and Convention 3.1 for every N with
  (L, beta1^, beta2^) — grid-uniform; Ass C.1 with L_mu = L (all t in [0,T], theta, all mu, rho);
  omega = 0 (time independence). Assumption 2.4 trivial for G = 1.
- The paper asserts this at the reported parameters (beta1 = beta2 = 1, nu(E) = 1, sigma0 = h0 = 0.5,
  T = 1, lambda = (0.15, 0.10, 0.08, 0.06)), justified by the 4x4 matrix having lambda_min > 0.84.
  The Lean is the general family "positive definite dissipation matrix => admissible"; the printed
  claim is its instance at the reported parameters, where the witness
  (sec8_fulllaw_admiss_hypotheses) proves the positive definiteness of the matrix at
  lambda = (3/20, 1/10, 2/25, 3/50), beta = 1, single mark of mass 1, Gaussian xi0.
- Monotonicity constants existential (paper unspecified). Filtration arbitrary (broader).
Verdict: broader (instantiation: reported parameters; the PD hypothesis is discharged there by the
witness).
Witness: —
Verdict: broader — Instantiation giving the printed claim: beta1 = beta2 = 1, nu a single mark of mass nu(E) = 1,
sigma0 = h0 = 1/2, T = 1, (lX, lY, lZ, lU) = (0.15, 0.10, 0.08, 0.06), xi0 ~ N(0,1), the standing
filtration. At these values the hypothesis "fulllawDissipation 1 1 1 1 lX lY lZ lU is positive
definite" is proved by the witness sec8_fulllaw_admiss_hypotheses (the paper's lambda_min =
(38 - sqrt 17)/40 > 0.84 certificate), so the general statement specialises to "the full-tuple-law
benchmark satisfies Assumptions 2.2-2.5, Convention 3.1 on every grid (time-independently) and
Assumption C.1".
Disagreements with the author's review (shown 2026-10-19T04:07:14Z): Classification only: the author records "faithful"; I record "broader". The printed claim is about
the full-tuple benchmark at its reported parameters (beta1 = beta2 = 1, nu(E) = 1, lambda =
(0.15, 0.10, 0.08, 0.06)), whereas the proposition holds for every parameter set whose 4x4
dissipation matrix is positive definite; the printed claim is the instance discharged by the
witness. No disagreement on content or correspondence.
