### B:rem:fulllaw-dissipation, B:ssec:fulllaw-setup: Dissertation.PaperSpec.B.fulllaw_certificate_assumption25
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1dcb53424cbc4982f (pl-fp-v1:ec5e4b2e5404f9ec84dcb94f92aa56c1aafc10f7e887afeb42b0d24187dae24d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:06:37Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:40:12Z):
# Reading: spec fulllaw_certificate_assumption25 — Remark D.3 / §7.1.2: the 4x4 certificate gives
# Assumption 2.5 (B:ass:mono) for the full-tuple benchmark

Paper (appendices.tex 1131-1156; body.tex 1282-1313). Full-tuple benchmark: n = m = d = 1, G = 1
(c_G = 1), single mark of mass nu(E), coefficients
  b = frak_m - beta_1 y,  sigma = sigma_0 - beta_1 z,  h(e) = h_0 - beta_1 u(e),
  f = beta_2 x,  g(x, rho) = x,
  frak_m(mu) = lambda_X E X + lambda_Y E Y + lambda_Z E Z + lambda_U E int_E U dnu (law statistic).
Interior pairing along law-consistent pairs: the centred parts give -beta_1 (Var parts) -
beta_2 Var(dX), and the mean block in v = (Ebar dX, Ebar dY, Ebar dZ, Ebar dU) is -v^T M v with
  M = [[beta_2, -lambda_X sqrt(c_G)/2, 0, 0],
       [-lambda_X sqrt(c_G)/2, beta_1 - lambda_Y, -lambda_Z/2, -lambda_U nu(E)/2],
       [0, -lambda_Z/2, beta_1, 0],
       [0, -lambda_U nu(E)/2, 0, beta_1 nu(E)]].
Clause: (a) "the direct construction of Remark D.2 extends": positive definiteness of M implies
Assumption 2.5 for the full-tuple benchmark (with constants, as in Remark B:rem:joint-admiss,
of the form alpha = 1 and beta-hat_i = min(beta_i, lambda_min(M)) or similar, satisfying
alpha, beta_1', beta_2' >= 0, alpha + beta_1' > 0, beta_1' + beta_2' > 0 (m = n: no extra rank
condition)); (b) at the reported parameters beta_1 = beta_2 = nu(E) = c_G = 1,
(lambda_X, lambda_Y, lambda_Z, lambda_U) = (0.15, 0.10, 0.08, 0.06), Assumption 2.5 holds
(lambda_min(M) = (38 - sqrt 17)/40 > 0.84 > 0).

Assumption 2.5 = terminal G-monotonicity E<dg_T, G dX_T> >= alpha E|G dX_T|^2 for all
X_T, X'_T in L^2(F_T) (here g = x, so alpha = 1 with equality) AND interior monotonicity, for
a.e. t (here every t: the coefficients are time-independent) and every pair of diagonal inputs
(Theta, Law Theta), (Theta', Law Theta') in D_t: E[<db, G^T dY> + <dsigma, G^T dZ> + <-df, G dX> +
int <dh, G^T dU> dnu] <= -beta_1' E[|G^T dY|^2 + |G^T dZ|^2 + ||G^T dU||^2] - beta_2' E|G dX|^2.

What a faithful formal statement must contain: the full-tuple benchmark coefficients (the law
statistic genuinely from the tuple's law, including the U-mean with the nu(E) factor); for (a)
arbitrary parameters (beta_1, beta_2, lambdas, nu(E) > 0, sigma_0, h_0) with M positive definite
(or lambda_min(M) > 0, or the equivalent Schur condition) as the hypothesis, and conclusion: there
exist constants satisfying the constant conditions of Assumption 2.5 such that the terminal and
interior inequalities hold for all diagonal pairs (genuine random tuples on the basis, with
their own laws), at every/a.e. t; for (b) the same conclusion at the reported parameters with no
hypothesis. Narrower if the conclusion is only the interior inequality (terminal part dropped),
if the constants violate the side conditions, if only deterministic inputs are covered, or if
(a) is replaced by the specific parameters only (losing "positivity gives Assumption 2.5").
Vacuity check: M positive definite must be satisfiable (it is, at the reported parameters).
Comparison (verdict recorded 2026-10-19T03:54:44Z):
# Comparison: spec fulllaw_certificate_assumption25 vs reading r28

Lean (PaperSpec/B/AppDAdmissibility.lean:78-90): for every filtered probability space, every
FINITE countably generated mark measure nu, all T, beta_1, beta_2, lambdas, sigma_0 in R^{1x1},
h_0 in L^2(nu): if 0 < beta_1, 0 < beta_2, 0 < nu(E) and fulllawDissipation beta_1 beta_2 nu(E) 1
lX lY lZ lU is PosDef, then there are b1, b2 > 0 with
  Assumption25 F P T (G = 1) (alpha = 1) b1 b2 (correctedFullTupleCoeffs nu beta_1 beta_2 lambdas
  sigma_0 h_0).
Definitions checked:
* correctedFullTupleCoeffs: b = frak_m(tupleMean mu) - beta_1 y with frak_m(x,y,z,u) = lX x + lY y +
  lZ z + lU int_E u dnu (markIntegral, a bounded functional on L^2(nu) for finite nu) and tupleMean
  mu = int theta dmu; sigma = sigma_0 - beta_1 z; h = h_0 - beta_1 u; f = beta_2 x; g(x, rho) = x.
  Exactly §7.1.2's coefficients (the statistic along Law(Theta) is E[lX X + lY Y + lZ Z + lU int U
  dnu], including the nu(E)-weighted U-mean). OK.
* fulllawDissipation beta_1 beta_2 nuE cG ...: the matrix M of Remark D.3 entry by entry (with
  sqrt(cG) and the nu(E) factors), here at c_G = 1. OK.
* Assumption25 (WellPosedness/Spec/Assumptions.lean): terminal inequality for all F_T-measurable
  L^2 X_T, X'_T (with integrability of the pairing), interior Mono27At for a.e. t in [0,T] over all
  pairs of diagonal inputs (strongly F_t-measurable L^2 tuples with their lawP2), and admissible
  constants (Constants: nonneg, alpha + beta_1 > 0, beta_1 + beta_2 > 0, rank clauses vacuous at
  m = n). This is Assumption 2.5 in full. OK.
Against r28:
* (a) PD of M => Assumption 2.5 with alpha = 1 and some positive constants: stated for general
  parameters. The extra hypotheses beta_1, beta_2, nu(E) > 0 are implied by PD (diagonal entries
  beta_2, beta_1, beta_1 nu(E) of a PD matrix are positive), so they are redundant, not narrowing.
* nu finite (IsFiniteMeasure): needed for int_E U dnu to be defined on L^2(nu); the benchmark is
  single-mark (nu(E) = 1). Harmless restriction relative to the paper's benchmark (the full-tuple
  benchmark is only defined for such nu).
* (b) At the reported parameters: not restated inside the proposition, but the witness
  fulllaw_certificate_assumption25_hypotheses proves the hypotheses at beta_1 = beta_2 = 1,
  nu = Dirac on one point (nu(E) = 1), c_G = 1, lambda = (3/20, 1/10, 2/25, 3/50) = (0.15, 0.10,
  0.08, 0.06), via the Schur criterion; so (b) is the proposition applied to its witness.
* Conclusion constants are positive (stronger than nonnegative): fine. Terminal part included.
* General filtered probability space (broader than the standing basis): fine.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the mark measure is assumed finite (IsFiniteMeasure nu, 0 < nu(E)),
needed for the U-mean int_E U dnu on L^2(nu) to be a bounded functional; the full-tuple benchmark
is single-mark (nu(E) = 1), so no printed case is lost; the positivity hypotheses on beta_1,
beta_2, nu(E) are implied by positive definiteness of M; (2) the clause "Assumption 2.5 holds for
the full-tuple benchmark through the 4x4 matrix" at the reported parameters is obtained as the
general implication applied to its witness (PD at beta = nu(E) = c_G = 1, lambda = (0.15, 0.10,
0.08, 0.06)), not restated as a separate conjunct; (3) the conclusion fixes alpha = 1 and gives
positive interior constants (existential), which is at least what the paper asserts; (4) the
statement holds on every filtered probability space, of which the standing basis is one.
Disagreements with the author's review (shown 2026-10-19T04:06:30Z): No disagreement on the content. Two points the review leaves implicit, which I record as
representation choices rather than plain "faithful": (1) the mark measure must be finite
(IsFiniteMeasure nu), so that the U-mean int_E U dnu is a bounded functional on L^2(nu). This is
harmless because the full-tuple benchmark is single-mark. The hypotheses 0 < beta_1, 0 < beta_2,
0 < nu(E) are redundant given positive definiteness (they are diagonal entries of M). (2) The
§7.1.2 clause, "Assumption 2.5 holds for the full-tuple benchmark through the 4x4 matrix", at the
reported parameters is obtained by applying the implication to its witness. That witness shows
positive definiteness at beta = nu(E) = c_G = 1 and lambda = (0.15, 0.10, 0.08, 0.06). The clause
is not stated as its own conjunct.
