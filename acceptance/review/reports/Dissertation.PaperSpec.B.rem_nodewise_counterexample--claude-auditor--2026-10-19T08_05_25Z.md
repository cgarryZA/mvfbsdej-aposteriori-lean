### B:rem:nodewise: Dissertation.PaperSpec.B.rem_nodewise_counterexample
Pins: manuscript B None; project 6efd2a07b85a65093cd1b04064154b61a877b18a; hash ed839d34f480cba18eb7fbca0074c302 (pl-fp-v1:de5d9669972236716db0e94c2e67f61f191910fe730b4d272ab3cdf285793df4)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T08:05:25Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T07:42:56Z):
# Reading: spec:Dissertation.PaperSpec.B.rem_nodewise_counterexample (Remark 3.2, last paragraph)

Clause: the y|y| perturbation at T/2 of the linear benchmark keeps the continuous assumptions
with their constants, but violates every nodewise Lipschitz and every nonnegative monotonicity
bound at the node t_{N/2} of every even grid.

Setting. Linear benchmark of Sec. 7.1.1 specialised to m = n = d = 1, G = 1 (so G^+G = 1,
G* = 1, c_G = 1, ||G|| = 1): b = abar E X - beta1 y, sigma = sigma0 - beta1 z,
h(e) = h0 - beta1 u(e), f = beta2 x + cbar E X, g = x + Gbar E X; law argument is a law
on H = R x R x R x L^2(nu) (state-law specialisation: only the X-mean enters). Benchmark
parameters beta1, beta2, abar, cbar, Gbar, sigma0, h0, T, nu (single mark of mass nu(E) in the
protocol; general nu harmless). For the "keeps the assumptions" half, the benchmark must
satisfy the hypotheses (Remark C.x joint-admiss: determinant condition
(beta2+cbar)beta1 > abar^2 c_G/4, constants alpha = 1, betahat_i = min(beta_i, lambda_min),
L = max{beta1, beta2, |abar|+|cbar|, max(1,|Gbar|)}).

Perturbed drift: b'(t,theta,mu) = b(t,theta,mu) + y|y| if t = T/2, = b(t,theta,mu) otherwise.

A faithful statement must contain:
(A) continuous assumptions kept with their constants: b' = b off the Lebesgue-null set {T/2},
    so the dt-a.e. interior Lipschitz (Ass. 2.3) and interior monotonicity (Ass. 2.5)
    conditions hold for the perturbed coefficients with the same constants (L, beta_hat1,
    beta_hat2) that the benchmark has; (terminal conditions on g are untouched). Acceptable
    forms: the a.e. assumptions stated as such for the perturbed coefficients; or at least
    "b' t = b t for all t != T/2" together with "{T/2} is null" (weaker but carrying the content).
(B) for every even N >= 2 (grid t_i = i T/N, so t_{N/2} = T/2):
    (B1) for every L >= 0 the interior Lipschitz inequality at t_{N/2} fails for some pair of
         diagonal inputs (paper: (0,r,0,0), (0,-r,0,0) with Dirac laws, r large);
    (B2) for every beta1', beta2' >= 0 the interior monotonicity inequality at t_{N/2}
         fails for some pair (same inputs, r > beta1).
    Quantifier order: N even, then for all constants, exists inputs. The negation of the
    nodewise condition "for all inputs the inequality holds".
Remarks: deterministic inputs with Dirac laws are diagonal inputs (constants in
L^2(Omega,F_t;H)), so exhibiting a deterministic point counterexample suffices; a Lean
statement using only points/Dirac laws for the failure part is a harmless representation if
it is a failure of the condition the convention requires. The failure of the b-part of the
Lipschitz sum suffices since the other differences are >= 0. The W2 distance of two Dirac
masses must be the H-distance (2r here). The monotonicity failure must hold for every
nonnegative beta1', beta2' (not only the benchmark's). Narrower if it fixes benchmark
parameters to a single numerical instance (the remark is about "the linear benchmark", so a
fixed admissible parameter set would be a narrowing but the remark arguably speaks of the
benchmark as one example; any admissible parameter set should do). Broader is fine if it drops
admissibility for (B) (B does not need it).
Comparison (verdict recorded 2026-10-19T07:50:38Z):
# Comparison: rem_nodewise_counterexample

Lean (PaperSpec/B/Sec3Nodes.lean:92-129) against my locked reading.

Setting.
* Lean quantifies over an ARBITRARY filtered probability space (Omega, F, P) and any
  sigma-finite countably generated (E, nu); the paper's statement is on the standing enlarged
  Brownian-Poisson basis. All conditions in the statement (Ass. 2.2, 2.3, 2.5, (2.3),
  Convention 3.1, LipInteriorAt, Mono27At) are defined relative to (F, P) via the diagonal D_t
  of strongly F_t-measurable L^2 tuples with their laws (diagonalInputs), so the Lean claim is a
  generalisation; the standing basis is the instance F = enlJoint G0 D hG0.
* Benchmark: benchCoeffs nu 1 abar cbar Gbar beta1 beta2 sigma0 h0 at m = n = d = 1 is
  b = abar m_X(mu) - beta1 y, sigma = sigma0 - beta1 z, h = h0 - beta1 u, f = beta2 x + cbar m_X,
  g = x + Gbar barycentre - exactly the paper's benchmark (G = 1, G^+G = id). sigma0, h0 (an
  element of L^2(nu), possibly mark-dependent) and T > 0 general: broader than the reported
  T = 1, sigma0 = h0 = 0.5, single mark.
* Perturbation: benchYAbsYCoeffs = benchCoeffs.perturb (yAbsYPerturbAt T), with
  p_b(t, theta, mu) = if t = T/2 then y|y| else 0, other channels and g unchanged. Exactly the
  printed b(T/2, theta, mu) + y|y|.
* Parameter hypotheses: 0 < T, beta1 > 0, beta2 >= 0, Gbar >= 0, abar^2/4 < (beta2+cbar) beta1
  (the determinant condition at c_G = 1), xi0 strongly F_0-measurable and in L^2. These are the
  hypotheses under which Remark D.2/D.4 make the benchmark admissible; all reported settings
  (beta = 1, 2, 0.3 with couplings 0.2) satisfy them. Matches "the linear benchmark ... which
  satisfies the conditions at every t".

Conclusion, item by item.
(A) "continuous-time model and its constants are unchanged":
   - exists L, alpha, b1, b2 with C0 satisfying (2.3), Ass 2.2, Ass 2.3 (L), Ass 2.5
     (G = 1, alpha, b1, b2, including the admissible-constant constraints), Convention 3.1 on
     EVERY grid (the "satisfies the conditions at every t" part), and C satisfying Ass 2.3 and
     Ass 2.5 with the same constants;
   - C satisfies (2.3) and Ass 2.2;
   - for every L (resp. every G, alpha, b1, b2): Ass 2.3 (resp. 2.5) for C <-> for C0. This is
     stronger than my minimum reading ("same constants serve") and is the exact content of
     "its constants are unchanged".
(B) For every k >= 1, at gridPt T (2k) k = k * (T/(2k)) = T/2 (node t_{N/2} of the grid with
   N = 2k steps; covers exactly the even N >= 2):
   (B1) for every real L', not LipInteriorAt F P (T/2) L' C - the interior bound of Ass 2.3 at
        the node fails for every constant (paper: "for every L");
   (B2) for every b1, b2 >= 0, not Mono27At F P (T/2) 1 b1 b2 C - (2.7) at the node fails for
        all nonnegative constants (paper: "for every beta1, beta2 >= 0").
   Quantifier order N even, then constants, then (inside the negation) existence of inputs - as
   in my reading.

Representation points.
* Mono27At includes integrability of the pairing as a conjunct (representation of "the
  expectation exists"), so its negation can in principle be met by a non-integrable pairing
  rather than by the inequality failing. That is the faithful negation of the assumption as
  formalised (Mono27At is a reviewed definition), and the paper's deterministic inputs make the
  inequality itself fail; the printed claim "Assumption 2.5 fails at the node" is the negation
  of the assumption, so this is harmless.
* W2 is the genuine Hilbert-norm 2-Wasserstein distance (w2H via w2 = sqrt inf of transport
  cost over couplings); laws are push-forwards (lawP2).
* Lean's failure claims are over all real L' (not only L' >= 0): broader, harmless.

Witness: rem_nodewise_counterexample_hypotheses exhibits a probability space carrying a Levy
driver with d = 1, nu = Dirac (single mark), the paper's enlarged filtration, xi0 ~ N(0,1)
F_0-measurable and in L^2, and the parameter inequalities at T = 1, abar = cbar = Gbar = 1/5,
beta1 = beta2 = 1 - the reported benchmark. Hypotheses can be met at an intended instance.

Is it a claim of the paper at this revision? Yes - the last paragraph of Remark 3.2.

Verdict: broader (more general setting and parameter range); the printed claim is the instance
below.
Witness: —
Verdict: broader — Broader than printed: the Lean quantifies over every filtered probability space (F, P), every
sigma-finite countably generated mark space, every horizon T > 0, every sigma0, h0 in L^2(nu),
and every parameter set meeting Remark D.2's hypotheses (beta1 > 0, beta2 >= 0, Gbar >= 0,
abar^2/4 < (beta2+cbar) beta1). The printed claim is the instance F := enlJoint G0 D hG0 (the
standing augmented W,N,F0 filtration of a Levy driver D with d = 1), nu := the single mark of the
protocol, T := 1, abar = cbar = Gbar := 0.2, beta1 = beta2 := 1 (or 2, 0.3), sigma0 = h0 := 0.5,
xi0 ~ N(0,1) F_0-measurable; even N = 2k, k >= 1. Other representation choices (integrability
conjunct inside Mono27At, failure over all real L') are harmless.
Disagreements with the author's review (shown 2026-10-19T08:05:15Z): No disagreement with the verdict (broader) or the correspondence. One point the author's review
does not mention: Mono27At contains the integrability of the pairing as a conjunct, so
"not Mono27At" can be met by a non-integrable pairing at some L^2 input pair rather than by a
failure of the inequality itself. That is the negation of the assumption as formalised (and the
paper's deterministic inputs do make the inequality fail), so it does not change the verdict, but
a review should record it.
