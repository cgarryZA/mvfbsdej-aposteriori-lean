### B:prop:lawbridge: Dissertation.PaperSpec.B.prop_lawbridge
Pins: manuscript B None; project 6efd2a07b85a65093cd1b04064154b61a877b18a; hash ed839d34f480cba1c2def165c6b41baf (pl-fp-v1:33a1f718a964e782e9d58193aa8c5f51f26c9148603b9a1ac02840b76df6526f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T08:05:51Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T07:44:03Z):
# Reading: spec:Dissertation.PaperSpec.B.prop_lawbridge (Proposition C.2, all three displays)

Setting: standing basis of Sec. 2 (Brownian W in R^d, Poisson random measure with intensity
dt nu(de), sigma-finite countably generated mark space, filtration = augmentation with F_0),
horizon T > 0, uniform grid t_i = i T/N (N >= 1), tau = T/N, xi_0 in L^2(F_0; R^n);
deterministic jointly Borel coefficients b, sigma, h, f on [0,T] x H x P2(H) and g on
R^n x P2(R^n), with H = R^n x R^m x R^{m x d} x L^2(nu;R^m).

Hypotheses:
 * Assumption C.1 (off-diagonal law regularity): exists L_mu < infinity (>= 0) with, for EVERY
   t in [0,T], theta in H, mu, rho in P2(H): |psi(t,theta,mu) - psi(t,theta,rho)| <=
   L_mu W2(mu,rho) for psi in {b, sigma (Frobenius), h (L^2(nu) norm), f}, and
   |g(x,rho) - g(x,rho')| <= L_mu W2(rho,rho') for x in R^n, rho,rho' in P2(R^n).
 * candidate hatTheta in S_pi (adapted X,Y for i <= N with finite second moments; Z,U for
   i < N square-integrable F_{t_i}-measurable; M admissible, M_0 = 0).
 * any law flow rho_i in P2(H), i < N, and rho_N in P2(R^n).
 (No Lipschitz/monotonicity assumption is stated. Implicitly the estimator must be a finite
 real for the square-root display to make sense; a Lean statement may add standing
 integrability making the coefficient evaluations square-integrable, or use extended values;
 an added hypothesis guaranteeing finiteness that the paper's standing setting supplies
 (Ass. 2.1+2.2) is a harmless representation only if it is implied by the standing
 assumptions; a hypothesis beyond them would narrow.)

Definitions: Epi as in (3.x): E|X_0 - xi_0|^2 + E|Y_N - g(X_N, Law X_N)|^2 +
max_{i<N} E|C^X_i|^2 + max_{i<N} E|C^Y_i|^2, coefficients at the candidate's own laws
hatmu_i = Law(X_i,Y_i,Z_i,U_i), i < N. Epi^plug(rho): same with hatmu_i -> rho_i in all four
interior coefficients and Law(X_N) -> rho_N in g. W(rho) = max{ max_{i<N} W2(hatmu_i, rho_i),
W2(Law X_N, rho_N) }.

Conclusion, with a universal constant C (chosen FIRST, before dimensions, T, N, nu, the
coefficients, L_mu, the candidate and rho):
 (1) | sqrt(Epi^plug(rho)) - sqrt(Epi) | <= C L_mu (1+T) W(rho);
 (2) Epi <= 2 Epi^plug(rho) + C L_mu^2 (1+T)^2 W(rho)^2;
 (3) Epi^plug(rho) <= 2 Epi + C L_mu^2 (1+T)^2 W(rho)^2.
 (C in (2),(3) may differ from the one in (1) but must be universal.)
Quantifier order: exists C, forall everything. A C depending on m,n,d, nu, T or N is narrower
(weaker). W2 must be the 2-Wasserstein distance on P2(H) (H with the product Hilbert norm,
Frobenius on matrices) and on P2(R^n). The laws are the push-forwards under P.
Witness should show the hypotheses can be met (e.g. the linear benchmark with any candidate).
Comparison (verdict recorded 2026-10-19T07:54:22Z):
# Comparison: prop_lawbridge (Prop. C.2)

Lean: PaperSpec/B/AppC.lean:31-62.

Constant: `∃ K : ℝ, 0 < K ∧ ∀ {Ω} G0 ... (n m d) P D ... T L Lμ C ...` - K is chosen before the
basis, the dimensions, the mark space, T, N, the coefficients, L, Lμ, the candidate and the law
flow: a universal constant, as printed. The same K serves all three displays (the printed
generic C may differ between them; a common one is stronger). Matches.

Setting: every Levy driver D (any d, any sigma-finite countably generated nu) on the standing
enlarged filtration enlJoint G0 D hG0 with G0 independent; uniform grid t_i = gridPt T N i,
tau = T/N > 0 (hτ), grid drivers levyL2GridDriversEnl (increments z . dW_j + int u dNtilde_j on
the cells). Matches §2/§3.

Hypotheses:
* AssumptionC1 T Lμ C: for every t in [0,T], theta in H, mu, rho in P2(H),
  ||psi(t,theta,mu) - psi(t,theta,rho)|| <= Lμ W2H(mu,rho), psi in {b, sigma, h, f}, and
  |g(x,rho) - g(x,rho')| <= Lμ W2(rho,rho') - Assumption C.1 exactly (W2 the genuine
  Hilbert-norm / Euclidean 2-Wasserstein distance).
* JointBorel T C ((2.3), standing in §2.3: "all five are deterministic jointly Borel"),
  LipTerminal ... L C.g ((2.6), terminal half of Ass. 2.3) and LipInteriorAt at every node
  t_i, i < N (the interior Lipschitz bound at the nodes = Convention 3.1's Lipschitz half).
  These are NOT in the printed hypothesis "Let Assumption C.1 hold". They are what makes the
  residuals square integrable (so Epi is a finite real and the square-root display is
  meaningful); they are implied by the paper's "Standing assumptions" (§2.4, Ass. 2.3) together
  with Convention 3.1, which the paper says all discrete a-posteriori results require. The Lean
  assumes less than the standing set (no Ass. 2.2, 2.4, 2.5). Without them the printed
  statement is ill-formed when Epi = +inf (inf - inf), and the only cases lost are coefficients
  satisfying C.1 that are not nodewise Lipschitz - outside the paper's standing setting. I count
  this as a representation choice, not a narrowing.
* Candidate Θ : HVecCand (levyL2GridDriversEnl ...) n m: X, Y at nodes 0..N, square integrable
  and F_{t_i}-adapted; integrands (row c of Z, U_c) in R^d (+)_2 L^2(nu) at steps i < N,
  F_{t_i}-measurable, square integrable; M square-integrable adapted, M_0 = 0 a.s., martingale
  differences orthogonal to I_i(U) for every square-integrable F_{t_i}-measurable integrand U
  (equivalent to the conditional orthogonality of Def. 3.3). = S_pi.
* xi0 arbitrary (paper: xi0 in L^2(F_0)); rho : Fin N -> P2(H) (interior, i < N) and
  rho : P2(R^n) terminal - the printed law flow (rho_i)_{i<N} in P2(H), rho_N in P2(R^n).

Definitions: Θ.Epi = sum_a E(X_{a,0} - xi0_a)^2 + sum_c E(Y_{c,N} - g(X_N, Law X_N)_c)^2
+ max_i sum_a E(C^X_{i,a})^2 + max_i sum_c E(C^Y_{i,c})^2, with C^X_i = X_{i+1} - X_0 -
sum_{j<=i}(tau b(t_j, Θ_j, Law Θ_j) + I_j(sigma, h)(t_j, Θ_j, Law Θ_j)) and C^Y_i = Y_{i+1} -
Y_0 + sum_{j<=i}(tau f_j - I_j(Z_j,U_j)) - M_{i+1}; Θ_j the node state (X_j, Y_j, Z_j, U_j)
and its law lawP2 = Law(X_j,Y_j,Z_j,U_j) for j < N. = Def. 3.9. EpiPlug replaces the node laws
by rho_j in b, sigma, h, f and Law X_N by rho in g: = the printed Epi^plug. lawGap = max(max_i
W2H(Law Θ_i, rho_i), W2P(Law X_N, rho)) = the printed W(rho). (Junk: incr is 0 for an integrand
not square integrable or not F_{t_i}-measurable; under the hypotheses the evaluations are
measurable and square integrable, so no junk enters.)

Conclusion: |sqrt EpiPlug - sqrt Epi| <= K Lμ (1+T) lawGap; Epi <= 2 EpiPlug + K Lμ^2 (1+T)^2
lawGap^2; EpiPlug <= 2 Epi + K Lμ^2 (1+T)^2 lawGap^2. Exactly the three printed displays.

Witness: prop_lawbridge_hypotheses gives the linear benchmark (abar = cbar = Gbar = 1/5,
beta = 1, sigma0 = h0 = 1/2) on a Levy driver with d = 1, nu = Dirac, the enlarged filtration,
with JointBorel, LipTerminal, AssumptionC1 and the node Lipschitz bounds on every grid N >= N0
at T = 1 - an instance the paper intends (its linear benchmark is scored with the plug-in law).

Claimed at this revision: yes (Prop. C.2, appendices.tex:853).

Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the hypotheses add (2.3) joint Borel measurability, the terminal
Lipschitz bound (2.6) and the interior Lipschitz bound of Ass. 2.3 at every grid node
(Convention 3.1's Lipschitz half). The printed proposition names only Ass. C.1, but these are
part of the paper's standing assumptions (§2.4 "Standing assumptions", and Convention 3.1, which
all discrete a-posteriori results require), the Lean uses fewer of them than are standing, and
they are what make Epi a finite real so that the square-root display is meaningful; the only
cases dropped are C.1-coefficients outside the standing setting. (2) xi0 is arbitrary rather than
in L^2(F_0) (broader; for a non-L^2 xi0 the same junk-valued initial term appears on both sides).
(3) One universal K > 0, chosen before everything, serves all three displays (the paper's generic
C). (4) Squared Euclidean norms are written as coordinate sums of squares, and admissibility of M
is stated as unconditional orthogonality to I_i(U) for all F_{t_i}-measurable U, which is
equivalent to Def. 3.3's conditional identities.
Disagreements with the author's review (shown 2026-10-19T08:05:33Z): Disagreement on the label only, not on the substance. The author calls the proposition broader,
on the reading that Prop. C.2 is stated inside the standing framework (Ass. 2.2-2.5 and
Convention 3.1), of which the Lean assumes only a part. Against the printed hypothesis list,
which names Assumption C.1 alone, the Lean ADDS (2.3), (2.6) and the nodewise interior Lipschitz
bound; it drops the coefficient systems that satisfy C.1 but not those bounds and still have a
finite estimator. Calling the result "broader" therefore depends on that reading of the setting.
The §2.1 sentence the author cites says only that the assumptions are formulated on the enlarged
basis; the support for the reading is the heading "Standing assumptions" (§2.4) and
Convention 3.1. I accept that reading, but I record the added hypotheses as a representation
choice (they make Epi a finite real, so that the square-root display is meaningful) rather than
call the proposition broader without qualification. I agree that the universal K is chosen first,
that one K serves all three displays, that Epi, EpiPlug and lawGap match the printed objects,
that xi0 is general, and that the witness is a non-degenerate intended instance.
