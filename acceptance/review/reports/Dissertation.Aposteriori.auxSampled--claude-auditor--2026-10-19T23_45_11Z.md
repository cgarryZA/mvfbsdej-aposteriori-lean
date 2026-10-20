### B:lem:freezing-error: Dissertation.Aposteriori.auxSampled
Pins: manuscript B None; project 821bb01d6fd70ce69b59a3399cd3fd5ad77ae962; hash dc55467140dc0e0d60e574d78b0f9c1f (pl-fp-v1:3196d2ac49ddb306058353a029ff4b9963f2dc4e01b02cdbab28208e9bb8ea40)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T23:45:11Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T23:35:31Z):
Reading of the notion behind def:Dissertation.Aposteriori.auxSampled, locked before any Lean.
The passage (Lemma B.1) names "the auxiliary tuple Thetabar of (eq:auxcont)"; it is defined in
the proof of Proposition 5.? (body.tex ~line 995-1010).

Paper's notion. Given a continuous solution Theta = (X,Y,Z,U) in S and the uniform grid
t_i = i tau, tau = T/N:
 * sampled tuple Thetac_i = (X_{t_i}, Y_{t_i}, Zc_i, Uc_i) with Zc_i = tau^{-1} E[int_{t_i}^{t_{i+1}}
   Z_s ds | F_{t_i}], Uc_i = tau^{-1} E[int U_s ds | F_{t_i}] (Bochner, L^2(nu)-valued), law
   muc_i = Law(Thetac_i);
 * sampled coefficients psic_i = psi(t_i, Thetac_i, muc_i), psi in {b,sigma,f}, and
   hc_i(e) = h(t_i, Thetac_i, e, muc_i);
 * auxiliary tuple Thetabar = (Xbar, Ybar, Zbar, Ubar, Mbar) with Zbar = Zc, Ubar = Uc, Mbar = 0,
   Xbar_0 = Xc_0 = X_0, Ybar_0 = Yc_0 = Y_0, and for i = 0..N-1
   Xbar_{i+1} = Xbar_i + bc_i tau + sigmac_i DeltaW_i + int_E hc_i(e) Ntilde((t_i,t_{i+1}], de),
   Ybar_{i+1} = Ybar_i - fc_i tau + Zc_i DeltaW_i + int_E Uc_i(e) Ntilde((t_i,t_{i+1}], de),
   i.e. Xbar_i = X_0 + sum_{j<i}(...), Ybar_i = Y_0 + sum_{j<i}(...). The coefficients are
   evaluated along the SAMPLED tuple, not along Thetabar; no terminal condition is imposed on
   Ybar_N.
What a faithful Lean definition must be. A (pair of) grid-indexed random variables
Xbar, Ybar on i = 0..N defined by exactly these cumulative sums (values for i > N are junk and
harmless if never used), with:
 * the starting values X_{t_0} and Y_{t_0} of the given solution (not xi_0 replaced by
   something else, though X_0 = xi_0 a.s.);
 * DeltaW_i = W_{t_{i+1}} - W_{t_i};
 * the jump term the compensated-Poisson stochastic integral over (t_i,t_{i+1}] x E of the
   F_{t_i}-measurable L^2(nu) integrand (hc_i, resp. Uc_i). A pathwise formula
   int a dN - tau int a dnu agrees only when a is nu-integrable; for sigma-finite nu with
   L^2-only integrands it must be the L^2 (Ito) integral;
 * the sampled integrands Zc_i, Uc_i the conditional time-averages (not, e.g., Z_{t_i});
 * the coefficients evaluated at (t_i, Thetac_i, Law(Thetac_i)), the law being of the full
   sampled 4-tuple (or the state law in the state-law specialisation, if the model is so
   specialised consistently);
 * if Zbar, Ubar, Mbar are also part of the definition: Zc, Uc, 0.
Comparison (verdict recorded 2026-10-19T23:43:55Z):
Comparison: Dissertation.Aposteriori.auxSampled (Aposteriori/DiscgapAux.lean:222-253) against my
locked reading of the auxiliary tuple of (eq:auxcont).

Lean. It is a bare candidate over levyL2GridDriversEnl (node sigma-algebras enlJoint at i*tau,
tau = T/N, the increment step I_j over (t_j, t_{j+1}]):
 X a k = (sampledCand).X a 0 + cum (auxFwdStep a) k,
   auxFwdStep a j = tau * evalB_j,a + incr_j(evalS_j,a);
 Y c k = (sampledCand).Y c 0 - cum (auxBwdStep c) k,
   auxBwdStep c j = tau * evalF_j,c - incr_j((sampledCand).Z c j);
 Z = (sampledCand).Z; M = 0.
Here cum F k = sum_{j<k} F j for k in Fin (N+1), and k = 0 gives the empty sum.

Item by item against my reading.
 * Starting values: (sampledCand).X a 0 = X_a(gridPt T N 0) = X_a(0) and likewise Y. These are the
   given solution's X_{t_0}, Y_{t_0}, as in my reading (Xbar_0 = Xc_0, Ybar_0 = Yc_0). OK.
 * Recursion: Xbar_k = Xbar_0 + sum_{j<k}(bc_j tau + sigmac_j DeltaW_j + int hc_j DeltaNtilde_j),
   coordinatewise. The forward integrand of coordinate a is evalS_j,a = (row a of
   sigma(t_j,Thetac_j,Law Thetac_j), coordinate a of h(t_j,...)) in R^d (+)_2 L^2(nu), and its
   increment is sigma_a . DeltaW_j + int h_a DeltaNtilde_j. Ybar_k = Ybar_0 + sum_{j<k}(-fc_j tau +
   Zc_j DeltaW_j + int Uc_j DeltaNtilde_j), coordinate c using (row c of Zc_j, coordinate c of
   Uc_j). OK. No terminal condition is imposed on Ybar_N. OK.
 * Coefficients: evalB, evalS, evalF of (sampledCand).toTuple read C at gridPt T N j = t_j, at the
   node state, which is sampledTuple = (X_{t_j}, Y_{t_j}, zCell, uCell) (nodeState_sampledCand),
   and at the law lawP2 P of that full 4-tuple. They are evaluated along the SAMPLED tuple, not
   along Thetabar. OK.
 * Sampled integrands: zCell, uCell are (b-a)^{-1} E[int_{[t_j,t_{j+1}]} V ds | F_{t_j}], with uCell
   the L^2(nu;R^m)-valued Bochner conditional expectation. They are the conditional time
   averages, not Z_{t_j}. OK.
 * Increments: incr_j U is, when U is in L^2 and strongly F_{t_j}-measurable, a strongly
   F_{t_{j+1}}-measurable representative of I_j U, and 0 otherwise. I_j (levyL2StepOver) is the
   continuous linear extension to square-integrable F_{t_j}-measurable integrands of
   1_B (z,u) -> 1_B (sum_l z_l (W^l_{t_{j+1}} - W^l_{t_j}) + int_(t_j,t_{j+1}] int u dNtilde),
   B in F_{t_j}. This is the L^2 (Ito) stochastic integral over the cell, not a pathwise
   int a dN - tau int a dnu, as my reading requires. The junk branch (0) is never taken here.
   EvalMemLp (hI) gives the L^2 condition for evalS, and JointBorel (adapted_evalS) gives the
   F_{t_j}-measurability. sampledCand.Z is L^2 and F_{t_j}-measurable by construction. OK.
 * Zbar = Zc, Ubar = Uc (packed per backward coordinate) and Mbar = 0. OK.
 * Indices: X, Y on Fin (N+1) (nodes 0..N), Z on Fin N. There are no junk indices.
 * Arguments hI : EvalMemLp and hJ : JointBorel are proof arguments (Props). By proof irrelevance
   the value does not depend on them; they only certify that the increments are of L^2 adapted
   integrands, which the paper presupposes when it writes (7.1).

VERDICT: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices, each harmless:
1. The tuple is stored coordinatewise. The forward coordinate a uses the integrand (row a of sigma,
   coordinate a of h) in R^d (+)_2 L^2(nu), and the backward coordinate c uses (row c of Zc,
   coordinate c of Uc). The Euclidean and Frobenius norms and L^2(nu;R^k) = (+)_k L^2(nu) make
   this isometric to the paper's vector form.
2. The increment sigma DeltaW + int h DeltaNtilde over (t_j, t_{j+1}] is the L^2 increment step:
   the continuous linear extension from F_{t_j}-simple integrands of the cell map
   z.DeltaW + int u dNtilde. This is the Ito-Levy integral of an F_{t_j}-measurable L^2 integrand
   over the cell. A strongly F_{t_{j+1}}-measurable representative is used, a.s. equal to it. The
   0-junk branch of incr is never taken: hI gives the L^2 condition and hJ the measurability.
3. Proof arguments hI (square integrability of the sampled coefficients) and hJ (joint Borel
   measurability) are required to build the term. The paper presupposes both when it writes
   (7.1), and the value does not depend on them.
4. The tuple is packaged as a bare candidate in S_pi with Zbar = Zc and Mbar = 0, as the paper
   defines it.
Disagreements with the author's review (shown 2026-10-19T23:45:05Z): none. I agree that the tuple is the same (7.1) tuple and that only the proof argument changed,
from a nodal Assumption 2.3 bound to EvalMemLp; the value does not depend on that proof argument.
One remark on completeness: the review should note that the increments are the L^2 cell steps,
whose 0-junk branch is never taken because EvalMemLp and JointBorel supply the L^2 and
F_{t_j}-measurability conditions. It should also note that the starting values are the
solution's X_0, Y_0.
