### B:abstract, B:def:Dc, B:discussion, B:prop:benchreg, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:zfeedback, B:sec8:fine-reference, B:thm:cont: Dissertation.Aposteriori.contErr
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash aa38f1b5e4c1f4f81ac7cf18f6830439 (pl-fp-v1:2921bd9db125bb54745de2fdaf22920b85c7d67fef1183a9fa28947fc9a7ac1b)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:26Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:30Z):
# Reading (locked): def contErr

Paper notion: Definition 5.1 (B:def:Dc), eq. (B:eq:Dc): the true continuous error of a candidate
Thetahat = (Xhat,Yhat,Zhat,Uhat,Mhat) against the continuous solution Theta=(X,Y,Z,U):
  D_c := max_{0<=i<=N-1} sup_{t in [t_i,t_{i+1}]} ( E|Xhat_i - X_t|^2 + E|Yhat_i - Y_t|^2 )
       + E|Xhat_N - X_T|^2 + E|Yhat_N - Y_T|^2
       + sum_{i=0}^{N-1} E int_{t_i}^{t_{i+1}} ( |Zhat_i - Z_t|_F^2 + ||Uhat_i - U_t||_{L^2(nu)}^2 ) dt
       + E|Mhat_N|^2.
Grid t_i = i T/N. The sup is of the SUM of the X and Y terms (single sup, §8.1.1 also says this);
sup of sum <= sum of sups -- a definition with separate sups would be a (slightly) different,
larger quantity; equivalent up to factor 2 but not identical.
Faithful Lean definition: exactly this real (or ENNReal) number, with:
 * closed cell [t_i,t_{i+1}] for the sup (inclusion of both endpoints; sup over half-open would be
   the same for right-continuous E|.|^2 maps only up to limits -- note);
 * Frobenius norm on Z, L^2(nu) norm on U;
 * the martingale term E|Mhat_N|^2 (continuous counterpart 0);
 * expectations of squared norms.
Edge cases: sSup over R of an unbounded set is junk 0 in Lean -- boundedness follows from X,Y in S^2
and the candidate in L^2, so harmless if both are assumed where used; an ENNReal formulation avoids
it. Expectation of a non-integrable square is junk 0 in R -- harmless under L^2 assumptions. Must
use the candidate's node values Xhat_i (constant on the cell) against X_t, as printed.
Comparison (verdict recorded 2026-10-19T03:44:58Z):
# Comparison: def contErr (Dissertation/Aposteriori/ContError.lean:49-66)

Lean (ENNReal-valued): sup_{i : Fin N} sup_{t in Icc t_i t_{i+1}} (E||Xhat_i - X_t||^2 +
E||Yhat_i - Y_t||^2) + E||Xhat_N - X_T||^2 + E||Yhat_N - Y_T||^2 + sum_{i : Fin N} E int_{Icc t_i
t_{i+1}} (||Zhat_i - zMat Z t||^2 + ||Uhat_i - uFib U t||^2) dt + sum_c E|Mhat^c_N|^2, with
t_i = gridPt T N i = i T/N; Xhat_i = xAt (EuclideanSpace (Fin n)), (Zhat_i, Uhat_i) = zuAt in
EuclideanSpace (Fin m x Fin d) (Frobenius) x L^2(nu; R^m) (via integrandCoordEquiv: row c is the
c-th coordinate's R^d integrand, consistent with zMat's (k,j) indexing), stateVec X t = X_t,
zMat = Z_t with Frobenius norm, uFib = L^2(nu;R^m) class of U_t(omega,.).
Against my reading (D_c of (B:eq:Dc)):
* max over 0 <= i <= N-1 and sup over the closed cell [t_i,t_{i+1}] of the SUM of X and Y terms:
  matches (single sup, closed cell).
* terminal terms at node N vs X_T, Y_T: matches.
* integral terms with Frobenius and L^2(nu) norms over each cell (closed vs half-open: null set),
  summed over i < N: matches.
* martingale term E|Mhat_N|^2 = sum over components c of E|Mhat^c_N|^2: matches.
* grid t_i = i T/N: matches.
* ENNReal formulation: avoids the sSup/expectation junk of a real-valued version. Matches (and is
  safer than R).
* Junk in uFib (0 when U_t(omega) not in L^2(nu)): for U in H^2_N this happens only on a
  dt x dP-null set, invisible to the integral. Harmless.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) The value is in [0, inf] (ENNReal), so there is no junk from sSup or
from expectations. (2) The candidate is in coordinates. Xhat_i and Yhat_i are Euclidean vectors;
(Zhat_i, Uhat_i) lies in EuclideanSpace (Fin m x Fin d) (the Frobenius norm) x L^2(nu;R^m) by a
linear isometry consistent with the indexing of zMat. E|Mhat_N|^2 is the sum over components. (3)
The time integrals run over closed cells, a null difference. (4) uFib is 0 where U_t(omega) is not
in L^2(nu), which for U in H^2_N is only a dt x dP-null set. As printed, the definition takes a
single sup over each closed cell of the sum of the X and Y terms.
Disagreements with the author's review (shown 2026-10-19T03:51:09Z): none
