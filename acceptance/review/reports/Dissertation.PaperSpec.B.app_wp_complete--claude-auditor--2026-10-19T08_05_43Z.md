### B:app:wp: Dissertation.PaperSpec.B.app_wp_complete
Pins: manuscript B None; project 6efd2a07b85a65093cd1b04064154b61a877b18a; hash ed839d34f480cba1aec7262f720f2dce (pl-fp-v1:f7db3cfca6f94de13ffb2ac880ca7f95a2ce987be987f8db66dfe4bf37683d77)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T08:05:43Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T07:47:18Z):
Reading (locked before any Lean is shown) -- spec:Dissertation.PaperSpec.B.app_wp_complete

Paper: appendices.tex 583-587 (App A.3 step (ii)): "The admissibility constraints on M -
conditional mean zero and the two conditional orthogonalities - are kernels of continuous linear
maps on the finite product of L^2 spaces, hence closed, so S_pi is complete and the fixed-point
argument of the continuation step below applies." S_pi (body.tex §3 "Discrete solution space"):
S_pi = S^2_pi(R^n) x S^2_pi(R^m) x H^2_{W,pi}(R^{m x d}) x H^2_{N,pi}(L^2(nu;R^m)) x M_pi(R^m), each
component F_{t_i}-adapted and square integrable; M_pi = {M in S^2_pi(R^m): M_0 = 0, M admissible}
(Def incr-adm: for every i and every square-integrable F_{t_i}-measurable L^2(nu)-integrand a:
E_i[DM_i] = 0, E_i[DM_i DW_i^T] = 0, E_i[DM_i (int a DNt_i)^T] = 0). Norm: max_i E|X_i|^2 +
max_i E|Y_i|^2 + sum tau E|Z_i|^2 + sum tau E||U_i||^2 + E|M_N|^2 (App A.3) or max_i E|M_i|^2 (§3);
equal on M_pi, and for fixed finite N equivalent to the product L^2 norm.

A faithful statement must contain:
* Setting: the standing discrete basis (filtration F_{t_i}, increments DW_i, compensated Poisson
  increments DNt_i over a sigma-finite countably generated (E, nu), L^2(nu;R^m) valued U), any
  dimensions n, m, d, any grid N >= 1 (tau = T/N). Increment identities need not be assumed for
  completeness, but may be (harmless).
* Claim (two parts): (1) the set of admissible M (with M_0 = 0, adapted, square integrable) is
  closed in the product of L^2(Omega, F_{t_i}; R^m) (all three constraints for ALL test integrands
  a); (2) S_pi, including the martingale channel, is complete: every Cauchy sequence in the S_pi
  norm (or an equivalent one) converges to an element of S_pi; equivalently S_pi is a closed subset
  of the (complete) finite product of L^2 spaces, adapted components included.
* Representation: elements as a.e.-classes (Lp) or functions modulo a.e. equality; completeness of
  the subtype / IsComplete / IsClosed in a Banach ambient space are all acceptable, as long as the
  admissibility constraint is the paper's (all test integrands a, conditional expectations w.r.t.
  F_{t_i}, the right increments), and the adaptedness constraint is kept (closed too).
* The ambient must really be the product of L^2 spaces over the filtration (not e.g. only
  deterministic sequences, which would make the claim trivial and miss it), and "closed" must not be
  trivialised by e.g. an empty constraint set or by a topology other than the L^2 one.
* No hypotheses beyond the setting; nothing to witness except that the setting exists.
* Paper does claim this (A.3(ii)).
Comparison (verdict recorded 2026-10-19T07:56:19Z):
Comparison -- spec:Dissertation.PaperSpec.B.app_wp_complete
(Lean: Dissertation/PaperSpec/B/AppA.lean:125-152; HVecCand and HVecCand.Dpi in
Dissertation/Aposteriori/HVecBare.lean:80-110, 213-220; HGridDrivers/L2IncrementStep;
witness Dissertation/Acceptance/B/AppAWitness.lean:34)

* Setting: any probability space and any grid drivers `HGridDrivers P N H` with a complete integrand
  space H (node sigma-algebras F_i, step tau > 0, increment maps I_i with the L^2 isometry, the
  orthogonality to the past and F_{i+1}-measurability). Broader than the paper's Brownian-Poisson
  basis, which is the instance D = levyL2GridDriversEnl with H = R^d x L^2(nu) (complete) and
  I_i(z, u) = z.DW_i + int u DNt_i.
* Admissibility as encoded: M_0 = 0 a.e.; E[DM_i | F_i] = 0; <I_i U, DM_i> = 0 for every
  square-integrable F_i-measurable integrand U. At the Levy instance this is the paper's three
  conditions (F_i-measurable multipliers absorbed into U, so the unconditional orthogonality over all
  U is the conditional one); per backward coordinate c (the vector M in R^m).
* Part (1), "the admissibility constraints on M are closed": an L^2 limit (node by node,
  coordinate by coordinate) M' of admissible M^j is again admissible (M'_0 = 0, martingale
  differences, orthogonal to every I_i U). Matches. (Adaptedness of the limit is not in part (1);
  the paper's sentence is about the three admissibility constraints, and adaptedness is covered by
  part (2).)
* Part (2), "S_pi is complete": S_pi is `HVecCand D n m` (square-integrable, node-adapted X, Y,
  integrands Z (= (Z_c., U_c) at the Levy driver), admissible M with M_0 = 0) - the paper's S_pi.
  The distance is `Dpi` = max_k E|dX_k|^2 + max_k E|dY_k|^2 + sum_i tau E||dZ_i||^2 + E|dM_N|^2,
  the squared stability norm of A.3 (with E|M_N|^2, which dominates every E|dM_k|^2 for
  martingale differences, as the paper notes). Every Dpi-Cauchy sequence converges in Dpi to an
  element of HVecCand: completeness. Cauchy in the squared distance = Cauchy in the norm. Matches.
* No junk: all integrals are of squares of L^2 functions (integrable); tau > 0 by the drivers.
* Hypotheses: only the setting; the witness exhibits grid drivers on R x L^2(delta_0) over a
  probability space (an intended Levy instance).
* The clause is printed (appendices.tex 583-587).
Verdict: broader (abstract drivers and integrand space), printed claim at the Levy grid drivers.
Witness: —
Verdict: broader — Broader: the statement holds over any grid drivers (node sigma-algebras with an abstract L^2
increment step I_i) and any complete integrand space H, with any numbers n, m of forward and backward
coordinates. Instantiation giving the printed claim: the drivers levyL2GridDriversEnl of the
paper's basis (enlarged Brownian-Poisson filtration at the nodes, I_i(z,u) = z.DW_i + int u DNt_i),
H = R^d x L^2(nu), n, m the dimensions of X and Y; there the encoded admissibility (M_0 = 0,
E[DM_i|F_i] = 0, <I_i U, DM_i> = 0 for all F_i-measurable L^2 integrands U) is the paper's
Definition 3.3, and HVecCand with the distance Dpi is S_pi with the squared stability norm of A.3.
Disagreements with the author's review (shown 2026-10-19T08:05:36Z): none. Same verdict (broader, instance at levyL2GridDriversEnl with H = R^d x L^2(nu)). One small
point both reviews agree on implicitly: part (i) does not state adaptedness of the limit M (the
paper's sentence is about the three admissibility constraints); adaptedness of limits is covered by
part (ii), whose limit lies in HVecCand.
