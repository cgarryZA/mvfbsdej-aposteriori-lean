### B:rem:direct-benchmark-mono, B:subsec:benchmark-protocol, B:tab:certcard: Dissertation.PaperSpec.B.tab_certcard_rank_geometry
Pins: manuscript B None; project 821bb01d6fd70ce69b59a3399cd3fd5ad77ae962; hash ed839d34f480cba171fd5d659394b304 (pl-fp-v1:e28f5c5203a875940da958cb6421f76b9855d6c012a05c77655d921cf5b7001d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T23:45:05Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T23:35:31Z):
Reading of the clause "All three actual rank-case matrices have full possible rank and satisfy
their own determinant condition" (rank row of Table D.1 B:tab:certcard, Remark D.2
B:rem:direct-benchmark-mono, section 8.1.1 B:subsec:benchmark-protocol), locked before any Lean.

What the paper says.
 * Linear benchmark (8.1.1): b = abar G^+G E X - beta1 G^T Y, sigma = sigma0 - beta1 G^T Z,
   h(e) = h0 - beta1 G^T U(e), f = beta2 G X + cbar G E X, g = G X + Gbar G E X; T = 1;
   one mark, nu(E) = 1; sigma0 = h0 = 0.5. G in R^{m x n}.
 * Rank cases (section 9.1.? B:ssec:rank): (n,m) = (2,1) [m<n], (2,2) [m=n], (1,2) [m>n].
   The paper does NOT print the entries of these three G matrices.
 * Table D.1 rank row: beta1 = beta2 = 1, alpha = 1, abar = cbar = Gbar = 0.15, Assumption 2.5
   "yes".
 * Assumption 2.4: G of full rank (rank = min(m,n)), s_min(G) > 0 its smallest singular value
   (the smallest of its min(m,n) singular values), c_G = s_min(G)^{-2}.
 * Remark D.2: the only indefinite term is controlled by positive definiteness of
   [[beta2+cbar, -abar sqrt(c_G)/2], [-abar sqrt(c_G)/2, beta1]]; with positive diagonal this is
   exactly the determinant condition (beta2+cbar) beta1 > abar^2 c_G / 4; "each benchmark
   setting is checked against it with its own c_G"; "the vector rank-deficient cases
   (c_G = s_min(G)^{-2}) follow from the same determinant condition". 8.1.1: "each setting meets
   that condition at its own c_G".

What a faithful proposition for this clause must contain.
 * The three concrete matrices G_{(2,1)} in R^{1x2}, G_{(2,2)} in R^{2x2}, G_{(1,2)} in R^{2x1}
   that the paper's rank-case experiments actually use (provenance outside the printed text:
   the benchmark code/config at the paper's revision; the review must check this provenance,
   because the paper's text cannot decide it). Not "for all full-rank G of these shapes" (false:
   c_G can be arbitrarily large) and not "there exist such G" (weaker than the claim about the
   actual settings).
 * For each: rank G = min(m,n).
 * For each, with beta1 = beta2 = 1 and abar = cbar = 0.15 (the rank row), and c_G =
   s_min(G)^{-2} computed from that G's own smallest singular value (for a wide/tall G: smallest
   singular value among the min(m,n) nonzero ones, i.e. from the smaller Gram matrix):
   (beta2 + cbar) * beta1 > abar^2 * c_G / 4, i.e. 1.15 > 0.005625 c_G, i.e. c_G < ~204.4,
   s_min(G) > ~0.06994. Equivalent formulations (positive definiteness of the 2x2 matrix,
   lambda_min > 0) acceptable.
 * Junk to exclude: c_G computed from the n x n Gram G^T G when m < n has smallest eigenvalue 0,
   and 1/0 = 0 in Lean would make the condition trivially true; c_G must be the paper's.
 * alpha, Gbar, sigma0, h0, nu(E), T do not enter this clause; whether Assumption 2.5 itself
   follows is a separate clause (not required here, harmless if included and true).
The clause is something the paper claims at this revision (Remark D.2 and 8.1.1 assert each
rank setting meets the determinant condition at its own c_G; Assumption 2.4 demands full rank).
Comparison (verdict recorded 2026-10-19T23:43:08Z):
Comparison: Dissertation.PaperSpec.B.tab_certcard_rank_geometry (PaperSpec/B/AppDCertificates.lean:55-64)
against my locked reading.

Lean: with Gwide = [[1, 1/2]] in R^{1x2}, Gsquare = [[1, 3/10],[1/5, 1]] in R^{2x2},
Gtall = [[1],[1/2]] in R^{2x1}:
rank Gwide = 1, rank Gsquare = 2, rank Gtall = 1, and for each G,
(3/20)^2 * (sMin G ^ 2)^{-1} / 4 < (1 + 3/20) * 1.

Item by item.
 * The three concrete matrices. The paper does not print them. The docstring cites the case_arrays
   of the paper's benchmark code. I checked the manuscript repository
   /home/user/mvfbsdej-aposteriori, whose HEAD is the pinned 9d76681b:
   `git show 9d76681b:mvfbsdej/benchmarks/vector.py`, make_case. There "m<n" gives n,m = 2,1 and
   G = [[1.0, 0.5]]; "m=n" gives 2,2 and G = [[1.0, 0.3],[0.2, 1.0]]; "m>n" gives 1,2 and
   G = [[1.0],[0.5]]. BASE has beta1 = beta2 = 1 and mv = 0.15, and abar = cbar = Gbar = mv
   (B0 = mv pinv(G) G, F0 = mv G, Gbar = mv G). The Lean matrices are exactly these, in the Lean
   convention Matrix (Fin m) (Fin n) for G in R^{m x n}, and (n,m) = (2,1), (2,2), (1,2) as
   printed in section 9.1.2. So these are the actual rank-case matrices: neither "for all
   full-rank G" (false) nor "there exists G" (weaker).
 * Full rank. rank = min(m,n) for each: 1, 2, 1 (Mathlib Matrix.rank over R). OK.
 * c_G = s_min(G)^{-2}. sMin (WellPosedness/System/FullRank.lean) is the square root of the least
   eigenvalue of G^T G when n <= m, and of G G^T when m < n: always the smaller Gram matrix, so it
   is the smallest of the min(m,n) singular values. For Gwide (m = 1 < n = 2) it uses G G^T = [1.25],
   not the 2x2 G^T G, which has a zero eigenvalue. So the junk route 1/0 = 0 is not taken. The
   rank conjuncts plus sMin_pos make s_min > 0, so the inverse is the true c_G.
   Values: Gwide and Gtall have s_min^2 = 1.25 and c_G = 0.8; Gsquare has G^T G =
   [[1.04,0.5],[0.5,1.09]], lambda_min = (2.13 - sqrt(1.0025))/2 ~ 0.5644, c_G ~ 1.772.
 * Determinant condition (beta2 + cbar) beta1 > abar^2 c_G / 4 at beta1 = beta2 = 1 and
   abar = cbar = 0.15 = 3/20 (rank row of Table D.1): written as abar^2 c_G/4 < (1 + 3/20)*1.
   Exactly the printed condition, each with its own c_G. True: 0.0045, 0.0045 and ~0.00997, all
   < 1.15.
 * alpha, Gbar, sigma0, h0, nu(E), T are not part of this clause, as in my reading. Assumption 2.5
   for these instances is not stated here; it follows by instantiating the Remark D.4 clause
   (see coverage).
 * No hypotheses, so no witness is needed and nothing can be vacuous.
 * The paper claims this at 9d76681b: Remark D.2 says "each benchmark setting is checked against
   it with its own c_G", and "the vector rank-deficient cases (c_G = s_min(G)^{-2}) follow from the
   same determinant condition". Section 8.1.1 says "each setting meets that condition at its own
   c_G". Assumption 2.4 says "G of full rank".

VERDICT: faithful with representation choices. The only choice is the source of the unprinted
matrices (the pinned benchmark code, checked), together with the exact rationals 3/20 for 0.15 and
3/10, 1/5, 1/2 for the code's decimals.

COVERAGE (rank-case row of Table D.1, B:tab:certcard, acceptance/claims.json).
The claim has three clauses: tab_certcard_scalar (scalar rows), tab_certcard_rank_geometry (this
unit), and rem_joint_admiss (Remark D.4: for every G of full rank, beta1 > 0, beta2 >= 0
(> 0 if n < m), cbar, Gbar >= 0 and the determinant condition, the linear benchmark satisfies
JointBorel, Assumptions 2.2, 2.3, 2.5 with alpha = 1 and min(beta, lambda_min) > 0, Convention 3.1
for every N, Assumption C.1 and omega = 0).
 * Every assertion of the rank row is stated, but only jointly. The rank row asserts that the
   three rank instances (beta1 = beta2 = 1, alpha = 1, abar = cbar = Gbar = 0.15) satisfy
   Assumption 2.5. No single clause says this. rank_geometry supplies exactly the hypotheses
   rem_joint_admiss needs at the three actual matrices (full rank and the determinant condition;
   beta, cbar, Gbar >= 0 are immediate), and rem_joint_admiss then gives Assumption 2.5 with
   alpha = 1 and floors min(1, lambda_min). The composition is an instantiation, not a further
   argument. The table's sigma0 = h0 = 0.5, nu(E) = 1, T = 1 are covered because rem_joint_admiss
   holds for every sigma0, h0, nu and T > 0. The "beta1 = beta2" column is read, as in the scalar
   clause, as the benchmark's coefficient parameters, with the constants of Assumption 2.5 being
   alpha = 1 and min(beta, lambda_min) (Remark D.4). This is a reasonable reading of "monotonicity
   parameters" together with the caption's pointer to the eigenvalue floors.
 * Clauses stating more than the passage: rank_geometry states nothing the passage does not
   claim, because full rank and the determinant condition are claimed by Remark D.2, section 8.1.1
   and Assumption 2.4, to which the caption points. rem_joint_admiss, listed under this claim,
   states more than the table: Convention 3.1, Assumption C.1 and omega = 0 are claims of
   Remark D.4, not of Table D.1. It is a shared clause and true, so harmless, but strictly beyond
   this passage.
 * Hypotheses: the rank row is a statement about concrete instances and has no hypotheses.
   rank_geometry has none, and the general hypotheses of rem_joint_admiss are discharged by the
   concrete values. Nothing the proof needs is added as an unprinted hypothesis.
Witness: —
Verdict: faithful with representation choices — Representation choices, each harmless:
1. The paper does not print the three rank-case matrices. The Lean takes them from the case_arrays
   (make_case) of the paper's benchmark code at the pinned revision. I checked
   `git show 9d76681b:mvfbsdej/benchmarks/vector.py` in the manuscript repository:
   G = [[1, 0.5]] for (n,m) = (2,1), [[1, 0.3],[0.2, 1]] for (2,2) and [[1],[0.5]] for (1,2), with
   beta1 = beta2 = 1 and abar = cbar = Gbar = mv = 0.15. These are identical to the Lean
   matrices, written as exact rationals.
2. c_G is written (sMin G ^ 2)^{-1}. sMin uses the smaller Gram matrix, so it is the paper's
   smallest of the min(m,n) singular values. The rank conjuncts give s_min > 0, so 0^{-1} = 0
   junk cannot occur.
3. The determinant condition (beta2 + cbar) beta1 > abar^2 c_G/4 is written with 0.15 = 3/20 and
   beta = 1 substituted.
Disagreements with the author's review (shown 2026-10-19T23:44:58Z): No disagreement on the substance. The couplings in the statement are 0.15 = 3/20, as in the rank
row of Table D.1 at 9d76681b, not the 0.2 of ef0fbc02, so the statement is current. The excerpt
shown records no provenance check of the three matrices, which the paper does not print. A
complete review should record that they equal make_case in mvfbsdej/benchmarks/vector.py at
9d76681b (I checked: [[1, 0.5]], [[1, 0.3],[0.2, 1]], [[1],[0.5]], with mv = 0.15 and
beta1 = beta2 = 1). It should also record that sMin uses the smaller Gram matrix, so that
c_G = s_min^{-2} is not the 1/0 = 0 junk for the wide matrix. These are completeness remarks, not
disagreements.
