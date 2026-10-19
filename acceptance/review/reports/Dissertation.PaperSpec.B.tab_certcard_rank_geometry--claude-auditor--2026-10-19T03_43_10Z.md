### B:rem:direct-benchmark-mono, B:subsec:benchmark-protocol, B:tab:certcard: Dissertation.PaperSpec.B.tab_certcard_rank_geometry
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1a42de2a325bf5a66 (pl-fp-v1:08a69b4470fdbf888e55898a3358d724f04a3064750dc6df33aafbd9cfade078)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:10Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:56Z):
Reading for spec:Dissertation.PaperSpec.B.tab_certcard_rank_geometry
(clause: "All three actual rank-case matrices have full possible rank and satisfy their own
determinant condition")

Paper sources: Table 10 (B:tab:certcard, appendices.tex:1035-1052), Remark D.2
(B:rem:direct-benchmark-mono, appendices.tex:1103-1126), §8.1.1 (body.tex:1170-1197), §9.1.2
rank cases (body.tex:1782-1800), Assumption 2.3 (body.tex:272-282).

What the paper says.
* Rank row of Table 10: "rank m<n, m=n, m>n" with beta1=beta2=1, alpha=1 (column "alpha" shows
  rv{apocert.G}=1), abar=cbar=Gbar=0.2, nu(E)=1, sigma0=h0=0.5, T=1; "Assumption 2.5: yes".
* §9.1.2: the three rank regimes use (n,m) = (2,1), (2,2), (1,2), G in R^{m x n}; so G is
  1x2 (m<n), 2x2 (m=n), 2x1 (m>n). The paper does NOT print the entries of these G matrices.
* Assumption 2.3: G of full rank, s_min(G)>0 its smallest singular value (the smallest of the
  min(m,n) singular values), c_G := s_min(G)^{-2}.
* Remark D.2: the 2x2 dissipation matrix [[beta2+cbar, -abar sqrt(c_G)/2],[-abar sqrt(c_G)/2,
  beta1]]; positive definiteness <=> determinant condition (beta2+cbar) beta1 > abar^2 c_G/4
  (diagonal entries positive); "each benchmark setting is checked against it with its own c_G";
  "the vector rank-deficient cases (c_G = s_min(G)^{-2}) follow from the same determinant
  condition".

What a faithful statement of THIS clause must contain.
1. Three specific matrices G_1 in R^{1x2}, G_2 in R^{2x2}, G_3 in R^{2x1} (dimensions per
   (n,m)=(2,1),(2,2),(1,2); G in R^{m x n}). Since the paper does not print them, the statement
   must fix concrete matrices and those must be the ones the reported numerics actually use
   (the "actual" matrices; to be checked against the code/data of the benchmark, not invented).
2. "full possible rank": rank G_k = min(m,n) for each k (1,2,1).
3. The determinant condition for each, at the rank-row parameters beta1=beta2=1,
   abar=cbar=0.2: (beta2+cbar) beta1 > abar^2 c_{G_k}/4, i.e. 1.2 > 0.01 c_{G_k}, i.e.
   c_{G_k} < 120, with c_{G_k} = s_min(G_k)^{-2} computed with the paper's s_min (smallest of
   the min(m,n) singular values; a convention giving s_min=0 for a 1x2 or 2x1 matrix would make
   c_G junk, e.g. 0^{-1}=0 in Lean, and trivially satisfy the condition -- must be excluded).
   Equivalently positive definiteness of the 2x2 dissipation matrix with c_G = c_{G_k}.
4. No hypotheses (closed numeric statement). It does not need to state Assumption 2.5 itself
   (that is the broader certcard claim); the clause is about rank + determinant condition only.
Pitfalls: the constants must be the rank row's (beta=1, coupling 0.2), not other rows; the
determinant condition must use c_G of each matrix, not c_G=1; s_min must not be a convention
that degenerates on non-square matrices.
Comparison (verdict recorded 2026-10-19T03:33:31Z):
Comparison for spec:Dissertation.PaperSpec.B.tab_certcard_rank_geometry
(Lean: Dissertation/PaperSpec/B/AppDCertificates.lean:46-55)

Item by item against the locked reading:
1. Three concrete matrices of the right shapes (G in R^{m x n}, (n,m) = (2,1),(2,2),(1,2)):
   Gwide : Fin 1 x Fin 2 = [1, 1/2]; Gsquare : Fin 2 x Fin 2 = [[1, 3/10],[1/5, 1]];
   Gtall : Fin 2 x Fin 1 = [1; 1/2]. The paper does not print these. I checked them against the
   numerical code of the paper repository (at ef0fbc02: mvfbsdej/benchmarks/vector.py, make_case): m<n G = [[1.0, 0.5]], m=n G = [[1.0, 0.3],
   [0.2, 1.0]], m>n G = [[1.0],[0.5]]. They are exactly the "actual" matrices. OK.
2. Full possible rank: Gwide.rank = 1, Gsquare.rank = 2, Gtall.rank = 1 (= min(m,n)), with
   Mathlib's Matrix.rank over R. OK.
3. Determinant condition at the rank-row parameters of Table 10 (beta1 = beta2 = 1,
   abar = cbar = 0.2): (1/5)^2 * (sMin G ^ 2)^{-1} / 4 < (1 + 1/5) * 1, i.e.
   abar^2 c_G / 4 < (beta2 + cbar) beta1 with c_G = s_min(G)^{-2}, for each of the three G. OK.
   sMin (WellPosedness/System/FullRank.lean:109) is sqrt of the least eigenvalue of G^T G if
   n <= m and of G G^T if m < n -- the smallest of the min(m,n) singular values, not a convention
   degenerating to 0 on non-square matrices (for Gwide it uses the 1x1 G G^T = 1.25, for Gtall
   the 1x1 G^T G = 1.25). Own computation: c_G = 0.8, ~1.772, 0.8, so the condition
   (0.01 c_G < 1.2) holds with large margin; the statement is true and non-trivial in form.
4. Closed numeric statement, no hypotheses; does not restate Assumption 2.5 (that is the broader
   certcard/joint-admissibility claim), consistent with the clause name. OK.

Observation (paper vs code, not Lean vs paper): Table 10's rank row prints abar=cbar=Gbar =
rv{apocert.coupling} = 0.2, but the vector rank-case code builds B0 = mv G^+G, F0 = mv G,
Gbar = mv G with mv = BASE["mv"] = 0.15. The Lean follows the printed table (0.2), which is the
right target for a statement of the paper; the determinant condition also holds at 0.15
(1.15 > 0.0225 c_G/4). The discrepancy is a manuscript/code inconsistency worth flagging to the
authors, not a fidelity defect of the proposition.

Representation choices: the concrete matrices (unprinted in the paper) are taken from the code;
the condition is written in the expanded form abar^2 c_G/4 < (beta2+cbar) beta1 with the numbers
substituted, which is literally the paper's determinant condition.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) The three G matrices are not printed in the paper; the proposition fixes Gwide=[1,1/2],
Gsquare=[[1,3/10],[1/5,1]], Gtall=[1;1/2], which are exactly the matrices of the paper's
numerical code (mvfbsdej/benchmarks/vector.py, make_case) -- the instances the paper intends.
(2) The determinant condition (beta2+cbar)beta1 > abar^2 c_G/4 is written with the Table 10 rank-row
values substituted (beta=1, abar=cbar=0.2) and c_G = (sMin G^2)^{-1}, sMin being the correct
smallest-of-min(m,n) singular value; harmless (literal). Side note: the code runs the rank cases
with coupling 0.15 while Table 10 prints 0.2; the Lean follows the printed 0.2, and the condition
holds at both values.
Disagreements with the author's review (shown 2026-10-19T03:43:00Z): Agreement on substance (the matrices are those of mvfbsdej/benchmarks/vector.py make_case; ranks
1, 2, 1; determinant condition with c_G = s_min(G)^{-2}). Points the author's review omits:
1. Paper/code inconsistency not recorded: Table 10's rank row prints abar = cbar = Gbar = 0.2, but
   the rank-case experiments build B0 = mv G^+G, F0 = mv G, Gbar = mv G with mv = BASE["mv"] = 0.15
   (vector.py:6, 34-36). The proposition (rightly) follows the printed 0.2; the determinant
   condition also holds at 0.15, so the clause is unaffected, but the review calls the matrices
   "the matrices of the experiments" without noting that the experiments' couplings differ from
   the printed row. Worth a note to the authors of the manuscript.
2. Minor: c_G is defined in Assumption 2.3 of this paper (the review cites "Assumption 2.4", the
   companion paper's numbering).
3. Label: since the matrices are an unprinted choice taken from code, I record "faithful with
   representation choices" rather than plain "faithful"; no disagreement about meaning.
