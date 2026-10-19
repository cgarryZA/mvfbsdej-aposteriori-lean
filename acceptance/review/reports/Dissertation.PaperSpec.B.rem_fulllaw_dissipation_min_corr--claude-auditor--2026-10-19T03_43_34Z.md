### B:rem:fulllaw-dissipation, B:ssec:fulllaw-setup: Dissertation.PaperSpec.B.rem_fulllaw_dissipation_min_corr
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba16a4a92cb13eda63f (pl-fp-v1:b1d0c6efd6706d08236c7f413860e0b14765f49520c29d751a5349164e8984fa)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:34Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:57Z):
Reading for spec:Dissertation.PaperSpec.B.rem_fulllaw_dissipation_min_corr
(clause: "the smallest eigenvalue at the Table 6 parameters is (38 - sqrt 17)/40, and 0.84 is a
strict lower bound")

Paper (Remark D.3, appendices.tex:1128-1153; body §8.1.2 line ~1310: "its smallest eigenvalue
exceeds the lower bound 0.84"):
M = [[beta2, -lX sqrt(c_G)/2, 0, 0],
     [-lX sqrt(c_G)/2, beta1 - lY, -lZ/2, -lU nu(E)/2],
     [0, -lZ/2, beta1, 0],
     [0, -lU nu(E)/2, 0, beta1 nu(E)]]
at beta1=beta2=nu(E)=c_G=1 and (lX,lY,lZ,lU) = (0.15, 0.10, 0.08, 0.06):
M = [[1, -3/40, 0, 0],[-3/40, 9/10, -1/25, -3/100],[0, -1/25, 1, 0],[0, -3/100, 0, 1]].
Claim: lambda_min(M) = (38 - sqrt 17)/40, and 0.84 < lambda_min(M) (the body says "exceeds").
(Own check: on span(e2, u) with u = (-3/40, 0, -1/25, -3/100), |u|^2 = 0.008125, the block
[[0.9, |u|],[|u|, 1]] has eigenvalues 0.95 +- sqrt(0.010625) = (38 +- sqrt 17)/40; the
orthogonal complement in span(e1,e3,e4) gives eigenvalue 1 twice. So the claim is true.)

A faithful statement must: (a) use exactly the matrix above (entries as exact reals; the paper's
decimals 0.15 etc. are exact), (b) define "smallest eigenvalue" correctly for a real symmetric
matrix (e.g. the minimum of the Hermitian eigenvalues, or: (38-sqrt17)/40 is an eigenvalue and
every eigenvalue is >= it, or the infimum of the Rayleigh quotient over nonzero vectors), and
(c) conclude lambda_min(M) = (38 - sqrt 17)/40 and 0.84 < (38 - sqrt 17)/40 (strict). No
hypotheses. A weaker statement (e.g. only that M - 0.84 I is positive definite, or only an
eigenvalue without minimality) would be narrower; stating x^T M x >= lambda |x|^2 for all x
together with an eigenvector attaining it is an equivalent characterisation.
Comparison (verdict recorded 2026-10-19T03:35:10Z):
Comparison for spec:Dissertation.PaperSpec.B.rem_fulllaw_dissipation_min_corr
(Lean: Dissertation/PaperSpec/B/AppD.lean:45-51)

Proposition: IsLeast (spectrum R (fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06))
  ((38 - sqrt 17)/40)  /\  (0.84 : R) < (38 - sqrt 17)/40.
Against the reading:
(a) Matrix: fulllawDissipation b1 b2 nuE cG lX lY lZ lU (AppD.lean:31) is
    [[b2, -lX sqrt cG/2, 0, 0], [-lX sqrt cG/2, b1 - lY, -lZ/2, -lU nuE/2], [0, -lZ/2, b1, 0],
    [0, -lU nuE/2, 0, b1 nuE]] -- entry for entry Remark D.3 in the order (X,Y,Z,U); the
    arguments 1 1 1 1 0.15 0.10 0.08 0.06 are beta1=beta2=nu(E)=c_G=1 and the lambdas of
    \flLamVal = (0.15,0.10,0.08,0.06) (Lean decimal literals are exact rationals). OK.
(b) "Smallest eigenvalue": spectrum R M in the R-algebra of 4x4 real matrices is the set of real
    r with r I - M not invertible, i.e. the real eigenvalues; M is symmetric, so these are all its
    eigenvalues. IsLeast S a = a in S and a is a lower bound of S, i.e. a = lambda_min(M). OK.
(c) Conclusion lambda_min = (38 - sqrt 17)/40 and the strict bound 0.84 < it (the body's
    "exceeds the lower bound 0.84"; the remark's "certified two-decimal lower bound"). OK.
    Own check: true (eigenvalues 1, 1, 0.95 +- sqrt(0.010625)).
(d) No hypotheses. Not a corrected clause (claims.json has no `corrects` for it).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:43:29Z): none
