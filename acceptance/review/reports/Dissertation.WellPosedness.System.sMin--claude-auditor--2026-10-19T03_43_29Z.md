### B:abstract, B:app:wp, B:ass:G, B:ass:offdiag, B:conv:nodewise, B:cor:uniq, B:discussion, B:eq:intro-equiv, B:intro:equiv, B:lem:contstep, B:prop:benchreg, B:prop:discerr, B:prop:pert, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:finiteinf, B:rem:joint-admiss, B:rem:lawplugin, B:rem:zfeedback, B:sec8:fine-reference, B:sec8:riccati-ref, B:subsec:benchmark-protocol, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:rel: Dissertation.WellPosedness.System.sMin
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 42b2e53d2f710588e25de988c32456ea (pl-fp-v1:fcf19e010490b279eed58d7e622bfc124e060dec69d83048df6ca7c72ab17c40)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:29Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:57Z):
Reading for def:Dissertation.WellPosedness.System.sMin

Paper notion (Assumption 2.3, body.tex:272-282): for a fixed G in R^{m x n} of full rank,
s_min(G) > 0 is "its smallest singular value", and c_G := s_min(G)^{-2}, giving
|x|^2 <= c_G |Gx|^2 (m >= n), |y|^2 <= c_G |G^T y|^2 (n >= m). Remark D.2 uses c_G =
s_min(G)^{-2} for the rank-deficient vector cases and |G^+G v|^2 <= c_G |Gv|^2.
For a full-rank G "smallest singular value" must be the smallest of the min(m,n) singular values
(the min(m,n)-th largest), which is > 0 in all three rank cases. Equivalent characterisations for
full-rank G: sqrt(lambda_min(G^T G)) if m >= n; sqrt(lambda_min(G G^T)) if n >= m;
min_{|x|=1} |Gx| (m >= n) / min_{|y|=1} |G^T y| (n >= m); smallest nonzero singular value.
A faithful Lean definition must agree with this value for every full-rank G in all three rank
regimes (m<n, m=n, m>n). In particular a definition as inf_{|x|=1} |Gx| over R^n would give 0
for m<n (nontrivial kernel), so c_G = 0^{-2} = 0 in Lean (junk) -- not faithful in that regime.
For rank-deficient G the paper never uses s_min (Assumption 2.3 requires full rank), so any
value there is harmless provided every consumer assumes full rank. Degenerate dimensions
(m=0 or n=0) are outside the paper. Norms: Euclidean on R^n, R^m (operator 2-norm sense).
Comparison (verdict recorded 2026-10-19T03:34:22Z):
Comparison for def:Dissertation.WellPosedness.System.sMin
(Lean: Dissertation/WellPosedness/System/FullRank.lean:107-111)

sMin G := sqrt( if n <= m then iInf_i eig_i(G^H G) else iInf_i eig_i(G G^H) ), G : Fin m x Fin n.
Against the reading:
* m >= n (tall or square): sqrt(lambda_min(G^T G)) (G^H = G^T over R), the smallest of the n
  singular values. m < n (wide): sqrt(lambda_min(G G^T)), the smallest of the m singular values.
  This is exactly "the smallest of the min(m,n) singular values" in every rank regime; in
  particular it does NOT collapse to 0 on a full-rank wide matrix (the pitfall of an inf over the
  unit sphere of |Gx|). OK.
* Eigenvalues are Mathlib's Matrix.IsHermitian.eigenvalues (real, of a PSD matrix, so >= 0, so
  the sqrt has no junk branch). iInf over Fin k, k >= 1, is the minimum. The file proves
  sMin_pos for rank G = min(m,n) and the two coercivity bounds |x|^2 <= c_G|Gx|^2 (n <= m) and
  |y|^2 <= c_G|G^T y|^2 (m <= n) with c_G = (sMin G^2)^{-1}, i.e. exactly Assumption 2.3's
  consequences, and sMin_sq_of_ge shows the square case agrees with the G G^T formula.
* Edge cases: rank-deficient G gives 0 (which is in fact the min(m,n)-th singular value); m = 0 or
  n = 0 gives sqrt(iInf over an empty type) = sqrt 0 = 0 (Real.sInf of empty = 0) -- outside the
  paper. c_G = (sMin G^2)^{-1} becomes 0 by 0^{-1} = 0 when sMin = 0; harmless since the paper (and,
  as far as I see, each consumer) assumes G of full rank with m, n >= 1.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:43:20Z): The author's review shown for this unit is empty (a marker at acceptance/review/definitions.md:182
with no text), so there is no reading to agree or disagree with. Nothing in my review conflicts
with it; for the record, the review should state what sMin is (sqrt of the least eigenvalue of
G^T G if n <= m, of G G^T if m < n, i.e. the smallest of the min(m,n) singular values, positive for
full rank) and its junk values (0 for rank-deficient G and for m = 0 or n = 0, making
c_G = (sMin G^2)^{-1} = 0 by 0^{-1} = 0), which are outside the paper.
