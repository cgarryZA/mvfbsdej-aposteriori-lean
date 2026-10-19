### B:ass:offdiag, B:conv:nodewise, B:rem:direct-benchmark-mono, B:rem:joint-admiss, B:subsec:benchmark-protocol, B:tab:certcard: Dissertation.Aposteriori.Spec.benchLambdaMin
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 5b98393aa2daa99b92c34e96734b8f7d (pl-fp-v1:89c155137756c106226a5caee04573162cbcc6826139e6f201bc9deb0def41cb)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:15Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:56Z):
Reading for def:Dissertation.Aposteriori.Spec.benchLambdaMin

Paper notion: lambda_min, "the smallest eigenvalue of the 2x2 dissipation matrix of Remark D.2"
(Remark D.4, B:rem:joint-admiss, appendices.tex:1158-1172), used for hat-beta1 = min{beta1,
lambda_min}, hat-beta2 = min{beta2, lambda_min}; and the "computed floors" 0.95, 1.95, 0.25 of
Remark D.2 at c_G = nu(E) = 1 for beta1=beta2 = 1, 2, 0.3 and abar=cbar=0.2.

The dissipation matrix (Remark D.2): M = [[beta2 + cbar, -abar sqrt(c_G)/2],
[-abar sqrt(c_G)/2, beta1]], real symmetric.

A faithful Lean definition must be the smallest eigenvalue of that symmetric matrix as a function
of the benchmark data (beta1, beta2, abar, cbar, c_G) (or of G via c_G = s_min(G)^{-2}):
  lambda_min = ((beta2+cbar)+beta1)/2 - sqrt( ((beta2+cbar-beta1)/2)^2 + abar^2 c_G/4 ).
Any equivalent form is fine (e.g. via a generic 2x2 lambda_min applied to the entries
p = beta2+cbar, q = -abar sqrt(c_G)/2, r = beta1). Checks: at beta=1, abar=cbar=0.2, c_G=1:
1.1 - sqrt(0.02) ~ 0.9586 (floor 0.95); beta=2: ~1.9586 (1.95); beta=0.3: ~0.2586 (0.25).
Edge cases: the sign of the off-diagonal does not matter; sqrt argument is >= 0 always so
Real.sqrt has no junk; c_G must be the paper's c_G (with sqrt(c_G) for c_G >= 0). It must not
use |q| instead of q^2 incorrectly, must include the factor 1/2 in the off-diagonal (so
abar^2 c_G/4 under the root), and the X-diagonal must be beta2 + cbar (not beta2 alone).
Comparison (verdict recorded 2026-10-19T03:33:58Z):
Comparison for def:Dissertation.Aposteriori.Spec.benchLambdaMin
(Lean: Dissertation/Aposteriori/Spec/RemD4Printed.lean:142-144)

benchLambdaMin G abar cbar beta1 beta2 :=
  lambdaMin2 (beta2 + cbar) (-(abar * sqrt((sMin G ^ 2)^{-1}) / 2)) beta1,
lambdaMin2 p q r := ((p + r) - sqrt((p - r)^2 + 4 q^2)) / 2.
Against the reading:
* Entries: p = beta2 + cbar (X-diagonal including cbar), q = -abar sqrt(c_G)/2 (factor 1/2, sign
  irrelevant), r = beta1, c_G = (sMin G^2)^{-1} = s_min(G)^{-2} as in Assumption 2.3. Matches the
  2x2 dissipation matrix of Remark D.2. OK.
* Formula: ((p+r) - sqrt((p-r)^2 + 4q^2))/2 = (p+r)/2 - sqrt(((p-r)/2)^2 + q^2), the smaller
  eigenvalue of [[p,q],[q,r]]; 4q^2 = abar^2 c_G, as in my reading. OK.
* Numerical check at G = 1 (c_G = 1), abar=cbar=0.2: beta=1 -> 1.1 - sqrt(0.02) = 0.9586,
  beta=2 -> 1.9586, beta=0.3 -> 0.2586, matching the paper's floors 0.95, 1.95, 0.25. OK.
* sMin is the paper's s_min (checked for unit sMin). sqrt of c_G >= 0 is fine.
* Junk: for rank-deficient G, sMin = 0 and Lean's 0^{-1} = 0 gives c_G = 0, so the value is
  min(beta2+cbar, beta1) -- outside the paper (Assumption 2.3 requires full rank); harmless as
  long as consumers assume full rank (the companion lemma benchLambdaMin_pos is stated under the
  determinant condition).
The module also proves the Rayleigh bound quad2_ge_benchLambdaMin, which confirms the intended
meaning.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:43:10Z): none
