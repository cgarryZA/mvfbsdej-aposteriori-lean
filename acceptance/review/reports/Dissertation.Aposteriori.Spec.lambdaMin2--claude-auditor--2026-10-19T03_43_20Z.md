### B:ass:offdiag, B:conv:nodewise, B:rem:direct-benchmark-mono, B:rem:joint-admiss, B:subsec:benchmark-protocol, B:tab:certcard: Dissertation.Aposteriori.Spec.lambdaMin2
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash b36ac5132ab71a9c5696e031cd885c28 (pl-fp-v1:a7118b298d1c0ba61be66646b1903e621f610ec957c222eabd889e80696bc9e0)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:20Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:57Z):
Reading for def:Dissertation.Aposteriori.Spec.lambdaMin2

Paper notion: "the smallest eigenvalue" lambda_min of a real symmetric 2x2 matrix -- here the 2x2
dissipation matrix of Remark D.2 (appendices.tex:1110-1117), used in Remark D.4.
For a real symmetric matrix [[p, q],[q, r]] the eigenvalues are
(p+r)/2 +- sqrt(((p-r)/2)^2 + q^2), so the smallest is
  lambda_min(p,q,r) = (p+r)/2 - sqrt(((p-r)/2)^2 + q^2)
(equivalently (p+r - sqrt((p-r)^2 + 4 q^2))/2).
A faithful Lean definition is this closed form (or the min over Matrix.IsHermitian.eigenvalues of
the symmetric 2x2 matrix, or inf of the Rayleigh quotient). Edge cases: none for real inputs
(the sqrt argument is a sum of squares). If the Lean function takes a general (possibly
non-symmetric) 2x2 matrix, it must use the symmetric entry consistently (e.g. reading only one
off-diagonal entry is fine when it is applied only to symmetric matrices). It must be the
smaller root (minus sign), not the larger.
Comparison (verdict recorded 2026-10-19T03:34:09Z):
Comparison for def:Dissertation.Aposteriori.Spec.lambdaMin2
(Lean: Dissertation/Aposteriori/Spec/RemD4Printed.lean:64-67)

lambdaMin2 p q r := ((p + r) - Real.sqrt ((p - r)^2 + 4 q^2)) / 2.
Reading: smallest eigenvalue of the real symmetric [[p,q],[q,r]] = (p+r)/2 - sqrt(((p-r)/2)^2+q^2)
= ((p+r) - sqrt((p-r)^2 + 4q^2))/2. Identical (minus sign, the smaller root). The sqrt argument is
a sum of squares, so Real.sqrt has no junk branch. Takes the three independent entries of a
symmetric matrix, so no asymmetric-input issue. The file also proves lambdaMin2_shift
((p-lambda)(r-lambda) = q^2, i.e. lambda is a root of the characteristic polynomial, and
p-lambda, r-lambda >= 0, i.e. it is the smaller root) and the Rayleigh bound quad_ge_lambdaMin2,
confirming the meaning.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:43:15Z): none
