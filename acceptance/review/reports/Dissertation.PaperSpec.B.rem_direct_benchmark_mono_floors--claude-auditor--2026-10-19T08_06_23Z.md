### B:rem:direct-benchmark-mono: Dissertation.PaperSpec.B.rem_direct_benchmark_mono_floors
Pins: manuscript B None; project 6efd2a07b85a65093cd1b04064154b61a877b18a; hash ed839d34f480cba1af32e58905b14e0a (pl-fp-v1:cbf381ae6a27eb99933df148b2fb2cb77afbb77ae94259ca60d20710dc17dfe6)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T08:06:23Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T07:45:37Z):
# Reading: spec:Dissertation.PaperSpec.B.rem_direct_benchmark_mono_floors

Printed: "For the scalar settings beta1 = beta2 = 1, 2, 0.3 (at c_G = nu(E) = 1) the computed
floors are 0.95, 1.95, 0.25." Couplings abar = cbar = Gbar = 0.2 (Table D.1), c_G = 1.
"Floor" = a lower bound of the smallest eigenvalue of the 2x2 dissipation matrix (Table D.1
caption: "eigenvalue floors of the 2x2 dissipation matrix"; Remark D.3 uses "certified
two-decimal lower bound" for 0.84 of 0.8469...).
Matrices: M(b) = [[b + 0.2, -0.1], [-0.1, b]].
 eigenvalues b + 0.1 +- sqrt(0.01 + 0.01) = b + 0.1 +- 0.14142...
 lambda_min: b=1: 0.95858; b=2: 1.95858; b=0.3: 0.25858.
A faithful statement: 0.95 <= lambda_min(M(1)), 1.95 <= lambda_min(M(2)),
0.25 <= lambda_min(M(0.3)), with lambda_min the smallest eigenvalue of exactly that matrix
(abar = cbar = 0.2, c_G = 1). Representation of lambda_min: e.g. as the minimum of the
quadratic form on the unit circle, or the closed form (tr - sqrt(tr^2 - 4 det))/2, or
"M - floor*I is positive semidefinite" -- all equivalent for a symmetric 2x2. If the Lean
also states that the floor is the two-decimal truncation (lambda_min < floor + 0.01) that is
extra but true. Must not be stated with a different matrix (e.g. missing cbar on the diagonal
or a different off-diagonal) -- that would be mismatched. The floors being positive also gives
the determinant condition in each case (part of "all reported settings satisfy it").
Comparison (verdict recorded 2026-10-19T07:57:00Z):
# Comparison: rem_direct_benchmark_mono_floors

Lean (AppDFloors.lean:29-37): lam beta := benchLambdaMin 1 (1/5) (1/5) beta beta
= lambdaMin2 (beta + 1/5) (-(1/5) sqrt((sMin 1 ^ 2)^{-1}) / 2) beta, with sMin 1 = 1
(sMin_one), i.e. the smallest eigenvalue ((p+r) - sqrt((p-r)^2 + 4q^2))/2 of
[[beta + 0.2, -0.1], [-0.1, beta]] - exactly the printed dissipation matrix at G = 1 (c_G = 1),
abar = cbar = 0.2, beta1 = beta2 = beta. (nu(E) = 1 does not enter the 2x2 matrix.)
Claim: 0.95 <= lam 1 < 0.96, 1.95 <= lam 2 < 1.96, 0.25 <= lam 0.3 < 0.26.
Numerically lam = beta + 0.1 - sqrt(0.02) = 0.958579, 1.958579, 0.258579: true.
My reading: the floors are lower bounds of lambda_min; the Lean also states the upper bound
lambda < floor + 0.01, i.e. that the printed number is the two-decimal truncation of lambda_min.
That is what "computed floor" means (cf. Remark D.3: lambda_min = 0.8469... with "certified
two-decimal lower bound 0.84", the truncation), and it implies the lower-bound reading; it adds
nothing false. Same matrix, same parameters, same numbers as printed.
No hypotheses, so no witness is needed.
Claimed at this revision: yes (Remark D.2, with \monoBaseVal = 0.95, \monoStrongVal = 1.95,
\monoWeakVal = 0.25 from figs/aposteriori_mono.tex).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T08:06:13Z): No disagreement on substance. A minor difference of label: I record faithful, the author records
faithful with representation choices because "computed floor" is read as the two-decimal
truncation. I take the truncation to be what the printed term means (Remark D.3 uses the same
term for 0.84 against 0.8469...), so it is not a representation choice, and the extra upper bound
only states that meaning.
