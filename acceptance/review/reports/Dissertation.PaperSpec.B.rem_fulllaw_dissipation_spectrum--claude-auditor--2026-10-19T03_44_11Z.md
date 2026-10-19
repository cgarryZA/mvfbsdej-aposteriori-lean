### B:rem:fulllaw-dissipation: Dissertation.PaperSpec.B.rem_fulllaw_dissipation_spectrum
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba16a906c73e52561c7 (pl-fp-v1:1e37b89ff009a6e6192ce134fed9a5323a00b6c58622601594c3df84481bb730)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:11Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:57Z):
Reading for spec:Dissertation.PaperSpec.B.rem_fulllaw_dissipation_spectrum
(clause: "the spectrum at the Table 6 parameters is {1, 1, (38 - sqrt 17)/40, (38 + sqrt 17)/40}
with multiplicity (characteristic polynomial); the smallest is 0.8469223594 to ten decimals,
with two-decimal lower bound 0.84")

Paper (Remark D.3): at beta1=beta2=nu(E)=c_G=1 and (lX,lY,lZ,lU)=(0.15,0.10,0.08,0.06), "the
spectrum is {1,1,(38-sqrt17)/40,(38+sqrt17)/40}. Thus lambda_min(M) = (38-sqrt17)/40 ~
0.8469223594, with certified two-decimal lower bound 0.84".
Faithful statement (no hypotheses), M the 4x4 matrix of Remark D.3 at those parameters
(= [[1,-3/40,0,0],[-3/40,9/10,-1/25,-3/100],[0,-1/25,1,0],[0,-3/100,0,1]]):
1. Spectrum with multiplicity: charpoly(M) = (X-1)^2 (X-(38-sqrt17)/40) (X-(38+sqrt17)/40)
   (equivalently the multiset of Hermitian eigenvalues is {1,1,(38-sqrt17)/40,(38+sqrt17)/40}).
2. The smallest is (38-sqrt17)/40 (follows from 1 since (38-sqrt17)/40 < 1 < (38+sqrt17)/40),
   and it is 0.8469223594 to ten decimals: |(38-sqrt17)/40 - 0.8469223594| <= 5e-11 (true value
   0.84692235935956..., so it rounds to ...3594; a statement with a strict < 5e-11 is also true).
3. Two-decimal lower bound 0.84: 0.84 <= lambda_min (strict also true); "two-decimal lower
   bound" could also be read as floor to two decimals (0.84 <= lambda_min < 0.85).
A statement that only gives the set of eigenvalues without multiplicity, or the approximation to
fewer decimals, would be narrower.
Comparison (verdict recorded 2026-10-19T03:37:17Z):
Comparison for spec:Dissertation.PaperSpec.B.rem_fulllaw_dissipation_spectrum
(Lean: Dissertation/PaperSpec/B/AppD.lean:53-63)

Proposition (no hypotheses), M = fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06 (unit 10: the
Remark D.3 matrix at the Table parameters):
 (i)  M.charpoly = (X - 1)^2 (X - (38 - sqrt17)/40) (X - (38 + sqrt17)/40);
 (ii) |(38 - sqrt17)/40 - 0.8469223594| < 5e-11;
 (iii) 0.84 <= (38 - sqrt17)/40 < 0.85.
Against the reading:
1. Spectrum with multiplicity: the characteristic-polynomial factorisation is exactly
   "{1,1,(38-sqrt17)/40,(38+sqrt17)/40} with multiplicity" (for the symmetric M the
   eigenvalues with multiplicity are the roots of charpoly). Own check: on span(e2,u) the block
   [[9/10, |u|],[|u|, 1]], |u|^2 = 0.008125, has charpoly X^2 - 1.9X + 0.891875 =
   (X-lambda-)(X-lambda+) since (38^2-17)/1600 = 0.891875; eigenvalue 1 twice on the complement.
   True. OK.
2. "The smallest is 0.8469223594 to ten decimals": the Lean states the ten-decimal
   approximation of lambda- = (38-sqrt17)/40; that lambda- is the smallest follows from (i) and
   lambda- < 1 < lambda+ (elementary), and is stated outright in the sibling clause
   rem_fulllaw_dissipation_min_corr (IsLeast of the spectrum). Rounding to ten decimals is
   rendered as |lambda- - 0.8469223594| < 5e-11 (half a unit of the 10th decimal, strict);
   true value 0.84692235935956, difference -4.04e-11. OK.
3. "Two-decimal lower bound 0.84": rendered as 0.84 <= lambda- < 0.85, i.e. 0.84 is lambda-
   truncated to two decimals, which contains the lower-bound reading and adds the (true)
   upper half. OK.
Representation choices: spectrum-with-multiplicity via charpoly; "smallest" left implicit in
(i) (made explicit in the sibling clause); ten-decimal rounding as a strict 5e-11 window;
two-decimal lower bound as the floor window [0.84, 0.85). All harmless and all true.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) "Spectrum with multiplicity" is expressed as the factorisation of M.charpoly, which for the
symmetric M is exactly the eigenvalue multiset. (2) "The smallest is 0.8469223594 to ten
decimals" is stated as |(38-sqrt17)/40 - 0.8469223594| < 5e-11; minimality of (38-sqrt17)/40
follows from the factorisation (it is < 1 < (38+sqrt17)/40) and is stated explicitly in the
sibling clause rem_fulllaw_dissipation_min_corr. (3) "Two-decimal lower bound 0.84" is the floor
window 0.84 <= lambda- < 0.85, which implies the lower bound. All true; none narrows the claim.
Disagreements with the author's review (shown 2026-10-19T03:44:04Z): No disagreement on meaning. One omission: the clause says "the smallest is 0.8469223594 to ten
decimals", and the proposition only approximates (38 - sqrt17)/40; that this root is the smallest
is left implicit (it follows from the factorisation, as (38 - sqrt17)/40 < 1 < (38 + sqrt17)/40,
and is stated in rem_fulllaw_dissipation_min_corr). The review should say so; I record the verdict
as "faithful with representation choices" for that reason and for the rounding/floor windows.
