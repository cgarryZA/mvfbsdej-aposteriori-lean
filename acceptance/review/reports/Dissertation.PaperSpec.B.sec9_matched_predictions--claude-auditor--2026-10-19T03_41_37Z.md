### B:ssec:matched: Dissertation.PaperSpec.B.sec9_matched_predictions
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba12ce3b633c61987d5 (pl-fp-v1:3e6a5710b7de117c05de01af1978427162ad67692f563b4c7ea3b80be73b6b24)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:37Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:41Z):
Reading for spec:Dissertation.PaperSpec.B.sec9_matched_predictions (locked before any Lean).

Passage (body.tex §9.1.7, l.2002-2012, and Fig. 9.x caption l.2034-2036): "To test its dependence
on the feedback coefficient, we additionally run beta1 = 0.3 and 2 ... The predicted
effectivities are 1/1.09 ~ 0.9174 and 1/5 = 0.2." The caption: "the curve is the population
prediction (1+beta1^2)^{-1}". The prediction formula comes from Remark 7.1 (exact effectivity,
body.tex l.1224-1238): Dpi/Epi = (1+beta1^2)^{-1}.

The clause is purely arithmetic: evaluating the prediction formula at the two run values.
A faithful formal statement (over R) must contain:
 (1) (1 + (0.3)^2)^{-1} = 1/1.09  (equivalently 1 + 0.3^2 = 1.09);
 (2) 1/1.09 equals 0.9174 to four decimals: |1/1.09 - 0.9174| <= 5e-5 (or 0.91735 <= 1/1.09 <
     0.91745, or round(10^4/1.09) = 9174); the true value is 0.917431..., so this holds;
 (3) (1 + 2^2)^{-1} = 1/5 and 1/5 = 0.2.
No hypotheses, no setting. It should not claim the measured ranges (empirical) nor the
population identity Dpi/Epi = (1+beta1^2)^{-1} (that is Remark 7.1's claim, a different clause);
including it as an extra conjunct would be broader than this clause (and would need the
benchmark setting). A weaker accuracy than four decimals (e.g. |.| < 1e-3) would be narrower than
the printed "0.9174"; a statement only of (1) and (3) without the decimal would lose a part.
Is it a claim of the paper at this revision? Yes, l.2007: "The predicted effectivities are
$1/1.09\simeq0.9174$ and $1/5=0.2$."
Comparison (verdict recorded 2026-10-19T03:40:20Z):
Comparison for spec:Dissertation.PaperSpec.B.sec9_matched_predictions.
Lean (Sec9Matched.lean:83-87):
  1/(1 + 0.3^2) = 1/1.09  /\  |1/1.09 - 0.9174| < 0.00005  /\  1/(1 + 2^2) = 1/5  /\  1/5 = 0.2
over R.
Against the reading, item by item:
 (1) (1+0.3^2)^{-1} = 1/1.09: first conjunct (1/x is x^{-1} in a field).
 (2) 0.9174 to four decimals: |1/1.09 - 0.9174| < 5e-5 is the rounding statement (true value
     0.9174311..., diff 3.1e-5). The strict bound excludes only the half-way point, which is not
     at issue here.
 (3) (1+2^2)^{-1} = 1/5 and 1/5 = 0.2: third and fourth conjuncts.
 * No hypotheses, no setting, no quantifiers: the clause is pure arithmetic; no witness needed.
 * It does not add the population identity Dpi/Epi = (1+beta1^2)^{-1} (Remark 8.1's claim) nor the
   measured ranges (empirical), as required.
 * The paper claims it at this revision: body.tex l.2007 "The predicted effectivities are
   $1/1.09\simeq0.9174$ and $1/5=0.2$", with the caption's "population prediction
   (1+beta1^2)^{-1}".
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:40:28Z): none (minor: in the vendored revision the quoted passage is at body.tex l.2004-2008, not
2001-2005; the quoted content is correct).
