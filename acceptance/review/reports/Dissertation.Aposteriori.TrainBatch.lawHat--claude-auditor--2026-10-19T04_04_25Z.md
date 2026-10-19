### B:eq:training-backward-bound, B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.lawHat
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 8ad3a214d92e8e975da0b0afbbd1e28f (pl-fp-v1:72ff282fbdd25f2b245199b1cb74d22bdd3270eda793a19eab7c7ac9f0b83c5d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:04:25Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:36:05Z):
# Reading: def TrainBatch.lawHat — muhat_i, the training-batch empirical law at node i

Paper (body.tex 1584-1586): "muhat_i is the training-batch empirical law of the interior tuple
at node i < N": muhat_i = (1/B) sum_{k=1}^B delta_{(Xhat_i^(k), Yhat_i^(k), Zhat_i^(k), Uhat_i^(k))},
a probability measure on H (finitely supported, so in P_2(H)). The McKean–Vlasov terms are
"evaluated using the empirical particle mean of the training batch" (for the state-law linear
benchmark only E X enters, i.e. the mean of the X-marginal of muhat_i).

A faithful Lean definition: the uniform average of Dirac masses at the batch's interior tuples
at node i (a probability measure, requiring a nonempty batch), or an equivalent object fed to
the coefficients' law argument (e.g. the measure itself as a P_2 element). Edge cases: an empty
batch gives the zero measure / undefined average and must be excluded (B >= 1) or never used;
1/B with B = 0 junk (0) would make a zero measure, not a probability measure. Using only the
batch mean instead of the full empirical measure is acceptable only if the coefficients
depend on the law solely through the mean (state-law linear benchmark) — then it is a
specialisation (representation choice for the benchmark), otherwise a narrowing.
Comparison (verdict recorded 2026-10-19T03:48:19Z):
# Comparison: def TrainBatch.lawHat vs reading r14

Lean: lawHat i omega = P2.empirical (fun b => nodeState b i omega), where P2.empirical x has law
empiricalMeasure x = (B : [0,inf])^{-1} . sum_b dirac (x b), with proofs that it is a probability
measure (needs [NeZero B], which lawHat requires) and has finite second moment. So
muhat_i = (1/B) sum_b delta_{(Xhat_i^(b), Yhat_i^(b), Zhat_i^(b), Uhat_i^(b))} on H, at the same
sample point omega: the full empirical tuple law (not only the mean), as an element of the law
space P2(TupleH) that the coefficients take. Empty batch excluded by [NeZero B]. The measurable
structure on H is the product of the Borel sigma-algebras (lpMeasurableSpace = borel on L^2);
Dirac masses are well defined for any sigma-algebra. (P2(TupleH) is metrised with the max of
channel norms, which matters only for W_2-based assumptions, not for this definition.)
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:04:21Z): none
