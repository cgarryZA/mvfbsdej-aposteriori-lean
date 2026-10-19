### B:abstract, B:def:Dc, B:def:Epi, B:discussion, B:eq:intro-epi, B:eq:intro-equiv, B:intro:equiv, B:lem:freezing-error, B:prop:benchreg, B:prop:lawbridge, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec:deepsolver, B:ssec:matched, B:ssec:rank, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel: Dissertation.CoupledFBSDEJ.HVecCand.toTuple
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 3ac4ab72ebc63a939ae31b73f186a44f (pl-fp-v1:4e685da280d9d8ddfc831922f7cfd2e283e2d65229a3690c0b22c7b7c4aa0d5f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:38Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:42Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecCand.toTuple (locked before any Lean).

Paper notion: a candidate Theta^ = (X^, Y^, Z^, U^, M^) is a tuple; the paper does not distinguish
"candidate" and "tuple" types (the exact solution Theta^pi lives in the same space S_pi, and
Dpi = ||Theta^ - Theta^pi||^2). A Lean map toTuple from the candidate structure to a tuple type
is a representation/bookkeeping map. It is faithful iff it is component-preserving: X to X, Y to Y,
Z to Z, U to U, M to M, with no reindexing, rescaling or sign change, and no loss of a channel
(in particular M must be kept if the tuple type has an M channel; if the tuple type has no M
channel, then whatever uses the tuple must not need M). It should be the inverse of
HVecTuple.cand (if both exist) at least componentwise.
Comparison (verdict recorded 2026-10-19T03:40:21Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecCand.toTuple:
toTuple builds an HVecTuple whose forward halves carry X a (with its proofs) and backward halves
carry Y c, Z c, M c (with M_0, martingale and orthogonality proofs), and whose coefficient-value
fields b, s, f, g are set to 0.
Against the reading: component-preserving, no reindexing/sign change, M kept; it is inverted by
HVecTuple.cand (cand_toTuple : Theta.toTuple.cand = Theta, rfl). The zero coefficient fields are
placeholders: the evaluations used by resX/resY/Epi (evalB, evalS, evalF, evalG) read only the
tuple's states and integrands (nodeState, xAt), never the b/s/f/g fields; a candidate is never
required to follow C through toTuple (the follower is a separate construction).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) The tuple type carries coefficient-value fields the paper's candidate lacks; toTuple fills
them with 0. They are never read by the estimator's evaluations (evalB/evalS/evalF/evalG depend on
the states and integrands only), so the placeholder values do not affect any paper quantity.
Disagreements with the author's review (shown 2026-10-19T03:40:29Z): none
