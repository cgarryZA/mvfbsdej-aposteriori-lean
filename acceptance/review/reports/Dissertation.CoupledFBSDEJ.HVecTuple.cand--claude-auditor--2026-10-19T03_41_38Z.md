### B:abstract, B:app:wp, B:cor:uniq, B:discussion, B:eq:intro-equiv, B:intro:equiv, B:lem:contstep, B:prop:pert, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:ssec:matched, B:ssec:rank, B:thm:discrete, B:thm:eff, B:thm:rel: Dissertation.CoupledFBSDEJ.HVecTuple.cand
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 5fdddab9c4f6bb1e3b30937dc0370ab2 (pl-fp-v1:926e4e1cb4ecfb504ef7111b42a6ae251a91132f5069227f5dc7ea732d0a1731)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:38Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:42Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecTuple.cand (locked before any Lean).

Paper notion: as for HVecCand.toTuple: a tuple (X, Y, Z, U, M) on the grid, e.g. the exact
discrete Euler solution Theta^pi or any element of S_pi, viewed as a candidate (the paper uses
the same space for both; Dpi compares candidate and exact tuple componentwise). The map cand must
be component-preserving (X to X, Y to Y, Z to Z, U to U, M to M), with no reindexing or rescaling, and
must not invent a channel (e.g. if the tuple type has no M, setting M := 0 is faithful only when
the tuple is meant to have zero orthogonal martingale - for the exact discrete solution
M^pi is in general NONZERO (sine-terminal benchmark, l.1307-1312), so dropping/zeroing M for the
exact solution would be unfaithful).
Comparison (verdict recorded 2026-10-19T03:40:21Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecTuple.cand:
cand Theta has X a := (fwd a).X, Y c := (bwd c).Y, Z c := (bwd c).Z, M c := (bwd c).M and the
corresponding proofs. Component-preserving, no reindexing; it keeps M (the exact solution's
orthogonal martingale is NOT zeroed - the concern of my reading); it only forgets the coefficient
value fields, which are not part of the paper's candidate. Used as Theta^pi.cand in Dpi.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:40:29Z): none
