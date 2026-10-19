### B:abstract, B:def:Epi, B:discussion, B:eq:intro-epi, B:eq:intro-equiv, B:intro:equiv, B:lem:freezing-error, B:prop:benchreg, B:prop:lawbridge, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec:deepsolver, B:ssec:matched, B:ssec:rank, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel: Dissertation.CoupledFBSDEJ.cum
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 52351550d1d19d110105408a6c44efdc (pl-fp-v1:728ef3c0bbcc1a9db5b2ac4f2d7e79a7b61c066a275a661713e1485e6b694901)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:38Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:42Z):
Reading for def:Dissertation.CoupledFBSDEJ.cum (locked before any Lean).

Paper notion: the cumulative sums in the residual paths (3.4)-(3.5): for a grid-indexed sequence
a_j, the partial sum sum_{j=0}^{i} a_j (inclusive of i), used in C_i^X, C_i^Y for i = 0..N-1;
also the paper's sum_i := sum_{i=0}^{N-1} convention and Delta A_i := A_{i+1} - A_i.
A faithful Lean cum (a : N -> V) (i : N) is a partial sum over a range of indices; two
conventions are possible:
 * cum a i = sum_{j=0}^{i} a_j  (Finset.range (i+1)) - matches the paper's indexing directly;
 * cum a i = sum_{j<i} a_j      (Finset.range i) - then the residuals must use cum a (i+1) at
   index i (or be shifted consistently).
Either is a harmless representation choice provided the uses (resX/resY/Epi) align so that
C_i^X, C_i^Y come out as printed. The values must lie in an additive group (vector space of
random variables, i.e. pointwise sums of functions Omega -> V).
Comparison (verdict recorded 2026-10-19T03:40:22Z):
Comparison for def:Dissertation.CoupledFBSDEJ.cum:
cum F i = sum_{j : Fin i} F j for F : Fin N -> V, i : Fin (N+1): the exclusive partial sum
sum_{j < i} F j (the second convention of the reading). Uses: resX and resY apply it at i.succ,
giving sum_{j=0}^{i} as in (3.4)-(3.5). Values in any additive commutative group (here R, the
pointwise value at omega). Index i ranges over nodes 0..N, so all N partial sums exist.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Exclusive convention cum F i = sum_{j < i} F j, indexed by nodes; the residuals use
cum ... (i+1), which is the paper's inclusive sum_{j=0}^{i}.
Disagreements with the author's review (shown 2026-10-19T03:40:29Z): none
