### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Dpi, B:def:Epi, B:discussion, B:eq:Dpi, B:eq:intro-epi, B:eq:intro-equiv, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:lawbridge, B:prop:pert, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec:deepsolver, B:ssec:matched, B:ssec:rank, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel: Dissertation.CoupledFBSDEJ.HVecCand.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 7679e70a0088408d0000000000000000 (pl-fp-v1:f90d0c783dc40ada157314b9ba8b1f32a06166be1c9acab06f2ea6be77c2d405)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:38Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:41Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecCand.mk (locked before any Lean).

The constructor of a candidate tuple Theta^ = (X^, Y^, Z^, U^, M^) from its five random
sequences (and any invariant proofs the structure carries). Faithful iff its fields are exactly
the five channels of the paper's candidate with the right value spaces
(R^n, R^m, R^{m x d} (Frobenius), L^2(nu;R^m), R^m, or Hilbert-space generalisations instantiable
by them), and any invariant fields are exactly (subsets of) the S_pi conditions (adapted,
square-integrable, M_0 = 0, admissible M). If the structure is pure data, the conditions must be
hypotheses of the propositions. Stronger invariants (e.g. bounded, or satisfying the scheme)
would be narrower.
Comparison (verdict recorded 2026-10-19T03:40:21Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecCand.mk: constructor with the four channel
families X, Y, Z (combined integrand), M and the fields MemLp 2 / F_i-adaptedness for each,
M_0 = 0 a.e., E[Delta M | F_i] = 0, and orthogonality of Delta M^c to every I_i U,
U in L^2(F_i; H). (The displayed signature prints the adaptedness as plain StronglyMeasurable;
the source fields are StronglyMeasurable[D.F i] / [D.F i.castSucc].) These are exactly the S_pi
conditions; no stronger invariant (no scheme, no boundedness). Same representation choices as the
structure HVecCand.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — As for the structure HVecCand: (1) coordinatewise storage of X, Y, M; (2) the integrands stored per
backward coordinate as (Z_{c.}, U_c) in R^d (+)_2 L^2(nu); (3) admissibility as unconditional
orthogonality to all increments I_i U of L^2(F_i; H) integrands plus E[Delta M|F_i] = 0,
equivalent to Def 3.3's conditional identities at the Levy step; (4) abstract drivers and H, the
paper's case being the Levy instance; M_0 = 0 a.e.
Disagreements with the author's review (shown 2026-10-19T03:40:29Z): As for HVecCand: no disagreement on the meaning, but the review should state that admissibility is
encoded as unconditional orthogonality to all increments I_i U (plus the conditional martingale
property) and why that is equivalent to Definition 3.3 at the Levy increment step.
