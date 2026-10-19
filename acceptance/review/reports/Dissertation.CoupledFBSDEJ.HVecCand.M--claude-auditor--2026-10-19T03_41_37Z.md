### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Dpi, B:def:Epi, B:discussion, B:eq:Dpi, B:eq:intro-epi, B:eq:intro-equiv, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:lawbridge, B:prop:pert, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec:deepsolver, B:ssec:matched, B:ssec:rank, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel: Dissertation.CoupledFBSDEJ.HVecCand.M
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 62f8944eaa1ec33a728abde59a947f10 (pl-fp-v1:68ddab7d8c1bd67882815b82311418206387fc5179908f83f12fcfd5aa51e1fb)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:37Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:41Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecCand.M (locked before any Lean).

The projection giving the fifth channel of a candidate: the orthogonal-martingale component
M^ = (M^_i)_{i=0..N}, M^_i in R^m (or the Y-value space), adapted, square-integrable, M^_0 = 0,
admissible (Def 3.3). As a structure projection it must be a random sequence i |-> (Omega -> Y-
space) with the SAME value space as Y (it enters C^Y as - M^_{i+1}). The conditions M_0 = 0 and
admissibility may be imposed elsewhere (hypotheses), which is harmless if the propositions impose
them; values at i > N ignored.
Comparison (verdict recorded 2026-10-19T03:40:21Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecCand.M: projection
M : Fin m -> Fin (N+1) -> Omega -> R, one real martingale per backward coordinate (same value
space R^m as Y, coordinatewise), indices 0..N; M_0 = 0 a.e., admissibility, adaptedness and
integrability are structure fields. Enters resY as - M_{c,i+1}: consistent.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) R^m-valued sequence stored coordinatewise as Fin m -> Fin (N+1) -> Omega -> R, matching Y's
coordinates; its conditions (M_0 = 0 a.e., admissible, adapted, L^2) are separate fields.
Disagreements with the author's review (shown 2026-10-19T03:40:28Z): none
