### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:integ, B:ass:lip, B:ass:mono, B:ass:offdiag, B:ass:reg, B:conv:nodewise, B:cor:uniq, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:mvfbsdej, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:progressive, B:sec2:rsz-reduction, B:sec2:single-null-set, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec8:training-bound, B:sec:contres, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.WellPosedness.System.Coeffs.b
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash dc86c23810efa40cc43dc5c78836ad86 (pl-fp-v1:3659eb676a02bc9e13596a7439a5c90e9e50726c5fd2fd8eb703ac40c8e8fbbb)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:24Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:52Z):
Reading for def:Dissertation.WellPosedness.System.Coeffs.b (locked before any Lean is seen)

Paper notion (body.tex l.172): the forward drift b : [0,T] x H x P_2(H) -> R^n,
deterministic, jointly Borel; evaluated along the scheme at (t_i, X_i, Y_i, Z_i, U_i, mu_i)
with mu_i = Law(X_i,Y_i,Z_i,U_i) (full-tuple law) and in the continuous equation at
(s, Theta_s, mu_s).

A faithful Lean field b of the structure Coeffs must be the projection onto a datum of type
(time) -> (point of H = R^n x R^m x R^{m x d} x L^2(nu;R^m)) -> (law on H) -> R^n,
i.e. a deterministic function with exactly these arguments and target R^n (EuclideanSpace
or Fin n -> R with the Euclidean norm where norms are used). It must not take the mark e,
omega, or only part of the tuple/law (state-law restriction is a special case, not the type).
Comparison (verdict recorded 2026-10-19T03:41:12Z):
Comparison for def:Dissertation.WellPosedness.System.Coeffs.b (Coefficients.lean:78-79)

Lean field: b : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin n).
Against the reading: a deterministic function of (time, full tuple θ = (x,y,z,u) ∈ H, full-tuple
law μ ∈ P_2(H)) with values in ℝⁿ (Euclidean norm). ✓ No mark, no ω, not restricted to the state
law. Time over ℝ (only [0,T] used). Law domain P2 of the max-norm TupleH = the paper's P_2(H)
as a set.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: time ranges over ℝ, of which only [0,T] is used; the law argument is
P2 of the tuple space with the max norm, which is the same set of laws as the paper's P_2(H)
(the norms are equivalent).
Disagreements with the author's review (shown 2026-10-19T03:41:21Z): No substantive disagreement. The author's excerpt shown for this unit is empty (a marker
reference only), so it records no reading of its own to compare with. My review records the
following, which the shown excerpt does not: time over ℝ; the law argument is P2 of the max-norm tuple space (same set of laws as P_2(H)).
