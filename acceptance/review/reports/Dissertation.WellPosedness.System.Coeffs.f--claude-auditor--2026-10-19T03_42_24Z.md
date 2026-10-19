### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:integ, B:ass:lip, B:ass:mono, B:ass:offdiag, B:ass:reg, B:conv:nodewise, B:cor:uniq, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:mvfbsdej, B:eq:pbwd, B:eq:pfwd, B:eq:training-backward-bound, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:progressive, B:sec2:rsz-reduction, B:sec2:single-null-set, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec8:training-bound, B:sec:contres, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.WellPosedness.System.Coeffs.f
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash e2af0d025a8b0b0a1f17d136a425c783 (pl-fp-v1:f58edf40c4e903f8be7ded371e2228cf3d5bd11fd1db525e947f75472c4566be)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:24Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:52Z):
Reading for def:Dissertation.WellPosedness.System.Coeffs.f (locked before any Lean is seen)

Paper notion (body.tex l.175): the backward generator f : [0,T] x H x P_2(H) -> R^m,
deterministic, jointly Borel; enters the backward equation as +int_t^T f(s,Theta_s,mu_s) ds
and the scheme as Delta Y_i = -f_i tau + ...

A faithful Lean field f of Coeffs must be the projection onto a datum of type
(time) -> (point of H) -> (law on H) -> R^m, deterministic, with the full tuple (x,y,z,u)
and the full-tuple law as arguments; target R^m with the Euclidean norm where used. Sign
convention: the Lean field is the f of the paper (the scheme/equation, not the field, carries
the minus sign) — to be checked where it is used, but the field itself is just the map.
Comparison (verdict recorded 2026-10-19T03:41:12Z):
Comparison for def:Dissertation.WellPosedness.System.Coeffs.f (Coefficients.lean:84-85)

Lean field: f : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin m).
Against the reading: the backward generator, deterministic function of (time, full tuple,
full-tuple law) with values in ℝᵐ. ✓ The field is the map itself; signs are carried by the
equations/scheme (e.g. DiagonalMonotone pairs −δf with G δX). ✓ Time over ℝ.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: time ranges over ℝ, of which only [0,T] is used; the law argument is
P2 of the tuple space with the max norm, which is the same set of laws as the paper's P_2(H)
(the norms are equivalent).
Disagreements with the author's review (shown 2026-10-19T03:41:21Z): No substantive disagreement. The author's excerpt shown for this unit is empty (a marker
reference only), so it records no reading of its own to compare with. My review records the
following, which the shown excerpt does not: time over ℝ; the law argument is P2 of the max-norm tuple space; signs are carried by the equations, not the field.
