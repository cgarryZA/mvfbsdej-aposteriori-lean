### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:lip, B:ass:mono, B:ass:offdiag, B:conv:nodewise, B:cor:uniq, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:mvfbsdej, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:progressive, B:sec2:rsz-reduction, B:sec2:single-null-set, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec8:training-bound, B:sec:contres, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.WellPosedness.System.Coeffs.g
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 0e65b7c74973b4bd44624f07d09771b2 (pl-fp-v1:ed38905e4718dfc910af15c0ce5d7086835bfdfa0a7c8bc96755c9f0f78ddd20)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:24Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:52Z):
Reading for def:Dissertation.WellPosedness.System.Coeffs.g (locked before any Lean is seen)

Paper notion (body.tex l.176): the terminal datum g : R^n x P_2(R^n) -> R^m, deterministic,
jointly Borel; evaluated at (X_T, Law(X_T)) (terminal STATE law only, not the full tuple law,
and no time argument).

A faithful Lean field g of Coeffs must be the projection onto a datum of type
R^n -> (law on R^n) -> R^m (the law argument a measure/probability measure on R^n, with
P_2 restriction harmless as only laws of L^2 terminal states are used). It must not take a
law on H or a time argument (a time argument fixed at T would be a harmless broadening only
if it is never varied).
Comparison (verdict recorded 2026-10-19T03:41:12Z):
Comparison for def:Dissertation.WellPosedness.System.Coeffs.g (Coefficients.lean:86-87)

Lean field: g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m).
Against the reading: R^n × P_2(R^n) → R^m, terminal state and terminal STATE law, no time
argument, no law on H. ✓ Exactly the paper's signature (P2 = probability measures with finite
second moment on ℝⁿ with the Euclidean norm).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:41:21Z): No substantive disagreement. The author's excerpt shown for this unit is empty (a marker
reference only), so it records no reading of its own to compare with. My review records the
following, which the shown excerpt does not: nothing beyond the exact signature ℝⁿ × P_2(ℝⁿ) → ℝᵐ.
