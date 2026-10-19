### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:lip, B:ass:offdiag, B:ass:reg, B:conv:nodewise, B:cor:uniq, B:discussion, B:eq:intro-equiv, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:law, B:lem:regvanish, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:cont-rate, B:rem:finiteinf, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:progressive, B:sec2:reps, B:sec2:single-null-set, B:sec4:eff-any-solution, B:sec:contres, B:sec:deepsolver, B:ssec:lqinv, B:ssec:nonlinear-mean, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.Law.w2sq
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 6e694fea4529496c920fecf03305481e (pl-fp-v1:d3aa0e1f510976fa085cc60bef508780f5008737acd70612955a2f361565a445)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:59Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:19Z):
Reading of def:Dissertation.Law.w2sq
Paper notion: the squared 2-Wasserstein distance W_2(mu,nu)^2 = inf_{pi in Pi(mu,nu)}
int |x-y|^2 dpi, the infimum over couplings (Villani Def 6.1, "W_2 is the 2-Wasserstein distance").
Faithful Lean: the infimum of transportCostSq over all pi with IsCoupling mu nu pi. If Real-valued:
the set of costs is nonempty (product coupling) and bounded below by 0, so sInf is the true inf
provided the costs are the true costs (finite for P_2 laws); if ENNReal-valued, toReal of the
infimum (finite on P_2). For laws outside P_2 the value may be infinite / junk: acceptable as long
as it is only used on P_2.
Comparison (verdict recorded 2026-10-19T03:42:07Z):
Lean: w2sq μ ν : ℝ≥0∞ := ⨅ γ, ⨅ (_ : IsCoupling μ ν γ), transportCostSq γ.
Infimum over all couplings of the quadratic cost, in ℝ≥0∞ (empty family -> ⊤, only for measures
admitting no coupling, e.g. not both probability measures; for P₂ laws it is finite:
w2sq_ne_top). Exactly W₂² of Villani Def 6.1.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:44:03Z): none
