### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:lip, B:ass:offdiag, B:ass:reg, B:conv:nodewise, B:cor:uniq, B:discussion, B:eq:intro-equiv, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:law, B:lem:regvanish, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:cont-rate, B:rem:finiteinf, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:progressive, B:sec2:reps, B:sec2:single-null-set, B:sec4:eff-any-solution, B:sec:contres, B:sec:deepsolver, B:ssec:lqinv, B:ssec:nonlinear-mean, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.Law.IsCoupling
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash b0bdef6c32a05af44418b437fabafbee (pl-fp-v1:e6a1e6bb253d9930cfc2b6712183dfa8c3ebfa603de4488656e0c71bb769dd87)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:59Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:19Z):
Reading of def:Dissertation.Law.IsCoupling
Paper notion: a coupling of two laws mu, mu' (used in W_2, Lemma 2.6 "the pair realises a coupling
of (mu,mu')", and paper A Remark 2.6 / Villani Def 6.1): a probability measure pi on the product
space whose first and second marginals are mu and mu': pi(A x E) = mu(A), pi(E x B) = mu'(B),
i.e. pi.map fst = mu and pi.map snd = mu'.
Faithful Lean: IsCoupling mu nu pi <-> (map Prod.fst pi = mu) and (map Prod.snd pi = nu)
(probability of pi follows when mu is a probability measure; an explicit IsProbabilityMeasure
field is harmless). The product sigma-algebra on X x X must be the one whose marginal maps are
measurable (Mathlib's Prod instance); for Borel spaces over separable metric spaces that is the
Borel sigma-algebra of the product. A sub-probability or arbitrary-mass condition, or only
"marginals dominated", would be wrong.
Comparison (verdict recorded 2026-10-19T03:42:07Z):
Lean: IsCoupling μ ν γ := γ.fst = μ ∧ γ.snd = ν  (Measure.fst = map Prod.fst, Measure.snd = map
Prod.snd), γ a measure on E × E with Mathlib's product σ-algebra.
Against my reading: marginals equal to the two laws -- yes; no separate probability field, which
is harmless (γ univ = μ univ = 1 for probability μ); not a domination or sub-probability
condition -- yes. For the spaces used (separable normed spaces with Borel σ-algebras) the product
σ-algebra is the Borel σ-algebra of the product.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:44:02Z): none
