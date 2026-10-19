### B:abstract, B:app:wp, B:cor:uniq, B:def:Dpi, B:def:incr-adm, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:kw, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec3:kw-unique, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:deepsolver, B:sec:scheme, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: LevyStochCalc.Poisson.SimpleProfile.B
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash a9783b721bb4b3c6417437f7afd3c436 (pl-fp-v1:80bfccdf9c38d378ccf89716cb2195da10b1d7abafa227c387a6c3ab9ace84c5)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:36Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:40Z):
Reading for def:LevyStochCalc.Poisson.SimpleProfile.B (locked before any Lean).

The projection giving the mark sets B_k (k < K) of a simple mark profile
a = sum_{k<K} c_k 1_{B_k}. Faithful iff it is the family of measurable mark subsets of
finite nu-measure (the measurability and finiteness may be separate fields). As a structure
projection it carries no meaning beyond the structure; to be checked: the index type matches K
(Fin K) and the sets are subsets of the mark space E (not of time x E).
Comparison (verdict recorded 2026-10-19T03:40:19Z):
Comparison for def:LevyStochCalc.Poisson.SimpleProfile.B: projection B : Fin self.K -> Set E,
the mark sets (subsets of E, indexed by Fin K). Matches the reading (measurability, finiteness and
disjointness are separate fields of the structure). Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:40:27Z): none
