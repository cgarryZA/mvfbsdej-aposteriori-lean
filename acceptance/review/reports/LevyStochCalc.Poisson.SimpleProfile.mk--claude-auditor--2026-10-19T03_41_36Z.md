### B:abstract, B:app:wp, B:cor:uniq, B:def:Dpi, B:def:incr-adm, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:kw, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec3:kw-unique, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:deepsolver, B:sec:scheme, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: LevyStochCalc.Poisson.SimpleProfile.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 7ffbe0fa1e9bfea20000000000000000 (pl-fp-v1:475cdadd1a13f48d49b39f1729c6ddce812753d274714775a256692f527cf26d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:36Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:40Z):
Reading for def:LevyStochCalc.Poisson.SimpleProfile.mk (locked before any Lean).

The constructor of simple mark profiles: given K, coefficients c : Fin K -> R (or R^m), sets
B : Fin K -> Set E, and proofs that each B_k is measurable with nu(B_k) < infinity, it builds the
profile sum_k c_k 1_{B_k}. Faithful iff the required side conditions are exactly measurability
and finite nu-measure (neither weaker - finite measure is needed for the compensated integral to
be meaningful - nor stronger in a way that excludes simple L^2(nu) functions, e.g. requiring
nu(B_k) > 0 or disjointness would be a harmless normal form only if it does not change the
closure/span used downstream).
Comparison (verdict recorded 2026-10-19T03:40:19Z):
Comparison for def:LevyStochCalc.Poisson.SimpleProfile.mk: constructor taking K, B, measurability
of each B k, pairwise disjointness, nu(B k) /= top, and c. Side conditions: measurability and finite
measure as required by the reading; plus pairwise disjointness, which the reading flagged as
acceptable only as a normal form that does not change the represented class: it does not (every
simple L^2(nu) function has a disjoint representation; density in L^2(nu) is proved).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Pairwise disjointness of the mark sets is an extra constructor argument: a normal form that
leaves the class of represented simple profiles, and hence the span and L^2(nu) closure used by
the compensated integral, unchanged.
(2) Real coefficients only (vector profiles handled coordinatewise downstream).
Disagreements with the author's review (shown 2026-10-19T03:40:27Z): none
