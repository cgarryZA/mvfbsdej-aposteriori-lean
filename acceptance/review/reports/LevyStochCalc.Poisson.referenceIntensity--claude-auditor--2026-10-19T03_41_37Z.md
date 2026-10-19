### B:abstract, B:app:wp, B:cor:uniq, B:def:Dpi, B:def:incr-adm, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:eq:mvfbsdej, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:kw, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:prp-enlargement, B:sec2:rsz-reduction, B:sec3:kw-unique, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:contres, B:sec:deepsolver, B:sec:scheme, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: LevyStochCalc.Poisson.referenceIntensity
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 22b0e836f3d3268f75c31fc958e5d10d (pl-fp-v1:8b1dcd765f972321deb8f7678eb11e3fd45b39b11c750b9194342f0ff6cb79b2)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:37Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:41Z):
Reading for def:LevyStochCalc.Poisson.referenceIntensity (locked before any Lean).

Paper notion: the intensity (compensator) measure dt nu(de) of N on [0,T] x E (body.tex §2.1).
A faithful referenceIntensity must be the product measure Leb (x) nu on time x E, with Leb the
Lebesgue measure on the time axis. Representation choices to check: time axis R_{>=0} (Lebesgue
restricted to [0,infinity), or volume on R>=0) or R, or [0,T]; restricting to [0,T] versus
R_{>=0} is harmless because all sets used are within [0,T] x E (cells (t_i,t_{i+1}] x B). Using
Lebesgue on all of R would also be harmless for cells within [0,T]. Must be the product measure
(Measure.prod), with nu the given sigma-finite mark measure (sigma-finite needed for prod to be
the genuine product). A wrong constant multiple or a different time measure would be unfaithful.
Comparison (verdict recorded 2026-10-19T03:40:20Z):
Comparison for def:LevyStochCalc.Poisson.referenceIntensity:
referenceIntensity nu = (volume.restrict (Ici 0)).prod nu on R x E.
Against the reading: the product measure Leb (x) nu with time axis R and Lebesgue restricted to
[0,inf); Measure.prod with sigma-finite nu (the PRM structure requires [SigmaFinite nu]) is the
genuine product. Agrees with dt nu(de) on every subset of [0,T] x E, the only sets the paper uses.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Time axis R with Lebesgue restricted to [0,inf) instead of [0,T]: agrees on all subsets of
[0,T] x E (the cells used by the paper) and gives negative times zero intensity.
Disagreements with the author's review (shown 2026-10-19T03:40:28Z): The author's review shown for this definition is empty (a marker with no text). It should record
the time axis R with Lebesgue restricted to [0,inf) (agreeing with dt nu(de) on [0,T] x E) and that
Measure.prod with sigma-finite nu is the genuine product. No disagreement on the meaning.
