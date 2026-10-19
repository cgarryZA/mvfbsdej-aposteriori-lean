### B:abstract, B:app:wp, B:cor:uniq, B:def:Dpi, B:def:incr-adm, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:eq:mvfbsdej, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:kw, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:nodewise, B:rem:zfeedback, B:sec2:prp-enlargement, B:sec3:kw-unique, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:contres, B:sec:deepsolver, B:sec:scheme, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: LevyStochCalc.Poisson.PoissonRandomMeasure.compensated
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 98b57d8ea9507e8faf4b33861dc8f3a1 (pl-fp-v1:c09772a16baf1ae70c55e2fb927e8e567cbe5dc278b0b269b673a0e207a91a6f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:36Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:08Z):
Reading for def:LevyStochCalc.Poisson.PoissonRandomMeasure.compensated (locked before any Lean).

Paper notion (body.tex §2.1, l.133-136): N(dt,de) is a Poisson random measure on [0,T]xE with
intensity dt nu(de), nu sigma-finite on a countably generated mark space; the compensated measure
is Ntilde(dt,de) := N(dt,de) - dt nu(de). It is used through Ntilde((t_i,t_{i+1}], de) (Def 3.3)
and the stochastic integrals int_E a dNtilde_i.

What a faithful Lean definition must be: for each omega and each measurable set A of time x
marks with finite intensity (Leb (x) nu)(A) < infinity, the real number
Ntilde(omega)(A) = N(omega)(A) - (Leb (x) nu)(A). Since N(A) is a.s. finite when the intensity
is finite, a real-valued version via toReal is acceptable: (N omega A).toReal - (intensity A).toReal.
Edge cases to check:
 * On sets of infinite intensity Ntilde(A) is not defined in the paper (the signed measure
   difference is undefined); a junk real value there is harmless provided every use is restricted
   to finite-intensity sets (cells (s,t] x B with nu(B) < infinity).
 * On the null event N(omega)(A) = infinity (finite intensity), toReal gives 0: harmless a.s.
 * The intensity subtracted must be the same dt (x) nu that is the intensity of N (not, e.g.,
   nu alone, or Lebesgue on a different time domain), and the time axis must agree with N's.
 * It is not required to be a signed measure in omega; a set function on finite-intensity sets
   suffices for the paper's uses.
Comparison (verdict recorded 2026-10-19T03:40:19Z):
Comparison for def:LevyStochCalc.Poisson.PoissonRandomMeasure.compensated.
Lean: compensated N B omega := (N.N omega B).toReal - (referenceIntensity nu B).toReal, with
referenceIntensity nu = (volume.restrict (Ici 0)).prod nu on R x E.
Item by item against the reading:
 * Ntilde(A) = N(A) - (Leb (x) nu)(A): yes, the subtracted measure is exactly the intensity
   used in the PRM structure's poisson_law field (same referenceIntensity), on the same time axis.
 * Real-valued via toReal: matches the reading's allowed form. On the null event N(A)=infinity
   (finite intensity) toReal gives 0: harmless a.s. (integer_valued field).
 * Infinite-intensity sets: value is junk ((N A).toReal - 0 = 0 a.s. since N A = top a.s.);
   the paper never uses Ntilde on such sets; all uses are cells Ioc a b x B_k with nu(B_k) finite
   (SimpleProfile.B_finite).
 * Time axis R with Lebesgue restricted to [0,inf): on sets inside [0,T] x E this is the paper's
   dt nu(de); on negative-time sets intensity 0 and N = 0 a.s.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Real-valued set function via ENNReal.toReal rather than a signed measure: the paper only
evaluates Ntilde on finite-intensity sets, where N(A) is a.s. finite, so toReal loses nothing a.s.
(2) Junk value on infinite-intensity sets (and on the null event N(A)=infinity): never used.
(3) Time axis R with intensity Lebesgue|[0,inf) (x) nu instead of [0,T] x E: agrees on every set
the paper uses; negative-time sets carry zero intensity.
Disagreements with the author's review (shown 2026-10-19T03:40:27Z): The author's review shown for this definition is empty (a marker with no text), so it records
no reading of the definition. It should at least record: Ntilde(B) = (N B).toReal - (ref B).toReal
is a real-valued set function, meaningful only on finite-intensity sets (junk, never used, on
infinite-intensity sets and on the null event N(B) = infinity), with the time axis R and intensity
Lebesgue|[0,inf) (x) nu. No disagreement on the meaning.
