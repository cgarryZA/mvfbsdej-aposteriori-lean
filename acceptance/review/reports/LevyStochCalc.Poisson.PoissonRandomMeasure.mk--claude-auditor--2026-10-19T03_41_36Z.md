### B:abstract, B:app:wp, B:cor:uniq, B:def:Dpi, B:def:incr-adm, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:eq:mvfbsdej, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:kw, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:prp-enlargement, B:sec2:rsz-reduction, B:sec3:kw-unique, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:contres, B:sec:deepsolver, B:sec:scheme, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: LevyStochCalc.Poisson.PoissonRandomMeasure.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9e96bd1e7398d9ca0000000000000000 (pl-fp-v1:b30560ad9d2ede77d0a73430f425ebe9876724fb020d32cf3e66cf6a29c8737c)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:36Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:40Z):
Reading for def:LevyStochCalc.Poisson.PoissonRandomMeasure.mk (locked before any Lean).

This is the constructor of the structure that represents the paper's Poisson random measure, so
its meaning is the conjunction of the structure's fields. Paper notion (body.tex §2.1): a Poisson
random measure N(dt,de) on [0,T] x E (time axis may be taken as R_{>=0} and restricted) with
intensity measure dt nu(de), nu sigma-finite, independent of W.

A faithful structure/constructor must require, for a probability space (Omega,F,P):
 (a) N : Omega -> Measure(time x E) (a random measure), with omega |-> N(omega)(A) measurable
     for every measurable A;
 (b) for every measurable A, N(A) is Poisson distributed with mean (Leb (x) nu)(A), with the
     standard convention N(A) = infinity a.s. when the mean is infinite (an R>=0-infinity valued
     Poisson law, or an equivalent statement restricted to finite-mean sets: for finite-mean A,
     N(A) ~ Poisson(mean));
 (c) for pairwise disjoint measurable A_1..A_k, N(A_1),...,N(A_k) are independent;
 (d) (usually implied, but acceptable if stated) N(omega) is a counting measure, N-valued on
     finite-intensity sets.
Restricting (b),(c) to sets of finite intensity is the standard equivalent formulation for
sigma-finite intensity (with sigma-finiteness, values on infinite-intensity sets follow by
countable additivity: they are a.s. infinite). Independence of W is a separate hypothesis of
the setting, not of the PRM. Too-weak fields (e.g. only the mean, or no independence on disjoint
sets) or wrong intensity would be unfaithful. The constructor itself adds no content beyond
the fields.
Comparison (verdict recorded 2026-10-19T03:40:19Z):
Comparison for def:LevyStochCalc.Poisson.PoissonRandomMeasure.mk (the structure's fields).
Fields: N : Omega -> Measure (R x E); measurable_eval (omega |-> N omega B measurable for
measurable B); integer_valued (finite intensity: a.s. N B in N); infinite_at_infinite_intensity
(infinite intensity: N B = top a.s.); poisson_law (finite intensity: law of N B =
Poisson(intensity B) on R>=0-infinity); independent_disjoint (countable pairwise-disjoint measurable
families: N(B_i) mutually independent); joint_past_future_independent (sigma(N(B): B subset
(-inf,s] x E) independent of sigma(N((s,t] x A)), nu(A) finite, 0<=s<t).
Against the reading:
 (a) random measure with measurable evaluations: yes.
 (b) Poisson law with the infinity convention: yes (poisson_law + infinite_at_infinite_intensity),
     intensity = Lebesgue|[0,inf) (x) nu.
 (c) independence on disjoint sets: yes, for countable families (equivalent to finite families by
     definition of iIndepFun).
 (d) counting-measure property: only a.s. integer values per region (docstring says so); the
     ω-wise atomicity is a theorem under countable generation (Poisson/Atomic.lean). The paper uses
     N only through counts/compensated integrals, whose joint laws are fixed by (b),(c).
 * The extra field joint_past_future_independent is implied by (b),(c): for B_1..B_k in the past,
   refine with the future cell into finitely many pairwise disjoint sets; each N(B_j) is a finite
   sum of atom counts (N omega is a measure), so independent_disjoint gives independence of
   (N(B_1..B_k)) from N((s,t] x A); the finite families form a pi-system generating the past
   sigma-algebra. So it does not narrow the class of PRMs.
 * Satisfiability: PoissonRandomMeasure.exists_of_sigmaFinite builds one for every sigma-finite nu.
 * Independence from W is not here (it is in the Levy driver), as in the reading.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Time axis R with intensity Lebesgue|[0,inf) (x) nu instead of [0,T] x E: agrees on [0,T] x E;
negative times carry zero intensity.
(2) The counting-measure property is recorded only as a.s. integer values region by region (no
single null set, no atomicity field): the paper uses N only through its counts and compensated
integrals, whose joint law is fixed by the Poisson-law and disjoint-independence fields.
(3) The past/future independence field is a consequence of the Poisson-law and disjoint-
independence fields (pi-system argument), so it adds no restriction; existence is proved
(exists_of_sigmaFinite).
Disagreements with the author's review (shown 2026-10-19T03:40:27Z): The author's review shown for this constructor is empty (a marker with no text). It should record
that the fields encode the Poisson random measure on [0,inf) x E with intensity
Lebesgue|[0,inf) (x) nu (Poisson laws on finite-intensity sets, N = infinity a.s. on infinite-
intensity sets, independence on countable disjoint families), that integer-valuedness is only
a.s. region by region (no atomicity field), that the past/future independence field is implied by
the others, and that existence is proved (exists_of_sigmaFinite). No disagreement on the meaning.
