### B:abstract, B:app:wp, B:cor:uniq, B:def:Dpi, B:def:incr-adm, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:eq:mvfbsdej, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:kw, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:prp-enlargement, B:sec2:rsz-reduction, B:sec3:kw-unique, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:contres, B:sec:deepsolver, B:sec:scheme, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: LevyStochCalc.Poisson.poissonMeasureENN
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 599fddfd2c12e9e4b502f9d73d19721c (pl-fp-v1:cffb430a5e473f6e8433a0ce01a00ad4219d613a1005b669ab592ca92277e681)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:37Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:40Z):
Reading for def:LevyStochCalc.Poisson.poissonMeasureENN (locked before any Lean).

Paper notion: N(A) is Poisson distributed with mean (dt (x) nu)(A) (body.tex §2.1), where the mean
lies in [0, infinity]. The law of N(A) is therefore the Poisson distribution with parameter
lambda in [0,infinity] on the extended values N u {infinity}: for lambda < infinity,
P(N(A) = k) = e^{-lambda} lambda^k / k!, k in N (so the law charges only finite values and the
point infinity has mass 0); for lambda = infinity, the Dirac mass at infinity (standard
convention for PRMs with sigma-finite intensity).
A faithful poissonMeasureENN (an R>=0-infinity valued Poisson law, presumably a measure on
R>=0-infinity or on N-infinity, parameter lambda : R>=0-infinity) must be exactly that:
 * lambda < infinity: the pushforward of Poisson(lambda.toReal) on N under the inclusion
   N -> R>=0-infinity (total mass 1);
 * lambda = infinity: dirac infinity.
Edge cases: lambda = 0 gives dirac 0 (Poisson(0)); with lambda = infinity a "Poisson(toReal
infinity) = Poisson(0) = dirac 0" junk would be WRONG (it would force N(A) = 0 a.s. for infinite-
intensity sets, contradicting sigma-additivity and making the PRM structure unsatisfiable or
degenerate when nu(E) = infinity). Must be a probability measure in both cases.
Comparison (verdict recorded 2026-10-19T03:40:20Z):
Comparison for def:LevyStochCalc.Poisson.poissonMeasureENN:
poissonMeasureENN (mu : R>=0) := (poissonMeasure mu).map (Nat.cast : N -> R>=0-infinity), with
Mathlib's poissonMeasure r = sum_n ofReal(exp(-r) r^n / n!) dirac n.
Against the reading: for a finite parameter it is exactly the Poisson(lambda) law pushed into
R>=0-infinity (a probability measure; lambda = 0 gives dirac 0). The parameter type is R>=0, so the
lambda = infinity case my reading worried about does not arise in this definition: the PRM
structure applies it only to finite-intensity sets (poisson_law takes ref B /= top and passes
(ref B).toNNReal), and the infinite-intensity convention N(B) = infinity a.s. is a separate field
(infinite_at_infinite_intensity). So there is no toReal-infinity = 0 junk.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) The parameter is R>=0, not [0, infinity]: the Poisson law is only ever applied at finite
intensities (poisson_law is restricted to ref B /= top, with toNNReal of a finite value), and the
infinite-intensity convention N(B) = infinity a.s. is encoded by a separate PRM field, so no junk
value at lambda = infinity is reachable.
(2) Values in R>=0-infinity via the cast from N, matching N(omega)(B) in R>=0-infinity.
Disagreements with the author's review (shown 2026-10-19T03:40:28Z): The author's review shown for this definition is empty (a marker with no text). It should record
that the parameter is in R>=0 (finite), so the Poisson law is only applied to finite intensities
in the PRM structure, the infinite-intensity convention being the separate field
infinite_at_infinite_intensity. No disagreement on the meaning.
