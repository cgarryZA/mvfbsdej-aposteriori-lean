### B:sec2:reps: LevyStochCalc.Brownian.Ito.energyMeasure
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 8bb90a671c0f63eba6329d346b422bc3 (pl-fp-v1:44daab3706e079af5d0ff371170231e0f8f609a1bf7142b8c20cd86b9e8482fd)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:07:50Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:42:24Z):
# Reading: def LevyStochCalc.Brownian.Ito.energyMeasure — the measure dt x dP

Paper (§2.2, body.tex 155-160): Z is a fixed predictable representative of its
L^2(dt x dP) class; "dt-a.e." / "in product measure" statements about Z and the coefficient
evaluations refer to the product of Lebesgue measure on the time interval [0,T] and P. The
Brownian Itô isometry E|int Z dW|^2 = E int |Z|^2 dt is an L^2 isometry for this measure
("energy measure" of the Brownian integral).

A faithful Lean definition: the product measure (Lebesgue restricted to the horizon [0,T],
or (0,T] — equal up to a null set) x P on time x Omega (possibly trimmed to, or considered on,
the predictable sigma-algebra; the measure of predictable sets is the same). If it is
Lebesgue on all of [0, infinity) x P the horizon must be imposed elsewhere (then a.e.
statements about [0,T] remain correct, as a.e. on the larger set implies a.e. on the smaller).
It must not be a probability-normalised time measure (dt/T) in a way that changes null sets
(normalisation does not change null sets, so even that is harmless for a.e. statements), and
it must be the product with the standing P (not another measure).
Comparison (verdict recorded 2026-10-19T03:57:57Z):
# Comparison: def LevyStochCalc.Brownian.Ito.energyMeasure vs reading r35

Lean: energyMeasure P T = P.prod (volume.restrict (Icc 0 T)), a measure on Omega x R: the product
of the sample measure with Lebesgue measure restricted to the horizon [0,T]. This is dt x dP on
[0,T] x Omega with the factors written in the order Omega x time (the uses index p.1 = omega,
p.2 = time accordingly, as in sec2_reps_invariant). On the full product sigma-algebra (no
trimming); predictable sets have the same measure. The standing P is a parameter. Matches the
reading (factor order is immaterial for null sets and integrals by Fubini/Tonelli for these
sigma-finite measures).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:07:40Z): none
