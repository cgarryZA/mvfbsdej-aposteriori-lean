### B:ssec:nigmark: Dissertation.PaperSpec.B.sec8_nig_asymptotic
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1c5859dd45a4a0c5b (pl-fp-v1:17e3ae0827ec840bded016b45d1b5fc6b6e75b2aaaea8c9dcec06cbb0e70aff7)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:20Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:57Z):
Reading for spec:Dissertation.PaperSpec.B.sec8_nig_asymptotic
(clause: "Positive-real integral representation of the modified Bessel function K_1")

Paper (§8.1.6, B:ssec:nigmark, body.tex:1450-1470): nu_0(de) = (delta alpha/pi) K_1(alpha|e|)/|e|
de on R\{0}, "with K_1 the modified Bessel function of the second kind"; "Since K_1(z) ~ z^{-1}
at the origin, nu_0(de) ~ (delta/pi)|e|^{-2} de there". The paper does not state an integral
representation of K_1; it uses K_1 as the standard special function.
The standard fact behind the clause: for real z > 0, K_1(z) = int_0^infty exp(-z cosh t) cosh t dt
(DLMF 10.32.9 with nu = 1), and this integral converges for every z > 0 (and diverges at z=0).
What a faithful statement can be:
 (a) If the Lean defines K_1 by this integral (Mathlib has no Bessel K), the proposition for this
     clause can only be a well-posedness/representation fact: for every z > 0 the integrand
     t |-> exp(-z cosh t) cosh t is integrable on (0,infty) (or on R, with the factor 1/2), and
     K_1(z) equals that integral, and K_1(z) > 0. Such a statement is a definitional bridge, not a
     claim the paper makes; the paper's claim in this sentence is the asymptotic
     K_1(z) ~ 1/z as z -> 0+ (i.e. z K_1(z) -> 1), hence nu_0 density ~ (delta/pi)|e|^{-2}.
 (b) A faithful statement of the paper's asymptotic claim: for alpha, delta > 0,
     Tendsto (z |-> z K_1(z)) (nhdsWithin 0 (Ioi 0)) (nhds 1), or equivalently the density ratio
     [(delta alpha/pi) K_1(alpha|e|)/|e|] / [(delta/pi)|e|^{-2}] -> 1 as e -> 0.
So: if the unit states only the integral representation (with no independent definition of K_1
to compare against), it states something the paper does not claim at this passage (the paper
asserts no integral formula); a representation statement could be accepted only as a definitional
fact (convergence of the defining integral on the positive reals). I will judge whether the
unit's proposition is a claim of the paper.
Domain: positive reals z > 0 (the clause says "positive-real").
Comparison (verdict recorded 2026-10-19T03:37:57Z):
Comparison for spec:Dissertation.PaperSpec.B.sec8_nig_asymptotic
(Lean: Dissertation/PaperSpec/B/Sec8NIG.lean:50-54; nigK1 at :29-31, nigDensity at :33-35)

Proposition:
  Tendsto (z |-> z * nigK1 z) (nhdsWithin 0 (Ioi 0)) (nhds 1)
  /\ forall alpha delta > 0, Tendsto (e |-> e^2 * nigDensity alpha delta e) (nhdsWithin 0 {0}^c)
       (nhds (delta/pi)).
Definitions: nigK1 z = int_{t in (0,inf)} exp(-z cosh t) cosh t dt; nigDensity alpha delta e =
0 at e = 0, else (delta alpha/pi) nigK1(alpha|e|)/|e|.
Against the reading (option (b), the paper's actual claim in this sentence):
* nigK1 is the standard representation K_1(z) = int_0^inf e^{-z cosh t} cosh t dt, valid for
  real z > 0 (DLMF 10.32.9 / A&S 9.6.24 with nu = 1); for z <= 0 the integral diverges and the
  Bochner integral gives the junk value 0, but both limits only look at z > 0 (resp. alpha|e| > 0).
  So nigK1 = K_1 on the domain used. OK.
* "K_1(z) ~ z^{-1} at the origin": z K_1(z) -> 1 as z -> 0+ -- asymptotic equivalence written
  as a ratio limit. OK.
* "nu_0(de) ~ (delta/pi)|e|^{-2} de there": e^2 * density(e) = (delta/pi) (alpha|e|) K_1(alpha|e|)
  -> delta/pi as e -> 0, e != 0, i.e. density / ((delta/pi)|e|^{-2}) -> 1. OK. Quantified over
  all alpha, delta > 0 (the paper's NIG parameters; the normalisation delta = alpha is an
  instance), with the hypotheses alpha, delta > 0 trivially satisfiable (witness
  sec8_nig_hypotheses: 0 < 1 /\ 0 < 1, i.e. alpha = delta = 1). OK.
* The proposition states a claim the paper makes at this revision (body.tex:1462-1464).
Defect of metadata, not of the proposition: the clause name recorded for it ("Positive-real
integral representation of the modified Bessel function K_1") is the docstring of the
definition nigK1, not a description of the proposition (the Bessel and density asymptotes).
The inventory label should be corrected; the proposition itself is the right one.
Representation choices: K_1 defined through its positive-real integral representation (Mathlib
has no Bessel K); "~" as limit of ratios; density set to 0 at the excluded origin.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) K_1 is defined by its positive-real integral representation int_0^inf e^{-z cosh t} cosh t dt
(Mathlib has no Bessel K); it equals K_1 for z > 0, the only arguments the limits use (junk 0 for
z <= 0 is never reached). (2) "~" is rendered as ratio limits: z K_1(z) -> 1 (z -> 0+) and
e^2 nu_0-density -> delta/pi (e -> 0), stated for all alpha, delta > 0. (3) The density is set to
0 at the excluded origin (measure-zero point). Metadata defect: the clause name in claims.json
("Positive-real integral representation of K_1") describes the definition nigK1, not this
proposition, which states the asymptotes; the label should be corrected.
Disagreements with the author's review (shown 2026-10-19T03:44:11Z): Agreement on the proposition (ratio-limit reading of the two asymptotes, witness alpha = delta = 1).
Disagreements / omissions:
1. The clause name recorded for this proposition in acceptance/claims.json, "Positive-real
   integral representation of the modified Bessel function K_1", is the docstring of the
   definition nigK1, not a description of this proposition (the Bessel and density asymptotes).
   The review does not notice the mislabel; the inventory entry should be renamed.
2. The review does not discuss that K_1 is the definition nigK1 z = int_{(0,inf)} exp(-z cosh t)
   cosh t dt (the DLMF 10.32.9 representation, valid for z > 0), nor its junk value 0 for z <= 0
   (the Bochner integral of a divergent integrand); both are harmless here because the limits only
   use z > 0, but they belong in the review since the meaning of "K_1" rests on them.
