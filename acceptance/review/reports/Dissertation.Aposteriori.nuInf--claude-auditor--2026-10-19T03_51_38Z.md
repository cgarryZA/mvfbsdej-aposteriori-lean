### B:rem:benchreg-inf, B:rem:finiteinf, B:sec9:second-moments, B:ssec:infmark: Dissertation.Aposteriori.nuInf
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash be495e9c036cce7ad36de0d0a32c6f47 (pl-fp-v1:01ed2d788d0f5e81982de56b2974843826dc33255d2f6c84faaadf9275e8b76f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:38Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:30Z):
# Reading (locked): def nuInf

Paper notion: §8.1.5 (B:ssec:infmark): mark space E=(0,1], nu(de) = Lambda e^{-2} de, Lambda =
\infLambdaVal = 1 (figs/aposteriori_infmark.tex). Used in Remark D.1, Remark 6.10, §9.1.6.
Faithful Lean definition: the measure on the mark space (either a measure on R concentrated on
Ioc 0 1, e.g. (volume.restrict (Ioc 0 1)).withDensity (e |-> ofReal(Lambda * e^{-2})), or a measure
on the subtype (0,1]) with density Lambda e^{-2} w.r.t. Lebesgue. Lambda either fixed to 1 or a
parameter (then Lambda > 0 should be assumed where the claims use it). Edge cases: e^{-2} at e=0:
0 is excluded from (0,1] so irrelevant on the restricted measure; but if the density is put on all
of R without restriction, the measure would be wrong (mass on (1,inf) and negative e). In Lean
x^(-2:Z) at 0 is 0 (inverse junk) -- harmless after restricting to (0,1]. ofReal of a negative
Lambda gives 0 -- irrelevant for Lambda > 0. Must be sigma-finite (it is: finite on (1/k,1]).
Comparison (verdict recorded 2026-10-19T03:45:44Z):
# Comparison: def nuInf (Dissertation/Aposteriori/BenchmarkInfActivity.lean:49-51)

Lean: nuInf Lambda := (volume.restrict (Ioc 0 1)).withDensity (e |-> ofReal (Lambda / e^2)), a measure
on R; SigmaFinite instance provided.
Against my reading: nu(de) = Lambda e^{-2} de on E = (0,1]. The measure lives on R but is carried by
(0,1] (restriction of Lebesgue to Ioc 0 1), so the mark space E is realised as R with nu concentrated
on (0,1]: integrals and masses agree with those over E. Density Lambda / e^2 = Lambda e^{-2} on
(0,1]; e = 0 excluded, so no 0^{-1} junk matters. Lambda is a parameter (printed Lambda = 1);
for Lambda <= 0 the density ofReal(...) is 0 and the measure is 0 (junk, but every use assumes
0 < Lambda, e.g. sec8_infmark_*). sigma-finite: yes. Countably generated mark space (R, Borel): yes.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) The mark space E = (0,1] is realised as R, with nu concentrated on
Ioc 0 1 by restricting Lebesgue measure. Masses and integrals are those over (0,1], and e = 0 is
excluded, so the e^{-2} singularity creates no junk. (2) Lambda is a parameter, with the printed
value Lambda = 1 as an instance. For Lambda <= 0 ofReal gives the zero measure, a junk value that
no use reaches, since all statements assume 0 < Lambda.
Disagreements with the author's review (shown 2026-10-19T03:51:32Z): none
