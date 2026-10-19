### B:rem:finiteinf, B:rem:benchreg-inf, B:ssec:infmark: Dissertation.PaperSpec.B.sec8_infmark_measure
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1fadb757de46f49e3 (pl-fp-v1:a8d531e3a9efe2c4aa573b0b4311ff769e8ff858b2cb1e214ba7ca6f81beddd3)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:50:41Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:29Z):
# Reading (locked before seeing Lean): spec sec8_infmark_measure

Paper passage: body.tex §8.1.5 (B:ssec:infmark), lines ~1389-1404.
"E=(0,1], nu(de)=Lambda e^{-2} de, Lambda=\infLambdaVal (=1 in figs/aposteriori_infmark.tex), so that
nu(E)=inf, int_E e nu(de)=inf, int_E e^2 nu(de)=Lambda. Multiplication by rho(e)=e is an isometry
L^2(rho^2 nu) -> L^2(nu), since rho^2 nu = Lambda de."

What a faithful formal statement must contain:
* Setting: mark space E = (0,1] (as a subtype, or as the set Ioc 0 1 inside R with nu supported
  there / restricted to it), Borel sigma-algebra; nu = Lambda * e^{-2} * Lebesgue on (0,1]
  (withDensity of ofReal(Lambda e^{-2}) on volume.restrict (Ioc 0 1), or equivalent).
* Lambda: the printed value is Lambda = 1 (\infLambdaVal). A statement for every Lambda > 0 is
  broader and acceptable (instantiation Lambda = 1). Lambda must be > 0 (at Lambda = 0, nu(E)=0,
  and the first two claims fail); a statement for all Lambda >= 0 without positivity would be false
  (not provable) -- so positivity hypothesis 0 < Lambda (or Lambda = 1) needed.
* Conclusions (all four, conjunctively):
  (1) nu(E) = infinity, as an extended (ENNReal) value: nu univ = top (or nu (Ioc 0 1) = top).
  (2) int_E e nu(de) = infinity: must be stated as an ENNReal lintegral = top (or as
      "not Integrable id nu"); a Bochner real integral would be junk 0 and is NOT acceptable.
  (3) int_E e^2 nu(de) = Lambda: either lintegral = ofReal Lambda, or Bochner integral = Lambda
      together with integrability (Bochner without integrability is ok only if equality is
      nontrivial; since Lambda > 0 an equality "= Lambda" of a Bochner integral itself implies
      integrability, so either form is fine).
  (4) Multiplication by rho(e)=e is an isometry L^2(rho^2 nu) -> L^2(nu): for every f in
      L^2(rho^2 nu) (any measurable f, values real or R^m), ||e f||_{L^2(nu)} = ||f||_{L^2(rho^2 nu)},
      i.e. int |e f(e)|^2 nu(de) = int |f|^2 e^2 nu(de); ideally stated as a (linear) isometry
      between the Lp spaces, or as norm equality for all f, possibly as an eLpNorm equality in
      ENNReal for all measurable f. The paper's justification "rho^2 nu = Lambda de" may be included
      (identity of measures) but is the reason, not necessarily a conclusion. Surjectivity not
      claimed. The measure rho^2 nu must be the weighted measure e^2 * nu (withDensity e^2 of nu),
      and it equals Lambda * Lebesgue on (0,1].
* No other hypotheses. No mention of the rest of §8.1.5 (Gram, Sigma(eta), etc.), which are other
  clauses.
* Possible representation: vector-valued (R^m) vs scalar f: the isometry for scalar f implies
  vector-valued componentwise; scalar is acceptable as the paper's U fields are scalar in the
  benchmark (m=1).
Comparison (verdict recorded 2026-10-19T03:36:15Z):
# Comparison: spec sec8_infmark_measure (Dissertation/PaperSpec/B/Sec8InfMark.lean:80-94)

Lean: forall Lambda : R, 0 < Lambda ->
  (1) nuInf Lambda univ = top
  (2) lintegral ofReal e d(nuInf Lambda) = top
  (3) lintegral ofReal (e^2) d(nuInf Lambda) = ofReal Lambda
  (4) (nuInf Lambda).withDensity (ofReal e^2) = ofReal Lambda • volume.restrict (Ioc 0 1)
  (5) forall f : R -> R measurable, lintegral ||e f e||^2 dnu = lintegral ||f e||^2 d(rho^2 nu).
nuInf Lambda := (volume.restrict (Ioc 0 1)).withDensity (e |-> ofReal (Lambda / e^2))
(Aposteriori/BenchmarkInfActivity.lean:50).

Item by item against my reading:
* Setting: measure on R carried by (0,1] with density Lambda e^{-2} w.r.t. Lebesgue: matches the
  printed nu = Lambda e^{-2} de on E=(0,1]. nu(R \ (0,1]) = 0, so nu univ = nu(E) and integrals over
  R are integrals over E. Endpoint 0 excluded by Ioc; no junk at e = 0.
* (1) nu(E) = infinity: as an ENNReal equality. Matches.
* (2) int_E e nu(de) = infinity: stated as a lintegral of ofReal e (e > 0 on the support, so
  ofReal e = e there) = top. Not the junk-prone Bochner form. Matches.
* (3) int_E e^2 nu(de) = Lambda as lintegral = ofReal Lambda (Lambda > 0). Matches.
* (4) rho^2 nu = Lambda de: identity of measures withDensity e^2 of nu = Lambda * Lebesgue on (0,1].
  This is the paper's stated reason, included as a conclusion. Matches.
* (5) isometry: for every measurable real f, ||rho f||^2_{L^2(nu)} = ||f||^2_{L^2(rho^2 nu)} in
  ENNReal (also covers f not in L^2: both sides top). This is exactly the isometry of
  multiplication by e from L^2(rho^2 nu) to L^2(nu) (on a.e.-classes every class has a measurable
  representative). Real-valued f only; vector-valued follows componentwise and the benchmark is
  scalar. Surjectivity not claimed (paper does not claim it). Matches.
* Lambda: the printed claim fixes Lambda = \infLambdaVal = 1; the Lean quantifies over all
  Lambda > 0, a broader statement whose instance Lambda = 1 is the printed claim. Positivity is
  necessary (at Lambda = 0, (1) and (2) fail), so no case of the printed claim is lost.
* Witness: sec8_infmark_Lambda_hypotheses : (0:R) < 1, the hypothesis at the printed Lambda = 1.
  Adequate (the only hypothesis is 0 < Lambda).
* Is it claimed at this revision? Yes: body.tex §8.1.5 lines ~1393-1402 verbatim.
* Constants: none.
Verdict: broader (Lambda > 0 general; printed claim is the instance Lambda = 1).
Witness: —
Verdict: broader — The proposition quantifies over every Lambda > 0, while the paper fixes Lambda = \infLambdaVal = 1
(figs/aposteriori_infmark.tex). The printed claim is the instance Lambda := 1 (hypothesis 0 < 1,
witness Dissertation.Acceptance.B.sec8_infmark_Lambda_hypotheses), with E = (0,1] realised as the
measure nuInf 1 on R carried by Ioc 0 1, so nu(E) = nuInf 1 univ and the integrals over E are the
lintegrals over R. Otherwise every conclusion (nu(E)=inf, int e dnu = inf as a lintegral,
int e^2 dnu = Lambda, rho^2 nu = Lambda de, and the isometry identity for all measurable f) is as
printed.
Disagreements with the author's review (shown 2026-10-19T03:50:33Z): One disagreement, on classification only. The author files the quantification over every
Lambda > 0 as a representation choice ("Lambda > 0 covers the printed Lambda = 1"). The paper
fixes Lambda = \infLambdaVal = 1, so a statement for all Lambda > 0 is broader than the printed
claim, not a different encoding of it. Its review should record the instantiation Lambda := 1
(with the witness 0 < 1) as the instance that gives the printed claim, which is what a broader
proposition needs. On the content I agree with the author: E as R carried by (0,1], the lintegral
forms of the infinite moments, rho^2 nu = Lambda de, and the isometry as a squared-norm identity on
measurable functions, with no surjectivity claimed.
