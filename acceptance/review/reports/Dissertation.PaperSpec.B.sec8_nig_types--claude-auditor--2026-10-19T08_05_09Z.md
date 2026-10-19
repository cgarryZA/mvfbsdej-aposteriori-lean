### B:ssec:nigmark: Dissertation.PaperSpec.B.sec8_nig_types
Pins: manuscript B None; project 6efd2a07b85a65093cd1b04064154b61a877b18a; hash ed839d34f480cba17bbc261e3802b72b (pl-fp-v1:f44fe1cefc1829b8ca8efdd5de26208945598586081c087a390120f2439aa6e0)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T08:05:09Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T07:42:31Z):
Reading (locked before any Lean is shown) -- spec:Dissertation.PaperSpec.B.sec8_nig_types

Paper passage: body.tex §8.1.6 (ssec:nigmark), lines 1449-1500. J = \nigTypesVal = 4 disjoint mark
types; E = {1,...,J} x (R \ {0}); nu = sum_{j=1}^J delta_j (x) nu0, with nu0 the symmetric NIG Levy
measure (delta alpha/pi) K_1(alpha|e|)/|e| de; delta = alpha normalises each type:
int e^2 nu0(de) = delta/alpha = \nigTypeEnergyVal = 1. Claims of this clause:
 (a) "By disjointness and the normalisation delta = alpha, q_j(k,e) := 1_{j=k} e satisfies
     <q_j, q_k>_{L^2(nu)} = delta_{jk}"  (orthonormality of the typewise coordinate features);
 (b) "Hence nu(E) = infinity and int_E e^2 nu(de) = J"  (total quadratic energy J; the nu(E)=inf
     part is not in this clause's name);
 (c) chi_NIG(j,e) = a_j e with (a_1..a_4) = (1, 0.7, 0.4, 0)/sqrt(1.65); "The fourth type has zero
     driving coefficient and provides the off-profile perturbation direction": <q_4, chi_NIG>_{L^2(nu)}
     = a_4 = 0 (fourth type orthogonal to the driving profile).

What a faithful formal statement must contain:
* Setting: mark space Fin J (or {1..J}) x R (R\{0}, or R with nu0{0} = 0 - harmless since
  e^2 and q_j vanish at e = 0), nu = sum_j delta_j (x) nu0 (Measure.sum / product with counting
  measure on the type index - any equivalent representation). nu0 either the NIG measure with
  delta = alpha, or (broader) an arbitrary measure on R with int e^2 dnu0 = 1 (sigma-finite as
  needed for products). If it is the general normalised nu0, the printed claim is the instance
  nu0 = NIG(delta = alpha), which needs int e^2 nu0 = delta/alpha = 1 (a separate clause of the
  same claim) -- acceptable as "broader" with that instantiation recorded.
* J: the paper fixes J = 4; a statement for all J >= 1 for (a),(b) is harmlessly broader; (c) must
  be at J = 4 with the printed a = (1,0.7,0.4,0)/sqrt(1.65) (or at least a_4 = 0 with the
  profile chi(j,e) = a_j e).
* Conclusions: (a) for all j,k: q_j in L^2(nu) and int q_j q_k dnu = (1 if j = k else 0);
  (b) int_E e^2 nu(d(k,e)) = J; (c) int q_4 chi_NIG dnu = 0.
* Junk-value check: if inner products are Bochner integrals, a non-integrable integrand
  silently gives 0; for (a) diagonal = 1 and (b) = J /= 0 force integrability, but (c) "= 0" and
  (a) off-diagonal "= 0" could be junk-true unless integrability holds or the integrand is
  identically 0 (here it is: q_j q_k = 0 for j /= k, and q_4 chi = a_4 e^2 = 0 * e^2). Still
  membership q_j in L^2(nu) should be stated or implied.
* The normalisation hypothesis must be satisfiable (witness: e.g. nu0 = dirac 1, or the NIG
  measure); nothing beyond it is assumed.
* The paper does claim (a),(b),(c) at this revision.
Comparison (verdict recorded 2026-10-19T07:50:23Z):
Comparison -- spec:Dissertation.PaperSpec.B.sec8_nig_types
(Lean: Dissertation/PaperSpec/B/Sec8NIG.lean:93-113, nigMeasure/nigDensity/nigK1 lines 28-41;
witness Dissertation/Acceptance/B/Sec8NIG.lean:868)

* nu0: `nigMeasure α α` = Lebesgue withDensity of (delta alpha/pi) K1(alpha|e|)/|e| (0 at e = 0),
  with K1 by its standard integral representation int_0^inf exp(-z cosh t) cosh t dt (correct for
  z > 0, the only arguments used since alpha > 0, e /= 0). Normalisation delta = alpha: yes (both
  arguments alpha). alpha > 0 arbitrary: matches "set delta = alpha".
* E and nu: `Fin J × ℝ` with `Measure.count.prod (nigMeasure α α)` = sum_j delta_j (x) nu0. The
  paper's E = {1..J} x (R\{0}); nu0 has no mass at 0 (density 0 there, Lebesgue null), so harmless.
  nigMeasure is s-finite (withDensity of volume), so the product is the genuine product measure.
* J: the statement is for every J >= 1 (broader than the printed J = \nigTypesVal = 4); the
  printed claim is the instance J = 4.
* (a) orthonormality: `∫ q_j q_k dν = if j = k then 1 else 0` with q_j(k,e) = 1_{k=j} e. Junk-value
  check: the diagonal value 1 forces integrability of q_j^2 (a non-integrable integrand would give
  Bochner 0), so q_j in L^2(nu) is implied; off-diagonal integrand is identically 0. Matches.
* (b) total energy: `∫⁻ ofReal(e^2) dν = J` (lintegral, no junk). Matches "int_E e^2 nu(de) = J".
  Also `ν univ = ⊤` (the paper's nu(E) = infinity, printed in the same sentence) - an extra printed
  conjunct, fine.
* Extra conjunct: `∫ (a_j e)^2 dν = sum_j a_j^2` for every a - an immediate consequence of
  orthonormality (and the reason for the 1/sqrt(1.65) normalisation of chi_NIG); true and harmless.
* (c) at J = 4: `∫ q_4 * chi_NIG dν = 0` with index 3 of Fin 4 = the fourth type and
  a = ![1, 0.7, 0.4, 0]/sqrt 1.65 exactly as printed. The integrand is identically zero (a_4 = 0), so
  the value is genuinely 0 (not a junk 0); matches "the fourth type has zero driving coefficient
  and provides the off-profile perturbation direction".
* Hypotheses alpha > 0, J > 0: witness gives alpha = 1, J = 4; trivially satisfiable.
* The clause is printed at this revision (body.tex 1452-1468, 1487-1498).
Verdict: broader (all J >= 1; printed claim is J = 4), otherwise faithful.
Witness: —
Verdict: broader — Broader than the printed claim only in the number of types: the first conjunct holds for every
J >= 1 (and every alpha > 0 with delta = alpha), whereas the paper fixes J = \nigTypesVal = 4.
Instantiation giving the printed claim: J := 4 (any alpha > 0, delta = alpha) in the first conjunct,
together with the second conjunct, which is already at J = 4 with the printed a. Representation
choices (harmless): mark space Fin J x R (0-based type index, type 4 = index 3) instead of
{1..J} x (R\{0}), nu0 having no mass at 0; K1 by its integral representation; the extra conjuncts
nu(E) = infinity (printed in the same sentence) and int (a_j e)^2 dnu = sum a_j^2 (a direct
consequence of orthonormality).
Disagreements with the author's review (shown 2026-10-19T08:05:02Z): none (same verdict, broader with the instance J = 4). One remark the author's review does not make:
the J = 4 orthogonality conjunct has an identically zero integrand (a_4 = 0), so its value 0 is
genuine rather than a Bochner junk value, and the diagonal value 1 of the orthonormality conjunct
forces integrability of q_j^2, so q_j in L^2(nu) is implied - both checked, no disagreement.
