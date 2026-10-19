### B:sec2:single-null-set: Dissertation.PaperSpec.B.sec2_single_null_set
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba14cdad4bfa5d19c6d (pl-fp-v1:9b4ecc12e44920e9d00104e869d34579812a437430bc3c0d75d41bd20956148a)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:06:47Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:40:35Z):
# Reading: spec sec2_single_null_set — one null set of times for every admissible pair

Paper (body.tex 226-227, §2.4 standing conventions): "For each interior condition stated
dt-a.e., there is a single null set of times outside which the condition holds for every
admissible pair in D_t." This fixes the quantifier order of the interior conditions of
Assumption 2.3 (Lipschitz: |db| + |dsigma|_F + ||dh|| + |df| <= L(|dX| + |dY| + |dZ|_F +
||dU|| + W_2(mu,mu')) a.s.) and Assumption 2.5 (interior monotonicity in expectation): it is
  exists S subset [0,T], Leb(S) = 0, such that for all t in [0,T] \ S and all pairs
  (Theta,mu), (Theta',mu') in D_t (F_t-measurable square-integrable tuples with their own laws),
  the condition holds,
NOT "for every pair, for a.e. t" (where the null set may depend on the pair — uncountably many).

What a faithful formal statement must contain: for the formal interior conditions of
Assumptions 2.3 and 2.5 (both of them), for arbitrary coefficients and constants, that whenever
the condition holds (as the formalisation states it) there is one Lebesgue-null set of times
S (independent of the pair) with the condition at every t in [0,T] \ S for every pair in D_t —
or the equivalence of the formal condition with that form. The time measure must be Lebesgue
on [0,T] (restricted volume); the pairs must range over all of D_t at that t (filtration-
dependent F_t-measurability, own laws). Narrower if only one of the two assumptions is covered,
or if the null set is allowed to depend on the pair (that is the opposite order). The statement
is essentially a fact about the shape of the formal assumptions (ae of a forall), so it is
expected to be close to definitional; it is still non-vacuous only if the assumptions it
speaks about are satisfiable (e.g. by the benchmark).
Comparison (verdict recorded 2026-10-19T03:55:06Z):
# Comparison: spec sec2_single_null_set vs reading r29

Lean (PaperSpec/B/Sec2.lean:110-119): for every filtered probability space, nu, dimensions,
constants, G and coefficients C: Assumption23 F P T L C -> Assumption25 F P T G alpha beta_1 beta_2 C
-> there is a measurable S subset R with volume S = 0 such that for all t in [0,T] with t not in S,
LipInteriorAt F P t L C and Mono27At F P t G beta_1 beta_2 C.
Against r29:
* Both interior conditions (Assumption 2.3 interior Lipschitz, Assumption 2.5 interior (2.7)),
  with ONE null set S serving both and every t outside it: OK.
* "for every admissible pair in D_t": LipInteriorAt and Mono27At quantify over all pairs of
  diagonal inputs (strongly F_t-measurable L^2 tuples with lawP2) at that t, so the order is
  "exists S, for t not in S, for all pairs" — the required order; S does not depend on the pair.
  OK.
* Time measure: Lebesgue (volume) on R, restricted to t in [0,T]: OK.
* Implication direction (assumptions => single null set) — the direction the paper uses; the
  formal assumptions are already of the form "a.e. t, for all pairs" (ae of a forall), so this
  is the extraction of the null set; covering both assumptions at once. OK.
* Generality over arbitrary coefficients, constants and filtered spaces: matches "for each interior
  condition stated dt-a.e.".
* Witness sec4_hypotheses: the linear benchmark at sigma_0 = h_0 = 1/2 on a genuine Lévy-driver
  basis with N(0,1) initial datum satisfies Assumptions 2.3 and 2.5 — hypotheses satisfiable at a
  paper instance.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:06:37Z): none
