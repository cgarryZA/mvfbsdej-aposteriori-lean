### B:app:wp: Dissertation.PaperSpec.B.app_wp_finite_continuation
Pins: manuscript B None; project 6efd2a07b85a65093cd1b04064154b61a877b18a; hash ed839d34f480cba1eb70df0815c207ec (pl-fp-v1:f675e2c7a9bee59f0d2fe34294db91791574510a4b285cf4e0c0e86020248449)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T08:05:52Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T07:47:18Z):
Reading (locked before any Lean is shown) -- spec:Dissertation.PaperSpec.B.app_wp_finite_continuation

Paper: appendices.tex 677-679: "Iterating Lemma A.2 [contstep] from E_0 in steps of c_star reaches
E_1 in ceil(1/c_star) steps, proving Proposition 3.7 with tau_0 = tau_wp." Lemma A.2: if E_{lambda0}
is well-posed in S_pi for every square-integrable adapted source, then so is E_{lambda0+c} for every
c in (0, min(c_star, 1 - lambda0)], with c_star > 0 independent of lambda0.

A faithful statement must contain (the clause is the finite-iteration argument, not the analysis
of E_lambda):
* Either abstractly (broader, acceptable): for any predicate WP on [0,1] (or on R), any c_star > 0:
  if WP(0) and for all lambda0 in [0,1] with WP(lambda0) and all c in (0, min(c_star, 1-lambda0)]
  WP(lambda0 + c) holds, then WP(1). Instantiation giving the printed claim: WP(lambda) := "E_lambda
  is well-posed in S_pi for every square-integrable adapted source", c_star := 1/2 (K*_stab L_hom)^-1.
  Or concretely about E_lambda (then the hypotheses are Lemma A.2 and the base case).
* The step count: the iteration lambda_k = min(k c_star, 1) reaches 1 at k = ceil(1/c_star) (each
  increment in (0, min(c_star, 1 - lambda_{k-1})], and lambda_{ceil(1/c_star)} = 1, with
  lambda_k < 1 for k < ceil(1/c_star)). A faithful statement should carry this count (e.g. WP holds
  at each lambda_k, k <= ceil(1/c_star), and lambda at that index is 1; or "after ceil(1/c) steps").
  A statement concluding only WP(1) omits the "in ceil(1/c) steps" part of the clause (narrower in
  content, though the main conclusion).
* Hypothesis of the step must be no stronger than Lemma A.2 gives: only steps c <= min(c_star,
  1 - lambda0) may be used (not steps of arbitrary size, not c_star >= 1 assumed), with
  c_star > 0 arbitrary (small).
* Satisfiable hypotheses (e.g. WP = True).
* Paper does claim it.
Comparison (verdict recorded 2026-10-19T07:56:53Z):
Comparison -- spec:Dissertation.PaperSpec.B.app_wp_finite_continuation
(Lean: Dissertation/PaperSpec/B/AppA.lean:164-177; witness
Dissertation/Acceptance/B/AppAWitness.lean:61)

* Abstract form, as my reading allowed: for every c > 0 and every predicate WP on R. Instantiation:
  WP(lam) := well-posedness of E_lam in S_pi for every source, c := c_star. The witness instantiates
  exactly this (GridWP of the interpolated generators (1 - lam) C_lin + lam C on the linear
  benchmark, with WP 0 from the base case A.3(ii) and the step from Lemma A.2), so the hypotheses are
  met at the intended instance.
* Hypotheses: WP 0 (base case) and the continuation step for every lam in [0,1] with WP lam and
  every c' in (0, min(c, 1 - lam)] - exactly Lemma A.2's conclusion shape, no stronger (no
  arbitrary-size steps, c arbitrary positive).
* Conclusions: WP 1 (E_1 well-posed); WP at lam_i = min(1, i c) for all i <= K = ceil(1/c) (Nat.ceil,
  correct for 1/c > 0); each increment lam_{i+1} - lam_i in (0, c] for i < K (so each is a legal
  Lemma A.2 step: also <= 1 - lam_i automatically as lam_{i+1} <= 1); lam_K = 1. This is "iterating
  Lemma A.2 from E_0 in steps of c_star reaches E_1 in ceil(1/c_star) steps", step count included
  (the increments are positive for every i < K, so K is the exact number of steps).
* No junk values: Nat.ceil of a positive real; min.
* Printed at this revision (appendices.tex 677-679).
Verdict: broader (abstract predicate and step), printed claim at WP = well-posedness of E_lam,
c = c_star.
Witness: —
Verdict: broader — Broader: an abstract iteration statement for any predicate WP on the homotopy parameter and any step
c > 0. Instantiation giving the printed claim: WP(lam) := "E_lam is well-posed in S_pi for every
square-integrable adapted source" (WP 0 is the linear base case A.3(ii), the step hypothesis is
Lemma A.2) and c := c_star = (2 K*_stab L_hom)^-1; then the conclusions say that E_1 is well-posed
and is reached through lam_i = min(1, i c_star), i <= ceil(1/c_star), each a legal Lemma A.2 step,
in exactly ceil(1/c_star) steps. The witness exhibits this instance on the linear benchmark.
Disagreements with the author's review (shown 2026-10-19T08:05:43Z): none. Same verdict (broader) and the same instantiation (WP = well-posedness of E_lam for every source, c = c_star).
