### B:subsec:fulllaw: Dissertation.PaperSpec.B.sec2_state_law_eval
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba177bc3cf6d4ec0201 (pl-fp-v1:d26c0dbd279e9878587961c444e4ee2f8a157a58f55eccd8bbee9f4991a9791d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:06:22Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:12Z):
# Reading: spec sec2_state_law_eval — state-law case: lifted coefficients at a tuple law

Paper (body.tex 189-191): "The state-law case is recovered by restricting the interior law
argument to Law(X_s); every result below then holds with the Wasserstein terms defined on
P_2(R^n)." The clause concerns the first half: given state-law interior coefficients
psi^s : [0,T] x H x P_2(R^n) -> (target), psi in {b, sigma, h, f}, the full-tuple coefficients
are the lifts psi(t, theta, mu) := psi^s(t, theta, (pi_X)_# mu), pi_X : H -> R^n the state
projection. For any square-integrable random tuple Theta = (X,Y,Z,U) (F_t-measurable) with its
own law mu = Law(Theta): (pi_X)_# Law(Theta) = Law(X), hence
  psi(t, Theta, Law(Theta)) = psi^s(t, Theta, Law(X))   (pointwise in omega, every t).
Since the continuous equations, the Euler scheme (B:eq:dfwd)-(B:eq:dbwd), the coefficients
psi_i along the scheme, and the residuals of Definition B:def:Epi (C^X, C^Y, r_0^X, r_T^Y, Epi)
read the coefficients only at such diagonal inputs (Theta_i, Law(Theta_i)), they are those of
the state-law system (the terminal datum g already takes Law(X_T)).

What a faithful formal statement must contain:
* the lift defined through the X-marginal (pushforward of the tuple law by the projection to
  the state component), for arbitrary state-law coefficients;
* the identity lift(psi)(t, Theta(omega), Law(Theta)) = psi^s(t, Theta(omega), Law(X)) for every
  measurable (a.e.-measurable) tuple Theta on a probability space — every omega, every t;
* the consequence for the objects that read coefficients only at diagonal inputs: e.g. the
  scheme's coefficient values psi_i, the residual paths and the estimator computed with the
  lifted coefficients equal those computed with the state-law coefficients evaluated at
  Law(X_i) (and the scheme solutions coincide). A statement of only the pointwise identity is
  the core; a statement that also equates the residuals/estimator/scheme is fuller. Dropping
  the consequence entirely would be narrower than the clause.
* Edge cases: the law must be the law under the given probability measure P (Measure.map with
  an AEMeasurable tuple; for a non-measurable tuple Measure.map is junk 0 and the identity could
  fail — a measurability hypothesis is legitimate since the paper's tuples are F_t-measurable);
  P_2-membership of the pushforward (finite second moment of X follows from that of Theta).
Comparison (verdict recorded 2026-10-19T03:52:58Z):
# Comparison: spec sec2_state_law_eval vs reading r26

Lean (PaperSpec/B/Sec2StateLaw.lean:84-103): for every probability space, nu, n, m, d,
state-law coefficients b, sigma, h, f : R x H x P2(R^n) -> targets and g : R^n x P2(R^n) -> R^m,
every Theta : Omega -> H with MemLp Theta 2 P, every t and every point theta of H:
  (ofStateLaw b sigma h f g).psi t theta (lawP2 P Theta) = psi t theta (lawP2 P (X of Theta))
for psi in {b, sigma, h, f}, and (ofStateLaw ...).g = g.
ofStateLaw: psi t theta mu := psi^s t theta (margX mu), margX mu = pushforward of mu by the
projection onto the X channel (P2.map with projXH) — the lift through the X-marginal. lawP2 P Theta
is P.map Theta for square-integrable Theta (Dirac junk otherwise, excluded by the MemLp
hypothesis, which also supplies AE-strong measurability).
Against r26:
* Lift via the X-marginal: OK.
* Identity at a diagonal input: stated at any point theta (not only Theta(omega)) with the law
  Law(Theta) — slightly more general, includes the pointwise identity at Theta(omega) for every
  omega and every t. OK.
* Measurability edge case: handled by MemLp (paper's tuples are square integrable). OK.
* Consequence "so the equations, schemes and residuals ... are those of the state-law system": not
  stated as separate equalities. In the formalisation every such object (scheme coefficients
  psi_i, residual paths, estimator, solution predicate) is defined from a Coeffs record by
  evaluating it at (tuple value, lawP2 of the tuple); the state-law system is represented by the
  lifted record ofStateLaw, and the identity says exactly that each such evaluation is the
  state-law coefficient at Law(X). So the consequence is carried by the identity (rewriting at
  each evaluation), there being no separate "state-law scheme" object to compare with. The
  terminal datum is unchanged (g already state-law). I accept this as the formal content of the
  clause.
* Witness: trivial (Dirac probability, constant tuple) — the only hypothesis is MemLp, clearly
  satisfiable.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the state-law system is represented by the lifted coefficient record
ofStateLaw b sigma h f g (law argument fed through the X-marginal margX = pushforward by the
state projection); (2) the clause's consequence for equations, schemes and residuals is not
stated as separate equalities: those objects are defined from a Coeffs record only through
evaluations at (tuple, lawP2 of the tuple), and the stated identity — at every point theta and
every square-integrable Theta, lift(psi)(t, theta, Law Theta) = psi(t, theta, Law X) — is what makes
them the state-law ones; (3) the identity is stated at an arbitrary point theta, which includes the
evaluation at Theta(omega); (4) MemLp Theta is assumed, as for the paper's square-integrable tuples,
to avoid the Dirac junk value of lawP2 off L^2.
Disagreements with the author's review (shown 2026-10-19T04:06:13Z): No disagreement on the content; I agree that the consequence for equations, schemes and residuals
is carried by the stated identity, because every such object reads a Coeffs record only at
(tuple, lawP2 of the tuple). I record this as a representation choice (the consequence is not a
separate conjunct; the identity is stated at an arbitrary point theta; MemLp avoids the Dirac
default of lawP2) rather than plain "faithful". Small inconsistency: the review says "no witness
is needed", while the claim records the witness sec2_state_law_eval_hypotheses (harmless).
