### B:sec2:reps: Dissertation.PaperSpec.B.sec2_reps_invariant
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba184c9d1f8d6f2b814 (pl-fp-v1:5b592b7821c070fecd50bbe1798b7b7ff34350b9115d2311b8dc73c336b059ac)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:07:07Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:41:34Z):
# Reading: spec sec2_reps_invariant — representative-independence of coefficient evaluations

Paper (body.tex 155-166, §2.2 "Fixed predictable representatives", citing [CWP, Lemma A.1]):
Z and U are fixed predictable representatives of their L^2(dt x dP) and L^2(dt x dP x nu)
classes; all coefficient identities involving Z, U and the law flows s |-> mu_s = Law(Theta_s),
s |-> mu_s^- = Law(Theta_s^-) (Theta_s^- = (X_{s-}, Y_{s-}, Z_s, U_s)) are understood dt-a.e.;
"those flows are Borel and the identities are independent of the chosen representatives".
Clause: changes of predictable representatives (of Z, U) and of the Borel law versions do not
change the coefficient evaluations in product measure.

Formal content: on the standing basis, with X, Y adapted càdlàg, Z, Z' predictable R^{m x d}
processes equal dt x dP-a.e. on [0,T] x Omega, U, U' predictable L^2(nu;R^m)-valued processes
equal dt x dP-a.e. (equivalently dt x dP x nu-a.e. as functions of (t,omega,e)), and psi in
{b, sigma, h, f} jointly Borel (deterministic):
 (a) the law flows agree for a.e. s: Law(X_s,Y_s,Z_s,U_s) = Law(X_s,Y_s,Z'_s,U'_s) and the same
     for the predictable flows mu^- (Fubini: for a.e. s, Z_s = Z'_s P-a.s.);
 (b) psi(s, Theta_s(omega), mu_s) = psi(s, Theta'_s(omega), mu'_s) for dt x dP-a.e. (s, omega),
     and likewise for the jump coefficient at Theta^-, mu^- (as an L^2(nu)-element dt x dP-a.e.,
     or dt x dP x nu-a.e. in (s,omega,e));
 (c) replacing a law flow by another Borel version equal to it for a.e. s does not change
     psi(s, Theta_s, mu_s) outside a dt x dP-null set.
Quantifiers: for all coefficients, all processes and representatives; the conclusion is an
a.e. equality w.r.t. the product measure (Lebesgue on [0,T]) x P. A faithful statement must
cover both kinds of change (representatives, law versions), the interior coefficients, and
should include the jump coefficient (it is read at Theta^-); the a.e. must be the product
measure, not "for every s". Hypotheses that the paper does not state (e.g. continuity of the
coefficients in the law) would narrow it; Borel measurability of psi is the paper's standing
assumption. Representing "law" via Measure.map requires (AE)measurability of the processes at
each s, which holds for predictable/adapted processes.
Comparison (verdict recorded 2026-10-19T03:56:33Z):
# Comparison: spec sec2_reps_invariant vs reading r31

Lean (PaperSpec/B/Sec2.lean:87-108): for every probability space, nu, n, m, d, T, coordinate
processes X, Y, two Brownian integrands Z, Z' (coordinates), two jump integrands U, U' (functions
of time, omega, mark), two law flows rho, rho' : R -> P2(H) and an ARBITRARY map
psi : R x H x P2(H) -> W: if
  Z = Z' (each coordinate) a.e. for energyMeasure P T = P x Leb|[0,T] on Omega x R,
  U = U' a.e. for markedEnergyMeasure P nu T = P x (Leb|[0,T] x nu) on Omega x R x E,
  (rho s).law = P.map(tupleAt X Y Z U s) for a.e. s in [0,T], and likewise rho' with (Z', U'),
then rho = rho' for a.e. s in [0,T], and
  psi(s, tupleAt X Y Z U s omega, rho s) = psi(s, tupleAt X Y Z' U' s omega, rho' s)
for energyMeasure-a.e. (omega, s).
tupleAt packs (X_s, Y_s, Z_s as an m x d array, uLift of e |-> U_s(omega, e) in L^2(nu;R^m)),
uLift being the L^2 class (0 junk if not square integrable — equal for nu-a.e.-equal
functions, so harmless).
Against r31:
* (a) law flows agree a.e. s: the first conjunct. The predictable flow mu^- is covered by applying
  the statement to the left-limit processes (X, Y are arbitrary, docstring notes it). OK.
* (b) coefficient evaluations agree dt x dP-a.e., for any psi — covers b, sigma, f and the jump
  coefficient h (as an L^2(nu)-valued map) at Theta or at Theta^- (via left limits). OK; equality
  of h as an L^2(nu) element dt x dP-a.e. is the paper's identity.
* (c) Borel law versions: rho, rho' are arbitrary flows that represent the laws a.e.; the
  conclusion covers changing the version. OK.
* Measures: product measure Lebesgue on [0,T] x P (and x nu for U). OK.
* Hypotheses dropped relative to the paper: no predictability/adaptedness of Z, U, X, Y, no Borel
  measurability of psi or of the flows — the conclusion does not need them (it is an a.e.
  equality of evaluations at a.e.-equal arguments). Broader.
* Witness: one-point space, Dirac laws — the representation hypothesis is satisfiable (with
  Z' = Z, U' = U trivially). Fine.
Verdict: broader.
Witness: —
Verdict: broader — Broader: the proposition needs no predictability, adaptedness or càdlàg property of the
processes, no Borel measurability of the coefficient (psi is an arbitrary map R x H x P2(H) -> W)
and no Borel property of the law flows, only the a.e. equalities and the a.e. representation of
the laws. Instantiation giving the printed claim: X, Y the state and value processes of the
solution (or their left limits leftLimProc X, leftLimProc Y for the predictable flow mu^-), (Z, U)
and (Z', U') two predictable representatives of the same L^2(dt x dP) and L^2(dt x dP x nu)
classes, rho, rho' Borel versions of the law flows s |-> Law(Theta_s) (resp. Law(Theta_s^-)), and
psi in {b, sigma, h, f}; the conclusion is then that the flows agree for a.e. s and that the
coefficient evaluations are independent of the representatives and versions dt x dP-a.e.
Disagreements with the author's review (shown 2026-10-19T04:07:00Z): Agreement on the reading and on the coverage of the left-limit flow via X_-, Y_-. On the
classification I differ: the proposition drops every hypothesis of the paper's setting that the
conclusion does not need. It assumes no predictability or adaptedness of Z, U, X, Y, no Borel
measurability of the coefficient psi (arbitrary), and no Borel property of the flow versions. It
is therefore broader than the printed sentence, and the review should state the instantiation:
X, Y the solution's state and value (or their left limits); (Z, U) and (Z', U') two predictable
representatives; rho, rho' Borel versions of the law flows; psi in {b, sigma, h, f}. The
witness is a one-point space with Z' = Z, U' = U, which exercises no genuine change of
representative. It shows only that the representation hypothesis can be met.
