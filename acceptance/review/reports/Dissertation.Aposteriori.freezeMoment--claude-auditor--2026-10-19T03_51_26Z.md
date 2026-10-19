### B:abstract, B:discussion, B:lem:freezing-error, B:prop:discerr, B:rem:cont-rate, B:rem:finiteinf, B:rem:zfeedback, B:thm:cont: Dissertation.Aposteriori.freezeMoment
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash e057858956be3701e3e14384331b028f (pl-fp-v1:61b914197dde48ba3e666ad74f5fb2ae5667440e7a51017e654e1495f7dacb3c)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:26Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:30Z):
# Reading (locked): def freezeMoment

Paper notion (the name points to Lemma B.1 (B:lem:freezing-error) and its proof, Appendix B.2): the
coefficient-freezing estimate uses, besides omega(tau) and R(tau), "the solution's L^2 bounds --
uniform in time for X,Y, time-integrated for Z,U", i.e. the moment quantity
  int_{t_i}^{t_{i+1}} E( 1 + ||Theta_s^-||_H^2 + W_2(mu_s^-,delta_0)^2 ) ds  (summed over i),
which by W_2(mu,delta_0)^2 = E||Theta||^2 is controlled by
  T(1 + 2 sup_t(E|X_t|^2+E|Y_t|^2)) + 2 E int_0^T (|Z_s|_F^2 + ||U_s||^2) ds;
Theorem 5.6's constants "depend ... on the continuous solution's L^2-moment bound". Alternatively the
name could denote the freezing-defect energy of (B:eq:freezesum):
  sum_i int_{t_i}^{t_{i+1}} E[ |delta_i b(s)|^2 + |delta_i sigma(s)|_F^2 + |delta_i f(s)|^2
                               + ||delta_i h(s,.)||_{L^2(nu)}^2 ] ds,
  delta_i psi(s) = psi(s,Theta_s,mu_s) - psi(t_i, Thetacheck_i, mucheck_i),
  delta_i h(s,e) = h(s,Theta_s^-,e,mu_s^-) - h(t_i,Thetacheck_i,e,mucheck_i),
  Thetacheck_i = (X_{t_i},Y_{t_i},Zcheck_i,Ucheck_i), mucheck_i its law.
Faithful Lean definition, whichever it is: it must be exactly one of these paper quantities with the
paper's ingredients (the law of the full tuple, the grid projections Zcheck/Ucheck, Hilbert norm on
H, Frobenius norm, L^2(nu) norm, left limits in the h-term) -- or, if it is an implementation
quantity (e.g. a moment bound of the solution sup_t E|X_t|^2 + ... used as a constant), then it must
be finite for solutions in S and enter the statements only as a constant the paper allows (Theorem 5.6
allows dependence on the solution's L^2-moment bound; Theorem 4.3's constants do not).
Comparison (verdict recorded 2026-10-19T03:44:59Z):
# Comparison: def freezeMoment (Dissertation/Aposteriori/FreezingDefect.lean:205-214)

Lean (ENNReal): ofReal T * (1 + 2 (sup_{t in [0,T]} E|X_t|^2 + sup_{t in [0,T]} E|Y_t|^2))
  + 2 (E int_{[0,T]} |Z_s|_F^2 ds + E int_{[0,T]} ||U_s||^2_{L^2(nu)} ds).
Against my reading: this is the first alternative I recorded -- the solution's L^2-moment constant
of the freezing estimate (Lemma B.1's proof: "The solution's L^2 bounds -- uniform in time for X,Y,
time-integrated for Z,U -- make the time-freezing part integrate to C omega(tau)^2"; Theorem 5.6:
constants depend "on the continuous solution's L^2-moment bound"). Indeed
int_0^T E(1 + ||Theta_s||_H^2 + W_2(mu_s,delta_0)^2) ds = int_0^T (1 + 2 E||Theta_s||^2) ds
<= T (1 + 2 (M_X + M_Y)) + 2 (E_Z + E_U), the displayed quantity (Hilbert norm of H, Frobenius Z,
L^2(nu) U). It is not a printed named object of the paper but a concrete form of the "L^2-moment
bound" the paper allows constants to depend on; finite for a solution in S. Components: sup of E
(not E sup) for X, Y, as in S^2; Frobenius norm (zMat); L^2(nu;R^m) norm (uFib, junk 0 only on a
dt x dP-null set for U in H^2_N).
The definition is faithful provided statements use it only as an allowed constant dependence
(Thm 5.6 / Prop 5.5 / Lemma B.1), not in Theorem 4.3's structural-only constants -- that is a matter
for the propositions' reviews.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) The paper's unnamed "L^2-moment bound of the continuous solution" is
the concrete ENNReal constant T(1 + 2(sup_t E|X_t|^2 + sup_t E|Y_t|^2)) + 2(E int_0^T |Z|_F^2 +
E int_0^T ||U||^2_{L^2(nu)}). This bounds int_0^T E(1 + ||Theta_s||^2 + W_2(mu_s, delta_0)^2) ds,
the moment term of the freezing estimate, so it is a legitimate form of the moment bound that
Theorem 5.6's constants may depend on. (2) It uses ENNReal, sup-of-expectations for X and Y as in
S^2, the Frobenius norm for Z, and L^2(nu) for U (uFib's junk 0 only on a null set). Whether a
proposition may let its constant depend on it is for that proposition's review.
Disagreements with the author's review (shown 2026-10-19T03:51:09Z): none
