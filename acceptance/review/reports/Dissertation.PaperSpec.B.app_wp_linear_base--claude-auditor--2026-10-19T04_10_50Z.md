### B:app:wp: Dissertation.PaperSpec.B.app_wp_linear_base
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba14594b77e3810e90a (pl-fp-v1:2b7e7c28c71334a4bfc8f6576bbd5e0eda5a0ce15306aaa936dc258bf9426b88)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:10:50Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:43Z):
Reading (locked before any Lean): app_wp_linear_base — Appendix A.3(ii) (appendices.tex:430-592).

Claim: the linear endpoint E_0 (coefficients (b, sigma, h, f, g) = (-beta1 G^T y, -beta1 G^T z,
-beta1 G^T u, beta2 G x, G x), G full rank, beta1, beta2 >= 0 with the side conditions of Ass. 2.5)
is well posed for ARBITRARY square-integrable adapted sources (chi_i, gamma_i, eta_i, phi_i,
zeta) in the perturbation channels of (3.4)-(3.5): for every grid with tau < tau_wp (:=
min{tau*_stab, 1/(||G|| sqrt(beta1 beta2)), 1}), every xi0 in L^2(F_0) and every source, there is a
unique solution Theta in S_pi (M admissible) of the perturbed linear scheme, and
||Theta||^2_{S_pi} <= C (E|xi0|^2 + E|zeta|^2 + P), with C = C(T, ||G||, beta1, beta2) uniform in
tau and N (constant chosen before N).
Faithful statement: existence and uniqueness for every source and the bound with a mesh-uniform
constant, under a mesh restriction depending only on structural constants. On the standing basis
(KW projection needed). Narrower if only for zero sources, or with a constant depending on N.
Comparison (verdict recorded 2026-10-19T04:05:14Z):
Comparison: app_wp_linear_base (AppA.lean:102-123).
- Constant first: K(||G||, beta1, beta2, T) > 0 — the printed C = C(T, ||G||, beta1, beta2), uniform
  in tau and N (chosen before the basis, N and the source).
- Linear endpoint: linearGenerator G beta1 beta2 = (-beta1 G^T y, -beta1 G^T z, -beta1 G^T u,
  beta2 G x, G x), law-free, time-free.
- Hypotheses: n, m >= 1, T > 0, beta1, beta2 >= 0 (no rank condition on G, no Assumption 2.5 side
  conditions); per grid: tau <= 1 and tau ||G|| sqrt(beta1 beta2) <= 1 (no tau*_stab).
- Conclusions: GridWP — for EVERY adapted L^2 source s = (chi, gamma, eta, phi, zeta) (HVecPert) and
  every L^2 F_0-measurable initial datum there is a solution of the perturbed linear scheme
  (3.4)-(3.5) (Solves) with that initial value, unique (zero S_pi distance to any other) — and every
  solution satisfies ||Theta||^2_{S_pi} <= K (E|X_0|^2 + E|zeta|^2 + P(s)) (the S_pi norm with the
  terminal M energy, the printed bound).
- Compared with the printed claim (stated for the endpoint of the homotopy of A.3, G full rank,
  beta's from Assumption 2.5, tau < tau_wp = min{tau*_stab, 1/(||G|| sqrt(beta1 beta2)), 1}) the
  hypotheses are weaker: broader.
Verdict: broader.
Witness: —
Verdict: broader — Instantiation giving the printed claim: take G of full rank and beta1, beta2 the (nonnegative)
constants of Assumption 2.5; for tau < tau_wp = min{tau*_stab, 1/(||G|| sqrt(beta1 beta2)), 1} one has
tau <= 1 and tau ||G|| sqrt(beta1 beta2) <= 1, so the Lean statement gives well-posedness of E_0 for
every square-integrable adapted source and initial datum and the bound ||Theta||^2_{S_pi} <=
C(T, ||G||, beta1, beta2) (E|xi0|^2 + E|zeta|^2 + P), uniform in tau and N.
Disagreements with the author's review (shown 2026-10-19T04:10:39Z): Classification only: I record "broader" rather than "faithful". The printed (ii) is stated within
A.3 for the homotopy endpoint under the collected restriction tau < tau_wp =
min{tau*_stab, 1/(||G|| sqrt(beta1 beta2)), 1} (uniqueness of each E_lambda being drawn from step (i),
i.e. Proposition 3.5, which uses the full-rank/admissibility setting); the proposition drops
tau*_stab and the full-rank and admissibility hypotheses and obtains uniqueness from the Riccati
decoupling. The printed claim is the instance tau < tau_wp, G full rank, beta's from
Assumption 2.5. No disagreement on the reading of the bound or the constant's dependence.
