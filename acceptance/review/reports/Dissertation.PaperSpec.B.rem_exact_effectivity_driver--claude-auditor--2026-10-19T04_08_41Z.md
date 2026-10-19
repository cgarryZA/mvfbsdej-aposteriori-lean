### B:rem:exact-effectivity: Dissertation.PaperSpec.B.rem_exact_effectivity_driver
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba155b3c898bd8daaaf (pl-fp-v1:2562976c131665309fd92c30b2aa46301c9d60027f4eeacf90f616e08fa57e30)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:08:41Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:41Z):
Reading (locked before any Lean): rem_exact_effectivity_driver — Remark 8.1 last sentences
(body.tex:1224-1239), computation App. D.1 (appendices.tex:1002-1033).

Base claim: scalar state-law affine benchmark (m = n = d = 1, G = 1: b = abar E X - beta1 Y,
sigma = sigma0 - beta1 Z, h(e) = h0(e) - beta1 U(e), f = beta2 X + cbar E X, g = X + Gbar E X);
Theta^pi an exact discrete solution; candidate Theta^ = Theta^pi except Z^_i = Z^pi_i + V_i,
U^_i = U^pi_i + H_i with V_i, H_i arbitrary square-integrable F_{t_i}-measurable (X^, Y^, M^
equal to the exact ones). With A := sum_i tau E[|V_i|^2 + ||H_i||^2], D_pi = A and
E_pi = (1 + beta1^2) A (so ratio (1+beta1^2)^{-1} if A > 0).
Clause (generalisation): the identity holds for ANY grid driving increments (DeltaW_i, and a
linear jump-integral map a -> I_i(a) on the integrand space V) that satisfy the increment
identities on V: conditional mean zero / orthogonality to the past, Brownian–jump orthogonality,
and isometry up to tau (E|DeltaW_i|^2 = tau, E|I_i(a)|^2 = tau E||a||_V^2 and the polarised
cross identities), as covariance-completed increments do on the feature span V_J.
Faithful statement: for an abstract driver (filtration (F_i), increments adapted, satisfying
these identities for F_{t_i}-measurable integrands in V), the benchmark scheme driven by it, any
exact solution of that scheme, and any Z/U-only perturbation with H_i in V: D_pi = A and
E_pi = (1 + beta1^2) A. Mark-dependent deterministic h0(e) allowed. The driver hypotheses must be
satisfiable by covariance-completed increments (witness), and must not be so strong as to exclude
them nor so weak as to make the identity false. Constants beta1, beta2, abar, cbar, Gbar general.
Comparison (verdict recorded 2026-10-19T03:56:48Z):
Comparison: rem_exact_effectivity_driver (Sec8.lean:117-140).
- Driver: an arbitrary HGridDrivers D on the integrand space H = R (+)_2 L^2(nu) (any sigma-finite nu),
  with node sigma-algebras (sub-sigma-algebras, monotone) and at each step an L2IncrementStep:
  a continuous linear I from L^2(F_i; H) to L^2 with ||I U||^2 = tau ||U||^2 (isometric up to tau, on
  the whole integrand space, including Brownian–jump orthogonality since (V, H) is one integrand),
  orthogonal to every square-integrable F_i-measurable variable (orthogonal to the past, hence
  conditionally centred and cross-cell orthogonal) and F_{i+1}-measurable. This is exactly "any
  grid increments isometric up to tau and orthogonal to the past on their integrand space".
  Covariance-completed increments on V_J are covered by taking the integrand space L^2(nu') with
  nu' = Lambda * (counting measure on J atoms), isometric to V_J (Gram Lambda I).
- D.tau = T/N, D.LeFiltration F T: F appears only in this hypothesis and is universally quantified,
  and the constant ambient filtration always satisfies it, so it is no restriction.
- Model: scalar linear benchmark benchCoeffs with G = 1 and general abar, cbar, Gbar, beta1, beta2,
  sigma0 and h0 in L^2(nu) (mark-dependent deterministic profile allowed).
- Theta^pi: IsScheme + Follows benchCoeffs + X_0 = xi0 (an exact discrete solution driven by D).
  Theta: any element of S_pi with the X, Y, M of Theta^pi (Z, U arbitrary F_{t_i}-measurable L^2).
- Conclusion: Dpi = A, Epi = (1 + beta1^2) A with A = sum_i tau E||Z^_i - Z_i||_H^2 = sum tau
  E(|dZ|^2 + ||dU||^2_{L2(nu)}) — the printed identity.
- Witness: the standard Levy driver over the enlarged filtration with a nonzero perturbation (an
  intended instance, the base case of Remark 8.1). The covariance-completed instance is not
  exhibited, but the hypotheses are the generic step axioms it satisfies.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:08:35Z): none
