### B:def:Dpi: Dissertation.PaperSpec.B.def_Dpi_norm
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1ff0cb50e6b5361aa (pl-fp-v1:d58c6ff487bb5f71041e0c9949ac225732e850d5caa35298178c34c2997404b7)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:06:22Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:40Z):
Reading (locked before any Lean): def_Dpi_norm — Definition 3.10 (body.tex:595) with (1.2),
the S_pi norm (body.tex:451-456).

Paper: D_pi of (1.2) = max_i E|dX_i|^2 + max_i E|dY_i|^2 + sum_{i<N} tau(E|dZ_i|_F^2 +
E||dU_i||_{L2(nu)}^2) + E|dM_N|^2, where d = candidate minus exact. The S_pi norm squared is the
same with max_{0<=i<=N} E|M_i|^2 in place of E|M_N|^2. The claim "D_pi = ||Theta^ - Theta^pi||^2_{S_pi}"
holds because for M in M^2(pi) (admissible, M_0 = 0, square-integrable) martingality gives
max_i E|M_i|^2 = E|M_N|^2, applied to the difference dM = M^ - M^pi (difference of admissible
processes is admissible).

Faithful statement: for any two tuples in S_pi (X, Y indexed 0..N, Z, U indexed 0..N-1 with
U_i in L^2(Omega; L^2(nu;R^m)), M admissible with M_0 = 0, all square-integrable, adapted to the
grid filtration), the (1.2) expression for the pair equals the S_pi-norm-squared of the
difference, in particular max_{0<=i<=N} E|dM_i|^2 = E|dM_N|^2. Hypotheses needed: square
integrability (so that the expectations are genuine, not junk 0) and the martingale property
(E_i[Delta M_i] = 0) of both M-components; the exact tuple need not solve the scheme for this
identity (broader is fine). Must use the L^2(nu) norm for U and Frobenius for Z. Edge: the max
over i includes i = 0 where M_0 = 0.
Comparison (verdict recorded 2026-10-19T03:48:12Z):
Comparison: def_Dpi_norm (Sec3ErrorNorm.lean:42-61).
- Setting: standing enlarged basis (LevyDriver, G0 independent, enlJoint at the nodes iT/N via
  levyL2GridDriversEnl, whose step is the genuine Brownian+compensated-Poisson cell increment);
  N >= 1, tau = T/N > 0.
- Theta, Theta' : HVecCand = elements of S_pi: X (n coords, nodes 0..N), Y (m coords, nodes 0..N),
  integrand Z c i in H = R^d (+)_2 L^2(nu) (row c of Z and coordinate c of U), M (m coords, nodes
  0..N); all MemLp 2, adapted (Z, U at t_i), M_0 = 0 a.e., martingale differences E_i[DeltaM] = 0,
  orthogonal to I_i U for all F_{t_i}-measurable L^2 integrands (= admissibility; Def33
  isAdmissible_iff). Matches S_pi with M^2(pi).
- HVecCand.Dpi (HVecBare.lean:213) = (1.2): max_k sum_a E|dX|^2 + max_k sum_c E|dY|^2 +
  sum_i tau sum_c E||dZ_ci||^2_H + sum_c E|dM_c,N|^2. Conclusion: equals the S_pi norm expression
  with the integrand term split into Frobenius (fst) and L^2(nu) (snd) energies and the M term
  max over nodes 0..N of sum_c E|dM_c,k|^2. That is exactly ||Theta - Theta'||^2_{S_pi} and the
  clause "for admissible martingales the terminal energy is the maximum over the nodes".
- Broader than needed: Theta' any element of S_pi (not necessarily the exact solution). Fine.
- Witness (def_Dpi_norm_hypotheses): exhibits a driver, the linear benchmark exact tuple and an
  M-perturbed candidate with positive M energy, so the statement is non-vacuous at an intended
  instance.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:06:16Z): none
