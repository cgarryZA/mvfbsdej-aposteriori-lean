### B:thm:eff, B:abstract, B:intro:equiv, B:sec4:eff-any-solution, B:discussion: Dissertation.PaperSpec.B.thm_eff
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1f758825062c8b9f7 (pl-fp-v1:17cc225dc1203a2413c7b82c49a93dd42fe9558149f2b88aab0b112b5bdfc1d0)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:07:14Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:41Z):
Reading (locked before any Lean): thm_eff — Theorem 4.1 (body.tex:607-617), with Convention 3.1
(nodewise), Def 3.9 (E_pi), (1.2) (D_pi).

Statement: There is C_eff = C_eff(L, T) with C_eff <= K (1+T)^2 (1+L)^2 for a universal K
(constant chosen first, depending only on L and T) such that: for every model in the standing
setting (any dimensions n, m, d; any sigma-finite nu; any deterministic Borel coefficients
b, sigma, h, f, g on H x P_2(H) / R^n x P_2(R^n)) whose coefficients satisfy the Lipschitz bound
of Assumption 2.3 with constant L at the grid nodes (Convention 3.1: inequality at every t_i for all
diagonal pairs, and the terminal bound), for every grid N >= 1 (ANY grid, no mesh restriction),
for every solution Theta^pi in S_pi of the discrete scheme (3.1)-(3.2) (if one exists; no
existence asserted), and every candidate Theta^ in S_pi (adapted, square-integrable, admissible
M^), E_pi(Theta^) <= C_eff D_pi(Theta^, Theta^pi).
No monotonicity (2.5), no G, no integrability-at-origin needed beyond what makes quantities
finite (xi0 in L^2 is natural). Coefficients evaluated at the candidate's own laws (mu^_i =
Law(X^_i, Y^_i, Z^_i, U^_i), Law(X^_N) in g). C_eff must not depend on N, nu, n, m, d, G or the
model. A statement with C_eff depending on more (e.g. on N or the model) is weaker
(mismatched/narrower); one requiring monotonicity or a mesh condition would be narrower.
Comparison (verdict recorded 2026-10-19T03:52:15Z):
Comparison: thm_eff (Sec4.lean:44-64).
- Constants first: exists Ceff : R -> R -> R and K with Ceff L T <= K (1+T)^2 (1+L)^2 for L, T >= 0;
  Ceff depends only on (L, T), chosen before the basis, dimensions, nu, coefficients, N. Matches
  "C_eff <~ (1+T)^2(1+L)^2 depending only on L and T".
- Setting: every standing basis (LevyDriver, independent G0, enlJoint), any n, m, d, sigma-finite
  countably generated nu, coefficients C on H x P2(H) (full-tuple law), xi0, N >= 1 with tau = T/N.
- Hypotheses: JointBorel (standing "deterministic jointly Borel coefficients"), Assumption 2.3
  with L (a.e.-t interior + terminal, the printed "Let Assumption 2.3 hold"), and the interior
  bound at every node t_i, i < N (Convention 3.1). No monotonicity, no G, no mesh restriction.
- Exact solution: any HVecTuple with IsScheme (forward X_{i+1} = X_i + tau b_i + I_i(sigma_i, h_i);
  backward Y_{i+1} = Y_i - tau f_i + I_i(Z_i, U_i) + DeltaM_i, Y_N = g), Follows C T (coefficient
  fields = C at (t_i, Theta_i, Law Theta_i), g at (X_N, Law X_N)), X_0 = xi0, M admissible,
  everything adapted and square integrable: exactly a solution of (3.1)-(3.2) in S_pi;
  "whenever the system admits a solution", for every such solution.
- Candidate: every HVecCand (element of S_pi). Epi (HVecBare.lean:312) = Definition 3.9 with the
  coefficients read along the candidate at its own laws; Dpi = (1.2). The junk branch of D.incr
  (0 when the integrand is not L^2/adapted) does not arise under JointBorel + node Lipschitz
  (the evaluations are adapted and L^2).
- Conclusion: Epi <= Ceff L T * Dpi. Matches (4.1).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:07:07Z): none
