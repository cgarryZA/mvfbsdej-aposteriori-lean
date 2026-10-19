### B:ssec:lqinv: Dissertation.PaperSpec.B.sec8_inventory_continuous
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1e7046b66e8b911c7 (pl-fp-v1:2f35c1393b6ac925a408472572c5371b54b8ef3be8f5abc1cd3430c15e0079ea)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:09:49Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:42Z):
Reading (locked before any Lean): sec8_inventory_continuous — body.tex:1693-1699.

Continuous inventory system (scalar, d = 1, single mark with rate nu(E), standing basis):
 dX = [-kappa X - abar m - Y/R] dt + sigma0 dW + h0 dN~, m_t = E X_t, X_0 = xi0;
 -dY = [-kappa Y - abar E Y + Q (X - m) + Qbar m] dt - Z dW - U dN~; Y_T = Q_T (X_T - m_T) +
 Qbar_T m_T.
Claim: the exact solution is affine: Y_t = P_t (X_t - m_t) + Pi_t m_t, Z_t = P_t sigma0,
U_t = P_t h0, with (P, Pi) solving two scalar Riccati ODEs (not printed; by the computation
P' = 2 kappa P + P^2/R - Q, P(T) = Q_T; Pi' = 2 (kappa + abar) Pi + Pi^2/R - Qbar, Pi(T) =
Qbar_T; m' = -(kappa + abar + Pi/R) m).
Faithful statement: under R > 0 (and the positivity giving global Riccati solutions), with P, Pi
the solutions on [0,T] of those Riccati equations, the tuple (X, Y, Z, U) with X the solution of
the forward SDE closed by Y = P(X - m) + Pi m, and Z = P sigma0, U = P h0, is a (square-integrable)
solution of the continuous MV-FBSDEJ on the standing basis (equations hold a.s. for all t). The
Riccati ODEs must be the correct ones (a wrong ODE would make the statement mismatched). A
statement only of the discrete reference would not cover this clause.
Comparison (verdict recorded 2026-10-19T04:00:23Z):
Comparison: sec8_inventory_continuous (Sec8Inventory.lean:115-146).
- Setting: standing basis, any d, n (scalar inventory n = d = 1 included), any sigma-finite nu,
  inventoryCoeffs (the Hamiltonian system), T > 0, R > 0, Q, Qbar > 0, Q_T, Qbar_T >= 0 (weaker than
  the paper's positivity), kappa, abar arbitrary.
- Riccati equations made explicit (unprinted in the paper): P' = 2 kappa P + P^2/R - Q, P(T) = Q_T;
  Pi' = 2(kappa + abar) Pi + Pi^2/R - Qbar, Pi(T) = Qbar_T — I derived exactly these from the ansatz
  in my locked reading. Also consistent with the printed discrete recursions.
- Conclusions: (1) these Riccati equations have solutions on [0, T]; (2) for any such solutions and
  EVERY continuous solution (X, Y, Z, U) of the inventory MV-FBSDEJ (PaperSpec.A.Solution — the
  companion paper's square-integrable solution class), Y_t = P_t (X_t - m_t) + Pi_t m_t a.s. for all
  t in [0, T], and Z_t = P_t sigma0, U_t = P_t h0 (nu-a.e.) for a.e. t, a.s.
- This states "the exact solution is affine with (P, Pi) solving two scalar Riccati equations" in
  the "every solution has this form" direction; existence/uniqueness of the solution is the
  companion clause sec8_inventory_continuous_wellposed, so the two together give the printed
  claim. Integrands identified dt x dP-a.e., the natural equivalence for predictable integrands.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:09:42Z): none
