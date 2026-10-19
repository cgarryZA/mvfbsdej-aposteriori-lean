### B:ssec:lqinv: Dissertation.PaperSpec.B.sec8_inventory_continuous_wellposed
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1d1309bd4e80144be (pl-fp-v1:98ac4a935f258e1aa2b156f2f5555f6d1249170138d5e8ff6a299a92695d131e)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:10:31Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:43Z):
Reading (locked before any Lean): sec8_inventory_continuous_wellposed — §8.2.4 "the exact
solution" (body.tex:1693) with §6 opening (body.tex:820-823) and App. D.2.

Claim (clause): the continuous inventory MV-FBSDEJ (dX = [-kappa X - abar m - Y/R] dt +
sigma0 dW + h0 dN~, m = E X; -dY = [-kappa Y - abar E Y + Q(X - m) + Qbar m] dt - Z dW - U dN~;
Y_T = Q_T (X_T - m_T) + Qbar_T m_T) has exactly one square-integrable solution (X, Y, Z, U) in
S for each initial datum xi0 in L^2(F_0), when R, Q, Qbar, Q_T, Qbar_T > 0 (kappa, abar arbitrary),
Brownian dimension d >= 1 (sigma0 in R^{1 x d}).
Faithful statement: on the standing Brownian–Poisson basis, existence and uniqueness (X, Y up to
indistinguishability / a.s. for every t, Z, U dt x dP(x nu)-a.e.) in the class S (cadlag adapted
X, Y with sup E|.|^2 < infinity, predictable square-integrable Z, U), for every xi0. Narrower if
the uniqueness is only within the affine class or existence only for special xi0.
Comparison (verdict recorded 2026-10-19T04:03:33Z):
Comparison: sec8_inventory_continuous_wellposed (Sec8Inventory.lean:148-178).
- Setting: standing basis with d >= 1, n >= 1 (scalar inventory included), any sigma-finite nu, any
  kappa, abar, sigma0, h0; T > 0 and R, Q, Qbar, Q_T, Qbar_T > 0 — the clause's hypotheses.
- Initial datum: xi0 in L^2 and G0-measurable, G0 the independent initial sigma-algebra (the
  paper's "F_0" names this initial sigma-algebra in §2.1; up to null sets the time-0 field of the
  augmented filtration adds nothing).
- Conclusions: existence of a solution (X, Y, Z, U) in the companion paper's square-integrable
  class (PaperSpec.A.Solution: cadlag adapted X, Y with E sup |.|^2 < infinity, predictable
  finite-energy Z, U, equations a.s. for every t), and uniqueness: X, Y indistinguishable on [0,T],
  Z and U equal in energy (dt x dP and dt x dP x nu a.e.). "Exactly one solution for each initial
  datum".
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:10:23Z): none
