### B:ssec:lqinv: Dissertation.PaperSpec.B.inventoryCost
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 62ee1de0a01634fd2f6452798f12a9f2 (pl-fp-v1:ad7121a9bcbf3ecaf87896e870065c1823a24f393bb83b297b11208a7d402e3d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:00Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:17Z):
Reading for def:Dissertation.PaperSpec.B.inventoryCost (claim B:ssec:lqinv, body.tex:1675-1683).

Paper notion: J(u) = E[ ∫_0^T ( Q (X_t - m_t)^2 + Qbar m_t^2 + R u_t^2 ) dt
                      + Q_T (X_T - m_T)^2 + Qbar_T m_T^2 ],  m_t = E[X_t],
where X is the controlled state dX = [-κ X - abar m + u] dt + σ0 dW + h0 dÑ (scalar), u the
trading rate (adapted, square-integrable control).
A faithful Lean definition: given parameters (Q, Qbar, R, Q_T, Qbar_T, T), a probability
measure P, a state process X : [0,T] × Ω → R and control u : [0,T] × Ω → R (or u with X the
state it generates), return
  E_P[ ∫_0^T (Q (X_t - m_t)^2 + Qbar m_t^2 + R u_t^2) dt + Q_T (X_T - m_T)^2 + Qbar_T m_T^2 ]
with m_t := E_P[X_t] (the mean of X itself, not an arbitrary external flow), Lebesgue measure
on [0,T]. Representation choices acceptable: E∫ versus ∫E (equal by Fubini/Tonelli for
square-integrable X, u since the integrand is nonnegative when the weights are >= 0; the
weights are positive in the paper); taking X as an argument rather than solving the SDE inside
(the cost formula is what J is; whether X is the controlled state is a hypothesis of the
propositions). Edge cases to check: Bochner junk (a non-integrable integrand gives 0, whereas
the paper's J would be +∞; with cost positivity J ∈ [0,∞]); m_t must be E[X_t] at the same
time t; the terminal time T and terminal mean m_T.
Comparison (verdict recorded 2026-10-19T03:42:43Z):
Comparison for def:Dissertation.PaperSpec.B.inventoryCost (PaperSpec/B/Sec9Control.lean:31-38).

Lean: inventoryCost P T R Q Qbar QT QbarT X u :=
  ∫_{t∈[0,T]} ∫_Ω [Q (X_t − E X_t)² + Qbar (E X_t)² + R u_t²] dP dt
  + ∫_Ω [QT (X_T − E X_T)² + QbarT (E X_T)²] dP,  all Bochner integrals, real-valued.
Against my reading:
- The integrand and terminal term are exactly the printed ones with m_t = E_P[X_t] computed from X
  itself at the same t (and m_T at T). ✔
- Order ∫_t E_P[·] instead of E[∫_t ·]: equal by Fubini–Tonelli for jointly measurable,
  square-integrable X, u (nonnegative integrand when the weights are positive). ✔
- X is an argument (the cost formula), not solved inside; that X is the controlled state is a
  hypothesis of the proposition using it (sec8_inventory_optimality: X from ContinuousSolution of
  inventoryCoeffs, competitors X + dx with dx solving the variation equation). ✔
- Junk: Bochner integrals give 0 for non-integrable inputs, where the paper's J would be +∞. The
  only proposition using it (sec8_inventory_optimality) applies it to the solution and to
  square-integrable, progressively measurable variations (finite energy of du, E sup |dx|² < ∞),
  where every integral is genuine, so the junk region is never reached.
- Horizon Icc 0 T with Lebesgue measure. ✔ No factor 1/2 (as printed).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) real-valued Bochner integrals, so for non-integrable X or u the value is
the junk 0 rather than the paper's +∞; harmless because every use (sec8_inventory_optimality)
evaluates it at square-integrable, progressively measurable state/control pairs where all
integrals are genuine; (2) ∫_0^T E[·] dt in place of E ∫_0^T · dt, equal there by Fubini–Tonelli;
(3) the state X is passed as an argument together with u (the controlled-state relation is a
hypothesis of the propositions).
Disagreements with the author's review (shown 2026-10-19T03:58:21Z): none
