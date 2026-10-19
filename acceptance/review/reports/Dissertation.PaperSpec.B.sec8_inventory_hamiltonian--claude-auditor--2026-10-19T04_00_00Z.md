### B:ssec:lqinv: Dissertation.PaperSpec.B.sec8_inventory_hamiltonian
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba144a73b67f846b44f (pl-fp-v1:69a667da0d720483a30ddee27025e34bd7072cf67b47f21270c9628b083b3c08)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:00Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:17Z):
Reading for spec:Dissertation.PaperSpec.B.sec8_inventory_hamiltonian
(clause: with p = 2Y, the control part R u^2 + p u of the Hamiltonian is uniquely minimised at
u* = -R^-1 Y). Source body.tex:1661-1700 (§8.2.4).

Paper: scalar LQ mean-field inventory problem, cost J(u) = E[∫ (Q(X-m)^2 + Qbar m^2 + R u^2) dt
+ terminal], dynamics dX = [-κX - abar m + u]dt + σ0 dW + h0 dÑ. The Hamiltonian is
H = p(-κx - abar m + u) + Q(x-m)^2 + Qbar m^2 + R u^2; its u-dependent part is R u^2 + p u.
"The mean-field Pontryagin principle gives u* = -R^{-1} Y. With the adjoint normalised as
p = 2Y ...". Cost positivity (R > 0; App D.2 lists Q, Qbar, R, Q_T, Qbar_T > 0) is the model's
standing setting.

A faithful statement must contain:
- Setting: real scalars; R > 0 (essential: for R <= 0 there is no unique minimiser / R^{-1}
  undefined). Additional cost-positivity hypotheses (Q, Qbar, Q_T, Qbar_T > 0) would be
  harmless as part of the model's standing setting but are not needed.
- Universally quantified adjoint value y (= Y_t(ω), pointwise; or the statement may be stated
  pointwise along processes, for every (t, ω)), with p := 2y.
- Conclusion: u* := -y/R minimises u ↦ R u^2 + p u over all real u (R u*^2 + p u* <= R u^2 + p u
  for all u), AND it is the unique minimiser (any u attaining the minimum, or any u with
  R u^2 + p u <= R u*^2 + p u*, equals u*). Strict inequality for u ≠ u* is an equivalent way.
- The normalisation p = 2Y must actually be used (not p = Y, which would give u* = -Y/(2R)).
- No constants to choose. Not narrower if stated pointwise in y; broader-in-form if stated for
  arbitrary p with u* = -p/(2R) and then instantiated at p = 2y.
Comparison (verdict recorded 2026-10-19T03:39:46Z):
Comparison for spec:Dissertation.PaperSpec.B.sec8_inventory_hamiltonian
(Lean: Dissertation/PaperSpec/B/Sec9Control.lean:40-45).

Lean: ∀ R y : ℝ, 0 < R → ∀ u : ℝ,
  R u^2 + 2yu - (R(-y/R)^2 + 2y(-y/R)) = R(u + y/R)^2  ∧
  (R u^2 + 2yu ≤ R(-y/R)^2 + 2y(-y/R) ↔ u = -y/R).

Item by item against my reading:
- Setting R > 0: present (`0 < R`); no extra cost-positivity hypotheses (fine, not needed).
- Adjoint value y universally quantified, p = 2y used: the control part is written
  `R*u^2 + 2*y*u`, i.e. R u^2 + p u with p = 2y. Correct normalisation.
- Minimisation: first conjunct gives the exact gap R(u + y/R)^2 >= 0 (R > 0), so u* = -y/R is a
  global minimiser over all real u.
- Uniqueness: second conjunct: the value at u is <= the minimum value iff u = u*; this is
  exactly "u* is the unique minimiser" (any u attaining a value <= the minimum is u*).
- u* = -y/R = -R^{-1} y as printed.
- Pointwise statement in y (the paper's statement for each (t, ω)), fine.
Witness `Acceptance.B.sec8_inventory_hamiltonian_hypotheses : (0:ℝ) < 1` exhibits R = 1, so the
only hypothesis is satisfiable (canonical R > 0). Not vacuous.
The clause is claimed in the paper (body.tex:1684-1686: "gives the optimal feedback
u* = -R^{-1}Y. With the adjoint normalised as p_t = 2Y_t ..."). The doc comment says §8.2.3
while the paper's subsection is §8.2.4 — cosmetic.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:21Z): none
