### B:app:inv-admiss, B:ass:offdiag, B:conv:nodewise, B:prop:lawbridge, B:rem:joint-admiss, B:rem:lawplugin, B:sec:deepsolver, B:ssec:lqinv, B:ssec:nonlinear-mean, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard: Dissertation.Aposteriori.TerminalOffDiagonalLawLipschitz
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash cc4be685107ba55d063e60938217d341 (pl-fp-v1:c5ae51411928339f476410719992ed3e0d99c29d67a0f040bb1e5ecf3f6185e3)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:58Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:18Z):
Reading of def:Dissertation.Aposteriori.TerminalOffDiagonalLawLipschitz
Paper notion: "together with the analogous bound for g" in Assumption C.1: there is L_mu such that
for every x in R^n and all rho, rho' in P_2(R^n),
   |g(x,rho) - g(x,rho')| <= L_mu W_2(rho,rho'),
pointwise, with W_2 on P_2(R^n) (Euclidean norm). Same x on both sides; the law argument varies
independently of x.
Faithful Lean: exactly that bound (with the same L_mu as the interior part when combined in
AssumptionC1, or its own constant: for the existential "there is L_mu" taking the max is harmless).
Comparison (verdict recorded 2026-10-19T03:40:56Z):
Lean: TerminalOffDiagonalLawLipschitz g Lμ := ∀ x ρ ρ' : P2 (ℝⁿ), ‖g x ρ − g x ρ'‖ ≤ Lμ * w2P ρ ρ'.
Against my reading: every x, all ρ, ρ' in P₂(ℝⁿ), same x, pointwise; W₂ on P₂(ℝⁿ) for the
Euclidean norm (w2P = w2 of the laws) -- yes.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:44:01Z): none
