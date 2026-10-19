### B:app:inv-admiss, B:ass:offdiag, B:conv:nodewise, B:prop:lawbridge, B:rem:joint-admiss, B:rem:lawplugin, B:sec:deepsolver, B:ssec:lqinv, B:ssec:nonlinear-mean, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard: Dissertation.Aposteriori.Spec.AssumptionC1.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash bdfdc1882a9688900000000000000000 (pl-fp-v1:c064dcfd262327b80817eb613fef7f0e76e82ac6ff93c2ba1e1c0b58b434a194)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:58Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:18Z):
Reading of def:Dissertation.Aposteriori.Spec.AssumptionC1.mk (constructor; its arguments are the fields of AssumptionC1)
Paper notion: Assumption C.1 (B:ass:offdiag): there is L_mu < infinity such that for every
t in [0,T], theta in H, mu, rho in P_2(H):
  ||psi(t,theta,mu) - psi(t,theta,rho)|| <= L_mu W_2(mu,rho), psi in {b,sigma,h,f}
(coefficient norms of Ass 2.3), together with the analogous bound for g:
  |g(x,rho) - g(x,rho')| <= L_mu W_2(rho,rho') for all x in R^n, rho, rho' in P_2(R^n).
"Scoring only": used only for Prop C.2 (law bridge), not part of the standing assumptions.
Faithful Lean: a structure/Prop with the constant L_mu (as a field, existentially, or a parameter
-- a parameter is fine when the propositions using it quantify it as the paper does, e.g. the
bridge constant C L_mu (1+T) is in terms of it) and the interior (OffDiagonalLawLipschitz) and
terminal (TerminalOffDiagonalLawLipschitz) bounds, both with the same L_mu (or separate
constants: harmless for existence). Every t in [0,T], pointwise, off-diagonal. Must not demand
more (e.g. joint Lipschitz in theta) nor less (a.e. t, diagonal laws only).
For the constructor: its arguments must be exactly the fields above; it adds nothing.
Comparison (verdict recorded 2026-10-19T03:40:56Z):
Unit: AssumptionC1.mk, the constructor: arguments exactly the two fields (interior OffDiagonalLawLipschitz C T Lμ, terminal TerminalOffDiagonalLawLipschitz C.g Lμ). Same content as the structure:
Lean: structure AssumptionC1 (T Lμ) (C) := interior : OffDiagonalLawLipschitz C T Lμ,
terminal : TerminalOffDiagonalLawLipschitz C.g Lμ.
Against my reading: interior bounds at every t in [0,T], every θ, all μ, ϱ in P₂(H), each
coefficient in its own norm, W₂ Hilbert -- yes; the "analogous bound for g" with the same Lμ and
W₂ on P₂(ℝⁿ) -- yes; nothing more (no θ-Lipschitz, no diagonal restriction) -- yes. The paper's
"There is L_μ < ∞" is represented by the parameter Lμ: the propositions quantify it (e.g.
app_inventory_admissible supplies AssumptionC1 T L C with an explicit L; the bridge constant
C L_μ (1+T) is in terms of it). Lμ is not required to be >= 0: harmless (with μ ≠ ϱ at positive
distance a negative Lμ is impossible unless the coefficient law-differences vanish; and any
use of "there is L_μ" may take max(Lμ,0)).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. The existential "There is L_μ < ∞" is a parameter Lμ of the structure; the propositions that
   use AssumptionC1 quantify or exhibit it, which is the paper's reading (its bridge constant is a
   function of L_μ).
2. Lμ is a real with no sign condition: harmless, since the bounds with μ = ϱ are 0 <= 0 and any
   witness can be replaced by max(Lμ, 0), and a negative Lμ only makes the condition stronger.
3. One constant for the interior and the terminal bounds, as the paper's "the analogous bound
   for g" (same L_μ).
Disagreements with the author's review (shown 2026-10-19T03:44:01Z): none on substance. The review describes the structure as the conjunction of the two bounds with one
constant L_μ and the manuscript's "L_μ < ∞" as the existence of such a real; I recorded the
parameterisation of L_μ (and that it carries no sign condition) as representation choices.
