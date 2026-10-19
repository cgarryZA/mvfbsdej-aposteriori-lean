### B:rem:lawplugin: Dissertation.PaperSpec.B.rem_lawplugin
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba129164de1ba04f8cf (pl-fp-v1:8bea66dcd508910aaab4c3ce3c776584bfe7730f2eb8b98ac108203cf63c3026)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:10:23Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:42Z):
Reading (locked before any Lean): rem_lawplugin — Remark C.3 (appendices.tex:902-917).

Claim: combining Prop. C.2 with Theorem 4.2 (and 4.1), on grids satisfying the reliability
restriction tau < tau0: for every candidate Theta^ in S_pi and every (frozen pilot) law flow rho,
  C_eff^{-1} ((sqrt(E_pi^plug(rho)) - K_mu W(rho))_+)^2 <= D_pi <= C_rel (sqrt(E_pi^plug(rho)) +
  K_mu W(rho))^2,
with K_mu = C L_mu (1+T) (C the universal constant of Prop. C.2), C_eff from Thm 4.1 (L, T),
C_rel and tau0 from Thm 4.2 (L, T, ||G||, c_G, alpha, beta1, beta2, rank case).
Hypotheses: Assumptions 2.2-2.5, Convention 3.1, Assumption C.1 (L_mu); D_pi against the exact
discrete solution. Constants chosen before the model (as functions of the structural
parameters, K_mu of L_mu, T only). "frozen pilot law flow" = any fixed (deterministic) law flow
rho in P_2(H) for i < N and P_2(R^n) at N. The lower bound only needs Lipschitz + C.1.
Faithful statement: both inequalities with these constants. A statement with constants depending
on the model would be weaker.
Comparison (verdict recorded 2026-10-19T04:02:36Z):
Comparison: rem_lawplugin (AppC.lean:51-79).
- Constants first: a universal K_mu-factor (Kmu > 0, so K_mu = Kmu L_mu (1+T) with a universal C, as
  printed), tau0 and Crel as functions of (L, T, ||G||, c_G, alpha, beta1, beta2, rank case), Ceff
  as a function of (L, T) — the dependencies of Theorems 4.1/4.2 and Prop. C.2; all before the
  model. (They are not literally "the" constants of Theorems 4.1/4.2, but those are themselves
  existential with the same dependence, so the content is the same.)
- Hypotheses: standing basis, JointBorel, Assumptions 2.2-2.5, Assumption C.1 (L_mu >= 0),
  Convention 3.1 at the grid, tau = T/N < tau0 (the reliability restriction). Positivity of tau0,
  Crel, Ceff asserted.
- For every exact discrete solution, every candidate in S_pi and every (frozen) law flow
  (rho_i, rho_N): Ceff^{-1} ((sqrt Eplug - K_mu W)_+)^2 <= D_pi <= Crel (sqrt Eplug + K_mu W)^2 —
  the printed two-sided transfer, with (x)_+ = max(x, 0).
- The frozen pilot law flow is any deterministic law flow (the population functional at a fixed
  rho^A), as in the remark.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:10:16Z): none
