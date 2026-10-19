### B:sec8:lsmc-identities: Dissertation.PaperSpec.B.sec8_lsmc_identities
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba11fa1a441cf5aa260 (pl-fp-v1:79d12aff9e520ec77d029d28e13c8e608771e0e866e389d47f3d307b8a91155d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:09:32Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:42Z):
Reading (locked before any Lean): sec8_lsmc_identities — body.tex:1644-1653.

Claim (clause): for the discrete backward equation DeltaY_i = -f_i tau + Z_i DeltaW_i +
int U_i dN~_i + DeltaM_i with Y_i, f_i, Z_i, U_i F_{t_i}-measurable and square-integrable,
Y_{i+1} square-integrable, DeltaM_i admissible (Definition 3.3), one has a.s.
  Y_i = E_i[Y_{i+1}] + f_i tau,
  Z_i = tau^{-1} E_i[Y_{i+1} DeltaW_i^T],
and, for every mark space (sigma-finite nu) and every square-integrable F_{t_i}-measurable test
integrand a, the weak identity E_i[<Y_{i+1}, int a dN~_i>] = tau int <U_i, a> dnu.
Faithful statement: these three conclusions from those hypotheses on the standing basis (or an
abstract driver satisfying Def. 3.3), any dimensions or the scalar case; random integrands a.
The paper's printed U-formula is the single-mark specialisation (separate unit). Narrower if the
weak identity were restricted to finite nu when the clause says every mark space.
Comparison (verdict recorded 2026-10-19T03:59:27Z):
Comparison: sec8_lsmc_identities (Sec8LSMC.lean:41-71).
- Setting: standing basis, any sigma-finite nu ("every mark space"), any coefficients C, any n, m, d.
- Hypotheses: Theta^pi solves the Euler scheme (IsScheme; M admissible by the HBackwardData
  structure) and Follows C T (f_i = f(t_i, Theta_i, Law Theta_i), etc.): the discrete backward
  equation (3.2) of the scheme, which is what "the discrete backward equation" refers to.
- Conclusions, every i, c, a.s.: Y_i = E_i[Y_{i+1}] + tau f_i; Z_ij = tau^{-1} E_i[Y_{i+1} DeltaW^j]
  for every j; and the weak identity E_i[Y_{i+1} int a dN~_i] = tau int U_i a dnu for every random
  F_{t_i}-measurable square-integrable a (genuine compensated integral). Exactly the clause.
- The single-mark U formula is the separate unit sec8_lsmc_single_mark.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:09:24Z): none
