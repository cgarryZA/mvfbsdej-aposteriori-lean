### B:thm:discrete, B:rem:finiteinf, B:abstract, B:intro:equiv, B:eq:intro-equiv: Dissertation.PaperSpec.B.thm_discrete
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1d91eb16c340b506b (pl-fp-v1:e0c3c29a0683bdabf2f56897100fb855770d6670bf3d8c396bde8710b9bad57c)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:09:17Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:42Z):
Reading (locked before any Lean): thm_discrete — Theorem 4.3 (body.tex:629-638), with Theorems
4.1, 4.2, Convention 3.1, Remark 4.4.

Statement: there are tau0 > 0 and C < infinity, depending only on L, T, ||G||, c_G, alpha, beta1,
beta2 and the rank case (m<n / m=n / m>n), and C_eff = C_eff(L, T) (Thm 4.1, <~ (1+T)^2(1+L)^2),
all chosen before the model, such that for every model in the standing setting (any n, m, d;
sigma-finite countably generated nu; standing filtration with F_0; deterministic jointly Borel
full-tuple-law coefficients; xi0) satisfying Assumptions 2.2-2.5 with those constants AND the
nodewise conditions of Convention 3.1 (Lipschitz and interior monotonicity at every grid node), for
every N with tau = T/N < tau0, for the exact discrete solution Theta^pi in S_pi of (3.1)-(3.2)
(any solution; it is unique), and every candidate Theta^ in S_pi (adapted, square-integrable,
admissible M^): c E_pi <= D_pi <= C E_pi with c = 1/C_eff.
Notes: constants must not depend on N, nu, nu(E), n, m, d beyond the rank case (Remark 4.4).
Laws: candidate's own laws in E_pi; exact solution's own laws in the scheme. The hypotheses must be
satisfiable (witness: e.g. linear benchmark). A Lean statement where tau0/C depend on the model or
on N would be weaker (mismatched). One adding hypotheses beyond 2.2-2.5 + Conv 3.1 would be narrower.
Comparison (verdict recorded 2026-10-19T03:58:35Z):
Comparison: thm_discrete (Sec4.lean:97-132).
- Constants first: Ceff(L, T) with 0 < Ceff <= K(1+T)^2(1+L)^2 (Theorem 4.1's), and tau0, Crel as
  functions of (L, T, ||G||, c_G, alpha, beta1, beta2, rank case = compare m n) — exactly the printed
  dependence; all quantified before the basis, nu (sigma-finite, so nu(E) = infinity allowed:
  Remark 6.10 clause), dimensions and coefficients (Remark 4.4).
- Hypotheses: JointBorel, Assumption 2.2 (xi0), 2.3 (L), 2.4 (G full rank), 2.5 (G, alpha, beta1,
  beta2, admissible constants); per grid: Convention 3.1 at that N (node Lipschitz and node
  monotonicity with the same L, beta1, beta2) and tau = T/N < tau0. Conclusion includes tau0 > 0 at
  these data.
- For every exact discrete solution Theta^pi (IsScheme, Follows C T, X_0 = xi0 — a genuine solution
  of (3.1)-(3.2) in S_pi) and every candidate Theta in S_pi: Ceff^{-1} Epi <= Dpi <= Crel Epi, i.e.
  c Epi <= Dpi <= C Epi with c = 1/C_eff and C from Theorem 4.2. Matches (4.3) and (1.4).
- Witness sec4_hypotheses: linear benchmark with exact solutions on fine grids (non-vacuous).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:09:10Z): none
