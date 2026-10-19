### B:rem:nodewise: Dissertation.PaperSpec.B.rem_nodewise_regular
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba15f800267f38e4145 (pl-fp-v1:793b30553bf950b68d78bee648c56c7bd5f888ae4b4d5e34f537ac73c654d0e4)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:09:10Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:42Z):
Reading (locked before any Lean): rem_nodewise_regular — Remark 3.2 first paragraph
(body.tex:372-379).

Claim (i): under Assumption 6.4 (omega(tau) -> 0, the growth-weighted sup time modulus over all
theta in H, mu in P_2(H)), the coefficient maps are continuous in time in the growth-weighted
norm, so the dt-a.e. structural inequalities (the interior Lipschitz bound of Ass. 2.3 and the
interior monotonicity of Ass. 2.5, which hold for every t outside one Lebesgue-null set, for every
pair in D_t) extend to EVERY t < T, with the same constants. The limit is taken from above
(s_n decreasing to t, s_n in the good set), so F_t-measurable inputs remain F_{s_n}-measurable,
i.e. pairs in D_t are pairs in D_{s_n}.
Faithful statement: hypotheses: (a) exists a null set S of times such that for every t in
[0,T] \ S and every pair of diagonal inputs at t the Lipschitz inequality (a.s.) and the interior
monotonicity inequality (in expectation) hold with L, beta1, beta2; (b) omega(tau) -> 0 as tau -> 0.
Conclusion: for every t in [0,T) and every pair in D_t, both inequalities hold with the same
L, beta1, beta2. The diagonal D_t must use the genuine filtration (F_t-measurable inputs) and own
laws. It need not cover t = T. The terminal conditions are not involved (they are not dt-a.e.).
Narrower if the conclusion only covers grid nodes, or only one of the two inequalities while the
clause says "the structural inequalities".
Comparison (verdict recorded 2026-10-19T03:58:05Z):
Comparison: rem_nodewise_regular (Sec3Nodes.lean:31-48).
- Setting: standing basis (enlJoint as the filtration of the diagonal D_t), n, m > 0, T > 0, any
  sigma-finite nu, coefficients C.
- Hypotheses: JointBorel, Assumption 2.2, 2.3 (a.e.-t interior + terminal), G full rank, 2.5 (a.e.-t
  interior + terminal + admissible constants) — i.e. the standing Assumptions 2.2-2.5 in force for
  the discrete results that Convention 3.1 and Remark 3.2 concern — and CoeffTimeRegular (omega -> 0,
  Assumption 6.4). The proof only needs the a.e. interior inequalities and 6.4; the further
  standing hypotheses are those of the context ("the nodewise conditions imposed in Convention 3.1
  [for the discrete results under Assumptions 2.2-2.5] are automatic under Assumption 6.4"), so
  nothing the remark covers is lost.
- Conclusion: for EVERY t in [0, T): LipInteriorAt (interior Lipschitz bound over all pairs in D_t)
  and Mono27At (interior monotonicity over all pairs in D_t), with the same L, beta1, beta2; and, as
  a consequence, Convention 3.1 on every grid (nodes t_i < T). Exactly "the dt-a.e. structural
  inequalities extend to every t < T", endpoint T excluded as in the remark.
- Witness: the time-independent linear benchmark satisfies the hypotheses (nonvacuous).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:09:02Z): none
