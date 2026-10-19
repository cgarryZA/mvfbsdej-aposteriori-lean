### B:sec8:Mmode: Dissertation.PaperSpec.B.sec8_affine_M_zero
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba19b8931e000e72074 (pl-fp-v1:77febee73320cb7f28689f6d9cea8c7c54f4de9b3393b0d1da39d75b30aa5e91)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:10:55Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:43Z):
Reading (locked before any Lean): sec8_affine_M_zero — body.tex:1218-1220.

Claim: for the affine (linear) benchmark, since Y^pi_{i+1} = P_{i+1} X^pi_{i+1} + p_{i+1} with
deterministic P, p, the centred one-step increment of Y^pi is a linear combination of DeltaW_i and
DeltaN~_i, so the KW remainder vanishes: M^pi = 0 (every node, a.s.).
Faithful statement: for the linear benchmark (any setting: G, beta's, abar, cbar, Gbar, sigma0,
h0; single mark), every N, the exact discrete solution has M^pi_i = 0 for all i a.s. The affine
relation is established in the paper (from the Riccati recursion), so a statement that takes the
affine relation as a hypothesis is acceptable only if that hypothesis is actually met by the
exact solution (witness); a statement about the exact solution directly is the faithful one.
Comparison (verdict recorded 2026-10-19T04:05:27Z):
Comparison: sec8_affine_M_zero (Sec8MMode.lean:28-41).
- Setting: standing basis, any n, m >= 1, d, sigma-finite nu, T > 0, N >= 1; the linear benchmark
  benchCoeffs for any G (no rank condition needed), abar, cbar, Gbar, beta1, beta2 >= 0, sigma0, h0.
- Hypothesis: Theta^pi is an exact discrete solution (IsScheme + Follows benchCoeffs) — the affine
  relation is NOT assumed; it is the exact solution itself.
- Conclusion: M^pi_k = 0 a.s. for every coordinate and node: the KW remainder of the affine
  benchmark vanishes. Exactly the clause; broader in G (any matrix) and nu.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:10:50Z): none
