### B:subsec:fulllaw: Dissertation.PaperSpec.B.sec2_state_law_mono
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1cc32b297b4be7189 (pl-fp-v1:e1bd1b9363f1a0c70cede173d3c27ccf43471ba2e830296b0423f152822b3187)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:06:35Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:40Z):
Reading (locked before any Lean): sec2_state_law_mono — body.tex:189-191.

Paper: "The state-law case is recovered by restricting the interior law argument to Law(X_s);
every result below then holds with the Wasserstein terms defined on P_2(R^n)."
Clause: (2.7) [I read this as the Lipschitz/law-coupling structural bound of §2 — there is no
numbered equation (2.7) in §2 of the source; the nearest objects are Assumption 2.3 and Lemma 2.6],
Assumption 2.5 and the node conditions of Convention 3.1 lift from the state-law case with the
same constants.

Faithful statement: given state-law coefficients psi~(t, theta, rho) with rho in P_2(R^n)
(psi in {b, sigma, h, f}) satisfying the state-law versions (W_2 on P_2(R^n), pairs (Theta,
Law(X))) of the Lipschitz bound and the interior/terminal G-monotonicity inequality with constants
L, alpha, beta1, beta2 — at every grid node (nodewise) or dt-a.e. — the lifted coefficients
psi(t, theta, mu) := psi~(t, theta, (pi_X)_# mu) satisfy the full-tuple versions (W_2 on P_2(H),
diagonal pairs (Theta, Law Theta)) with the SAME constants, at the same times (so the node
conditions of Convention 3.1 transfer). Key facts: W_2((pi_X)_#mu, (pi_X)_#mu') <= W_2(mu, mu');
(pi_X)_# Law(Theta) = Law(X). The terminal datum g is already state-law. A faithful statement
must not require extra hypotheses and must keep the constants identical. Implicit: the lift
preserves joint Borel measurability.
Comparison (verdict recorded 2026-10-19T03:50:00Z):
Comparison: sec2_state_law_mono (Sec2StateLawMono.lean:103-125).
- "(2.7)" in the clause is the companion paper's numbering of the interior monotonicity inequality
  (WellPosedness/Spec/Assumptions.lean docstring) - resolves my locked ambiguity: (2.7) = interior
  inequality of Assumption 2.5 at a time.
- Lift: ofStateLaw b sigma h f g evaluates psi~(t, theta, margX mu), margX = pushforward under the
  forward projection (StateLaw.lean:85,142); g unchanged. Exactly the paper's restriction of the
  interior law argument to Law(X).
- Conjunct 1: for every t, Mono27At (lift) <-> StateLawMono27At, same G, beta1, beta2, over genuine
  diagonal inputs (F_t-measurable L^2 tuples with their own laws; state-law version at (Theta,
  Law X)). Iff is stronger than the needed "lift" direction.
- Conjunct 2: Assumption25 (lift) <-> StateLawAssumption25 with the same G, alpha, beta1, beta2
  (terminal for g, a.e.-t interior, admissible constants).
- Conjunct 3: for L >= 0, the state-law interior Lipschitz bound (sum of channel norms + W2 on
  P2(R^n), tupleNorm = sum) and the state-law (2.7) at every node t_i = i T/N, i < N, give
  Convention31 (LipInteriorAt and Mono27At at every node) for the lift with the same L, G,
  beta1, beta2. Uses W2(mu^X, mu'^X) <= W2(mu, mu').
- Filtration arbitrary (broader; contains the standing one). Constants unchanged, as required.
- Witness: zero coefficients satisfy the state-law hypotheses; trivial, but the hypotheses are the
  generic state-law assumptions (met by the linear benchmark), so non-vacuity is not in doubt.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:06:30Z): none
