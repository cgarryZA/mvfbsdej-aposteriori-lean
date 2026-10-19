### B:ssec:matched: Dissertation.PaperSpec.B.sec9_matched_M_only
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1c5e1a576fbb4d724 (pl-fp-v1:fa74271436a1947bd9a7149244d1c56320fffbfabd4aaa18d7a8db2e8ff3079f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:10:39Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:43Z):
Reading (locked before any Lean): sec9_matched_M_only — body.tex:1995-1996.

Claim: an M-only perturbation (candidate = exact tuple except M^, with M^ - M^pi admissible)
contributes only to the backward cumulative residual: r_0^X = 0, r_T^Y = 0, C^X_i = 0 for all i,
so the shares of E_pi in r_0^X, r_T^Y, C^X are 0 and E_pi = max_i E|C^Y_i|^2 (with C^Y_i =
-(M^_{i+1} - M^pi_{i+1})).
Faithful statement: in the continuous-mark benchmark (or any model), with Theta^pi an exact discrete
solution, the three non-C^Y components of E_pi vanish for an M-only perturbation (and E_pi equals
the backward cumulative term). Broader (any model) is fine. Optionally C^Y_i = -dM_{i+1}.
Comparison (verdict recorded 2026-10-19T04:03:44Z):
Comparison: sec9_matched_M_only (Sec9Matched.lean:118-142).
- Setting: any model with an exact discrete solution Theta^pi with vanishing martingale (the
  continuous-mark benchmark of §9.1.7 is affine, so M^pi = 0 there), candidate Theta with the X, Y,
  Z, U of Theta^pi and an arbitrary admissible M: the M-only perturbation.
- Conclusions: E|r_0^X|^2 = 0, E|r_T^Y|^2 = 0, max_i E|C^X_i|^2 = 0, and max_i E|C^Y_i|^2 = E|M^_N|^2:
  the M channel contributes only to the backward cumulative residual (and fully so).
- The requirement M^pi = 0 is met by the benchmark of the printed sentence (witness
  sec9_matched_M_only_hypotheses); the printed claim is an instance.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:10:31Z): none
